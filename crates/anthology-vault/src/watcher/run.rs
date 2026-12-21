use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use notify::{Config, Event, FsEventWatcher, RecursiveMode, Watcher as _};

use super::disk::{DiskView, Host, RootId, Spelled, Volume};
use super::normalise::{Fail, FsView, Observed, Touched, folded_under, settle};
use super::{
    Item, Kind, Landed, Meta, OwnWrite, Shadow, WatchBatch, WatchError, WatchEvent, WatchMessage,
    is_ignored, is_vault_relative,
};
use crate::index::{Content, Wrote};

pub const QUIET: Duration = Duration::from_millis(20);
pub const MAX_WAIT: Duration = Duration::from_millis(250);
pub const ROOT_CHANGED_INFO: &str = "root changed";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Raw {
    Touched(PathBuf),
    Rescan(PathBuf),
    RootChanged,
    Stop,
}

pub fn classify(root: &Path, event: notify::Result<Event>) -> Vec<Raw> {
    let Ok(event) = event else {
        return vec![Raw::Rescan(PathBuf::new())];
    };
    if event.info() == Some(ROOT_CHANGED_INFO) {
        return vec![Raw::RootChanged];
    }
    let relative = |p: &PathBuf| p.strip_prefix(root).ok().map(Path::to_path_buf);
    if event.need_rescan() {
        let mut out: Vec<Raw> = event
            .paths
            .iter()
            .map(|p| Raw::Rescan(relative(p).unwrap_or_default()))
            .collect();
        if out.is_empty() {
            out.push(Raw::Rescan(PathBuf::new()));
        }
        return out;
    }
    event
        .paths
        .iter()
        .filter_map(relative)
        .map(Raw::Touched)
        .collect()
}

pub struct Shared<V> {
    volume: V,
    root: RootId,
    shadow: Mutex<Shadow>,
    out: Mutex<Option<Sender<WatchMessage>>>,
}

pub struct Watcher {
    view: DiskView,
    shared: Arc<Shared<Host>>,
    stop: Sender<Raw>,
    notify: Option<FsEventWatcher>,
    worker: Option<JoinHandle<()>>,
}

pub struct OwnWrites<'a, V = Host> {
    shadow: MutexGuard<'a, Shadow>,
    volume: &'a V,
    root: RootId,
    out: &'a Mutex<Option<Sender<WatchMessage>>>,
}

fn checked(rel: &Path) -> Result<&Path, WatchError> {
    if rel.as_os_str().is_empty() || !is_vault_relative(rel) || is_ignored(rel) {
        Err(WatchError::NotInVault(rel.to_path_buf()))
    } else {
        Ok(rel)
    }
}

impl<V: Volume> OwnWrites<'_, V> {
    pub fn wrote(&mut self, rel: &Path, written: Meta) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        Recorder::new(&mut self.shadow, &fs).wrote(rel, written)
    }

    pub fn wrote_all(&mut self, writes: &[(PathBuf, Meta)]) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        Recorder::new(&mut self.shadow, &fs).wrote_all(writes)
    }

    pub fn renamed(&mut self, from: &Path, to: &Path) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        Recorder::new(&mut self.shadow, &fs).renamed(from, to)
    }

    pub fn removed(&mut self, rel: &Path) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        Recorder::new(&mut self.shadow, &fs).removed(rel)
    }

    pub fn announce_write(
        &mut self,
        rel: &Path,
        written: Meta,
        what: Landed,
        since: i128,
    ) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        Recorder::new(&mut self.shadow, &fs).wrote(rel, written)?;
        let message = announcement(&self.shadow, &fs, rel, what.into(), since, None)?;
        send(self.out, WatchMessage::Own(message))
    }

    pub fn announce_stopped(
        &mut self,
        rel: &Path,
        id: u64,
        base: Content,
        base_meta: Meta,
        since: i128,
    ) -> Result<(), WatchError> {
        let fs = under_root(self.volume, self.root)?;
        let what = Wrote::Stopped { id, base };
        let message = announcement(&self.shadow, &fs, rel, what, since, Some(base_meta))?;
        send(self.out, WatchMessage::Own(message))
    }
}

fn announcement<F: FsView>(
    shadow: &Shadow,
    fs: &F,
    rel: &Path,
    what: Wrote,
    since: i128,
    base: Option<Meta>,
) -> Result<OwnWrite, WatchError> {
    let rel = checked(rel)?;
    let key = stored(shadow, fs, rel, None)?;
    let held = key
        .as_ref()
        .and_then(|k| shadow.get(k).map(|m| (k.clone(), *m)));
    let (path, table) = match held {
        Some((key, meta)) if base.is_none_or(|b| b == meta) => {
            let table = shadow
                .paths_with(meta.ino)
                .filter_map(|p| shadow.get(p).map(|m| (p.clone(), *m)))
                .collect();
            (key, table)
        }
        Some((key, _)) => (key, Vec::new()),
        None => (rel.to_path_buf(), Vec::new()),
    };
    Ok(OwnWrite {
        path,
        table,
        what,
        since,
    })
}

fn send(
    out: &Mutex<Option<Sender<WatchMessage>>>,
    message: WatchMessage,
) -> Result<(), WatchError> {
    let out = out.lock().map_err(|_| WatchError::Poisoned)?;
    match out.as_ref() {
        Some(tx) => tx.send(message).map_err(|_| WatchError::Disconnected),
        None => Err(WatchError::Disconnected),
    }
}

fn under_root<V: Volume>(volume: &V, root: RootId) -> Result<Spelled<'_, V>, WatchError> {
    let fs = Spelled::new(volume);
    match same_root(&fs, root) {
        Ok(()) => Ok(fs),
        Err(Fail::Absent) => Err(WatchError::RootLost),
        Err(Fail::Unreadable(kind)) => Err(WatchError::RootUnreadable(kind)),
    }
}

pub struct Recorder<'a, F> {
    shadow: &'a mut Shadow,
    fs: &'a F,
}

impl<'a, F: FsView> Recorder<'a, F> {
    pub fn new(shadow: &'a mut Shadow, fs: &'a F) -> Recorder<'a, F> {
        Recorder { shadow, fs }
    }

    pub fn wrote(&mut self, rel: &Path, written: Meta) -> Result<(), WatchError> {
        let rel = checked(rel)?;
        let held = held_ino(self.shadow, self.fs, rel)?;
        self.shadow.doubt(held.into_iter().chain([written.ino]));
        record_write(self.shadow, self.fs, rel, written)
    }

    pub fn wrote_all(&mut self, writes: &[(PathBuf, Meta)]) -> Result<(), WatchError> {
        let mut inos = BTreeSet::new();
        for (rel, written) in writes {
            inos.extend(held_ino(self.shadow, self.fs, checked(rel)?)?);
            inos.insert(written.ino);
        }
        self.shadow.doubt(inos.iter().copied());
        let mut folders: Vec<(PathBuf, bool)> = writes
            .iter()
            .map(|(rel, _)| (folder_of(rel), true))
            .collect();
        for &ino in &inos {
            folders.extend(self.shadow.paths_with(ino).map(|p| (folder_of(p), false)));
        }
        let listed = Listed::read(self.fs, folders)?;
        for (rel, _) in writes {
            current(&listed, rel)?;
        }
        for (rel, written) in writes {
            record_write(self.shadow, &listed, rel, *written)?;
        }
        Ok(())
    }

    pub fn renamed(&mut self, from: &Path, to: &Path) -> Result<(), WatchError> {
        let from = checked(from)?;
        let source = stored(self.shadow, self.fs, from, None)?;
        stored(self.shadow, self.fs, checked(to)?, Some(from))?;
        let touched: BTreeSet<u64> = under(self.shadow, self.fs, from)
            .iter()
            .chain(&under(self.shadow, self.fs, to))
            .filter_map(|p| self.shadow.get(p).map(|m| m.ino))
            .collect();
        self.shadow.doubt(touched);
        let (listed, disk) = current(self.fs, to)?;
        match self.fs.observe(from) {
            Observed::Present { exact, .. } if exact != listed || from == to => {
                return Err(WatchError::SourceStillListed(from.to_path_buf()));
            }
            Observed::Unreadable(kind) => {
                return Err(WatchError::Io {
                    path: from.to_path_buf(),
                    source: kind.into(),
                });
            }
            Observed::Present { .. } | Observed::Absent => {}
        }
        let to = stored(self.shadow, self.fs, &listed, Some(from))?.unwrap_or(listed);
        let moving: BTreeSet<PathBuf> = under(self.shadow, self.fs, from).into_iter().collect();
        let displaced: Vec<PathBuf> = under(self.shadow, self.fs, &to)
            .into_iter()
            .filter(|p| !moving.contains(p))
            .collect();
        let known = source.as_ref().and_then(|p| self.shadow.get(p).copied());
        let depth = from.components().count();
        let moved: Vec<(PathBuf, Meta)> = moving
            .iter()
            .filter_map(|p| {
                let meta = *self.shadow.get(p)?;
                if Some(p) == source.as_ref() {
                    return Some((to.clone(), restamped_by(&disk, meta)));
                }
                let mut target = to.clone();
                target.extend(p.components().skip(depth));
                Some((target, meta))
            })
            .collect();
        let relinked: BTreeSet<u64> = known
            .map(|m| m.ino)
            .into_iter()
            .chain(
                displaced
                    .iter()
                    .filter_map(|p| self.shadow.get(p).map(|m| m.ino)),
            )
            .collect();
        for p in moving.iter().chain(&displaced) {
            self.shadow.remove(p);
        }
        if known.is_none() {
            return Ok(());
        }
        relink(self.shadow, self.fs, &relinked);
        for (p, m) in moved {
            self.shadow.insert(p, m);
        }
        Ok(())
    }

    pub fn removed(&mut self, rel: &Path) -> Result<(), WatchError> {
        let rel = checked(rel)?;
        stored(self.shadow, self.fs, rel, None)?;
        let gone = under(self.shadow, self.fs, rel);
        let inos: BTreeSet<u64> = gone
            .iter()
            .filter_map(|p| self.shadow.get(p).map(|m| m.ino))
            .collect();
        self.shadow.doubt(inos.iter().copied());
        for p in &gone {
            self.shadow.remove(p);
        }
        relink(self.shadow, self.fs, &inos);
        Ok(())
    }
}

fn folder_of(rel: &Path) -> PathBuf {
    rel.parent().map(Path::to_path_buf).unwrap_or_default()
}

fn held_ino<F: FsView>(shadow: &Shadow, fs: &F, rel: &Path) -> Result<Option<u64>, WatchError> {
    Ok(stored(shadow, fs, rel, None)?.and_then(|p| shadow.get(&p).map(|m| m.ino)))
}

fn stored<F: FsView>(
    shadow: &Shadow,
    fs: &F,
    rel: &Path,
    moving: Option<&Path>,
) -> Result<Option<PathBuf>, WatchError> {
    let spellings: Vec<&PathBuf> = shadow
        .caseless_spellings(rel)
        .filter(|s| fs.same_name(s, rel))
        .filter(|s| !moving.is_some_and(|from| folded_under(fs, from, s)))
        .collect();
    match spellings.as_slice() {
        [] => Ok(None),
        [only] => Ok(Some((*only).clone())),
        _ => Err(WatchError::AmbiguousSpelling(rel.to_path_buf())),
    }
}

fn under<F: FsView>(shadow: &Shadow, fs: &F, rel: &Path) -> Vec<PathBuf> {
    shadow
        .caseless_under(rel)
        .filter(|p| folded_under(fs, rel, p))
        .cloned()
        .collect()
}

fn current<F: FsView>(fs: &F, rel: &Path) -> Result<(PathBuf, Meta), WatchError> {
    let source = match fs.observe(checked(rel)?) {
        Observed::Present { exact, meta, .. } => {
            checked(&exact)?;
            return Ok((exact, meta));
        }
        Observed::Absent => io::ErrorKind::NotFound.into(),
        Observed::Unreadable(kind) => kind.into(),
    };
    Err(WatchError::Io {
        path: rel.to_path_buf(),
        source,
    })
}

fn restamped_by(disk: &Meta, known: Meta) -> Meta {
    if disk.same_object(&known) {
        Meta {
            ctime_ns: disk.ctime_ns,
            ..known
        }
    } else {
        known
    }
}

fn relink<F: FsView>(shadow: &mut Shadow, fs: &F, inos: &BTreeSet<u64>) {
    for &ino in inos {
        let links: Vec<(PathBuf, Meta)> = shadow
            .paths_with(ino)
            .filter_map(|p| Some((p.clone(), *shadow.get(p)?)))
            .collect();
        for (link, known) in links {
            if let Observed::Present { exact, meta, .. } = fs.observe(&link)
                && exact == link
            {
                shadow.insert(link, restamped_by(&meta, known));
            }
        }
    }
}

fn record_write<F: FsView>(
    shadow: &mut Shadow,
    fs: &F,
    rel: &Path,
    written: Meta,
) -> Result<(), WatchError> {
    let (listed, disk) = current(fs, rel)?;
    let key = stored(shadow, fs, &listed, None)?.unwrap_or(listed);
    let replaced: BTreeSet<u64> = shadow
        .remove(&key)
        .map(|m| m.ino)
        .filter(|&ino| ino != written.ino)
        .into_iter()
        .collect();
    let now = restamped_by(&disk, written);
    let links: Vec<PathBuf> = shadow.paths_with(written.ino).cloned().collect();
    for link in links {
        shadow.insert(link, now);
    }
    relink(shadow, fs, &replaced);
    shadow.insert(key, now);
    Ok(())
}

struct Listed<'a, F> {
    fs: &'a F,
    entries: BTreeMap<PathBuf, (Meta, u64)>,
    folded: HashMap<String, Vec<PathBuf>>,
}

impl<'a, F: FsView> Listed<'a, F> {
    fn read(fs: &'a F, folders: Vec<(PathBuf, bool)>) -> Result<Listed<'a, F>, WatchError> {
        let mut listed = Listed {
            fs,
            entries: BTreeMap::new(),
            folded: HashMap::new(),
        };
        let mut done = BTreeSet::new();
        for (folder, required) in folders {
            let exact = if folder.as_os_str().is_empty() {
                folder
            } else {
                match fs.observe(&folder) {
                    Observed::Present { exact, meta, .. } if meta.kind == Kind::Dir => exact,
                    Observed::Present { .. } | Observed::Absent => continue,
                    Observed::Unreadable(kind) if required => {
                        return Err(WatchError::Io {
                            path: folder,
                            source: kind.into(),
                        });
                    }
                    Observed::Unreadable(_) => continue,
                }
            };
            if !done.insert(exact.clone()) {
                continue;
            }
            let children = match fs.list(&exact) {
                Ok(children) => children,
                Err(Fail::Absent) => continue,
                Err(Fail::Unreadable(kind)) if required => {
                    return Err(WatchError::Io {
                        path: exact,
                        source: kind.into(),
                    });
                }
                Err(Fail::Unreadable(_)) => continue,
            };
            for (path, meta, nlink) in children {
                listed
                    .folded
                    .entry(fs.fold(&path))
                    .or_default()
                    .push(path.clone());
                listed.entries.insert(path, (meta, nlink));
            }
        }
        Ok(listed)
    }
}

impl<F: FsView> FsView for Listed<'_, F> {
    fn observe(&self, rel: &Path) -> Observed {
        let exact = if self.entries.contains_key(rel) {
            rel.to_path_buf()
        } else {
            match self.folded.get(&self.fs.fold(rel)).map(Vec::as_slice) {
                Some([only]) => only.clone(),
                _ => return Observed::Absent,
            }
        };
        match self.entries.get(&exact) {
            Some(&(meta, nlink)) => Observed::Present { exact, meta, nlink },
            None => Observed::Absent,
        }
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta, u64)>, Fail> {
        Ok(self
            .entries
            .iter()
            .filter(|(p, _)| p.parent() == Some(dir))
            .map(|(p, &(meta, nlink))| (p.clone(), meta, nlink))
            .collect())
    }

    fn locate(&self, _ino: u64) -> Option<PathBuf> {
        None
    }

    fn fold(&self, rel: &Path) -> String {
        self.fs.fold(rel)
    }
}

impl Watcher {
    pub fn start(root: &Path) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        Watcher::launch(root, Shadow::new(), false)
    }

    pub fn resume(
        root: &Path,
        shadow: Shadow,
    ) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        Watcher::launch(root, shadow, true)
    }

    fn launch(
        root: &Path,
        shadow: Shadow,
        report_events: bool,
    ) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        let view = DiskView::new(root)?;
        let (raw_tx, raw_rx) = mpsc::channel::<Raw>();
        let (out_tx, out_rx) = mpsc::channel::<WatchMessage>();
        let notify_err = |source| WatchError::Notify {
            path: view.root().to_path_buf(),
            source,
        };
        let handler_root = view.root().to_path_buf();
        let handler_tx = raw_tx.clone();
        let mut notify = FsEventWatcher::new(
            move |event| {
                for raw in classify(&handler_root, event) {
                    if handler_tx.send(raw).is_err() {
                        return;
                    }
                }
            },
            Config::default(),
        )
        .map_err(notify_err)?;
        notify
            .watch(view.root(), RecursiveMode::Recursive)
            .map_err(notify_err)?;
        let (shared, worker) = open(
            view.host().clone(),
            view.root_id(),
            shadow,
            report_events,
            raw_rx,
            out_tx,
        )?;
        Ok((
            Watcher {
                notify: worker.is_some().then_some(notify),
                view,
                shared,
                stop: raw_tx,
                worker,
            },
            out_rx,
        ))
    }

    pub fn root(&self) -> &Path {
        self.view.root()
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        self.view.relative(absolute)
    }

    pub fn has_volfs(&self) -> bool {
        self.view.has_volfs()
    }

    pub fn own_writes(&self) -> Result<OwnWrites<'_>, WatchError> {
        self.shared.own_writes()
    }

    pub fn shadow_snapshot(&self) -> Result<Shadow, WatchError> {
        self.shared.shadow_snapshot()
    }
}

impl<V> Shared<V> {
    pub fn own_writes(&self) -> Result<OwnWrites<'_, V>, WatchError> {
        let shadow = self.shadow.lock().map_err(|_| WatchError::Poisoned)?;
        Ok(OwnWrites {
            shadow,
            volume: &self.volume,
            root: self.root,
            out: &self.out,
        })
    }

    pub fn shadow_snapshot(&self) -> Result<Shadow, WatchError> {
        Ok(self
            .shadow
            .lock()
            .map_err(|_| WatchError::Poisoned)?
            .clone())
    }
}

pub fn open<V: Volume + Send + Sync + 'static>(
    volume: V,
    root: RootId,
    mut shadow: Shadow,
    report_events: bool,
    raw_rx: Receiver<Raw>,
    out_tx: Sender<WatchMessage>,
) -> Result<Opened<V>, WatchError> {
    let mut carried = Touched::default();
    let initial = handle(
        &volume,
        root,
        &mut shadow,
        Touched {
            rescan: [PathBuf::new()].into(),
            ..Touched::default()
        },
        &mut carried,
    );
    let mut unreadable: BTreeSet<PathBuf> = BTreeSet::new();
    let message = match initial {
        Settled::RootLost => Some(WatchMessage::RootLost),
        Settled::Batch(batch) => {
            unreadable.extend(batch.unreadable.iter().map(|(p, _)| p.clone()));
            let report = if report_events {
                batch
            } else {
                WatchBatch {
                    unreadable: batch.unreadable,
                    ..WatchBatch::default()
                }
            };
            (!report.is_empty()).then_some(WatchMessage::Batch(report))
        }
    };
    let lost = matches!(message, Some(WatchMessage::RootLost));
    if let Some(message) = message {
        out_tx.send(message).map_err(|_| WatchError::Disconnected)?;
    }
    let shared = Arc::new(Shared {
        volume,
        root,
        shadow: Mutex::new(shadow),
        out: Mutex::new((!lost).then_some(out_tx)),
    });
    if lost {
        return Ok((shared, None));
    }
    let worker_shared = Arc::clone(&shared);
    let worker = thread::Builder::new()
        .name("anthology-watcher".into())
        .spawn(move || {
            work(&worker_shared, &raw_rx, carried, unreadable);
            if let Ok(mut out) = worker_shared.out.lock() {
                *out = None;
            }
        })
        .map_err(WatchError::Spawn)?;
    Ok((shared, Some(worker)))
}

impl Drop for Watcher {
    fn drop(&mut self) {
        drop(self.notify.take());
        let _worker_gone = self.stop.send(Raw::Stop);
        if let Some(worker) = self.worker.take() {
            let _joined = worker.join();
        }
    }
}

#[derive(Default)]
struct Pending {
    touched: Touched,
    root_lost: bool,
    stop: bool,
}

impl Pending {
    fn absorb(&mut self, raw: Raw) {
        match raw {
            Raw::Touched(path) => {
                self.touched.paths.insert(path);
            }
            Raw::Rescan(path) => {
                self.touched.rescan.insert(path);
            }
            Raw::RootChanged => self.root_lost = true,
            Raw::Stop => self.stop = true,
        }
    }

    fn carry(&mut self, carried: Touched) {
        self.touched.paths.extend(carried.paths);
        self.touched.rescan.extend(carried.rescan);
    }
}

trait Inbox {
    fn now(&self) -> Instant;
    fn wait(&self) -> Option<Raw>;
    fn wait_at_most(&self, limit: Duration) -> Result<Raw, RecvTimeoutError>;
}

impl Inbox for Receiver<Raw> {
    fn now(&self) -> Instant {
        Instant::now()
    }

    fn wait(&self) -> Option<Raw> {
        self.recv().ok()
    }

    fn wait_at_most(&self, limit: Duration) -> Result<Raw, RecvTimeoutError> {
        self.recv_timeout(limit)
    }
}

fn collect(inbox: &impl Inbox) -> Option<Pending> {
    let first = inbox.wait()?;
    let mut pending = Pending::default();
    pending.absorb(first);
    let deadline = inbox.now() + MAX_WAIT;
    while !pending.stop && !pending.root_lost {
        let left = deadline.saturating_duration_since(inbox.now());
        if left.is_zero() {
            break;
        }
        match inbox.wait_at_most(QUIET.min(left)) {
            Ok(raw) => pending.absorb(raw),
            Err(RecvTimeoutError::Timeout) => break,
            Err(RecvTimeoutError::Disconnected) => pending.stop = true,
        }
    }
    Some(pending)
}

pub fn settle_under_root<V: Volume>(
    shadow: &mut Shadow,
    touched: &Touched,
    fs: &Spelled<'_, V>,
    root: RootId,
) -> Result<WatchBatch, Fail> {
    same_root(fs, root)?;
    fs.list_root()?;
    let mut next = shadow.clone();
    let mut batch = settle(&mut next, touched, fs);
    same_root(fs, root)?;
    batch.table = table_of(shadow, &next, &batch, fs);
    *shadow = next;
    Ok(batch)
}

fn table_of<F: FsView>(
    before: &Shadow,
    after: &Shadow,
    batch: &WatchBatch,
    fs: &F,
) -> Vec<(PathBuf, Meta)> {
    let mut paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut inos: BTreeSet<u64> = BTreeSet::new();
    for event in &batch.events {
        let subjects: &[&Item] = match event {
            WatchEvent::Removed { was } => &[was],
            WatchEvent::Renamed { from, to, .. } => &[from, to],
            WatchEvent::Created { now } | WatchEvent::Changed { now } => &[now],
        };
        for item in subjects {
            paths.insert(item.path.clone());
            for shadow in [before, after] {
                inos.extend(shadow.get(&item.path).map(|m| m.ino));
            }
        }
    }
    for ino in inos {
        paths.extend(after.paths_with(ino).cloned());
    }
    for (rel, _) in &batch.unreadable {
        paths.extend(
            after
                .caseless_spellings(rel)
                .filter(|s| fs.same_name(s, rel))
                .cloned(),
        );
    }
    paths
        .into_iter()
        .filter_map(|p| after.get(&p).map(|m| (p, *m)))
        .collect()
}

fn same_root<V: Volume>(fs: &Spelled<'_, V>, root: RootId) -> Result<(), Fail> {
    if fs.root_id()? == root {
        Ok(())
    } else {
        Err(Fail::Absent)
    }
}

enum Settled {
    Batch(WatchBatch),
    RootLost,
}

fn handle<V: Volume>(
    volume: &V,
    root: RootId,
    shadow: &mut Shadow,
    touched: Touched,
    carried: &mut Touched,
) -> Settled {
    match settle_under_root(shadow, &touched, &Spelled::new(volume), root) {
        Ok(batch) => Settled::Batch(batch),
        Err(Fail::Absent) => Settled::RootLost,
        Err(Fail::Unreadable(kind)) => {
            *carried = touched;
            Settled::Batch(WatchBatch {
                unreadable: vec![(PathBuf::new(), kind)],
                ..WatchBatch::default()
            })
        }
    }
}

fn track_unreadable<F: FsView>(fs: &F, held: &mut BTreeSet<PathBuf>, batch: &WatchBatch) -> bool {
    let mut cleared = false;
    if !held.is_empty() {
        let before = held.len();
        held.retain(|u| {
            let covered_by_listed = batch.listed.iter().any(|l| folded_under(fs, l, u));
            let covered_by_rescan = batch.rescanned.iter().any(|r| folded_under(fs, r, u));
            let covered_by_event = batch.events.iter().any(|e| match e {
                WatchEvent::Removed { was } => folded_under(fs, &was.path, u),
                WatchEvent::Renamed { from, to, .. } => {
                    folded_under(fs, &from.path, u) || folded_under(fs, &to.path, u)
                }
                WatchEvent::Created { now } | WatchEvent::Changed { now } => {
                    folded_under(fs, &now.path, u)
                }
            });
            !(covered_by_listed || covered_by_rescan || covered_by_event)
        });
        cleared = held.len() < before;
    }
    held.extend(batch.unreadable.iter().map(|(p, _)| p.clone()));
    cleared
}

fn work<V: Volume>(
    shared: &Shared<V>,
    raw_rx: &Receiver<Raw>,
    mut carried: Touched,
    mut unreadable: BTreeSet<PathBuf>,
) {
    while let Some(mut pending) = collect(raw_rx) {
        if pending.stop {
            return;
        }
        if pending.root_lost {
            let _receiver_gone = send(&shared.out, WatchMessage::RootLost);
            return;
        }
        pending.carry(std::mem::take(&mut carried));
        let mut shadow = match shared.shadow.lock() {
            Ok(shadow) => shadow,
            Err(_) => {
                let _receiver_gone = send(&shared.out, WatchMessage::Stopped(WatchError::Poisoned));
                return;
            }
        };
        let settled = handle(
            &shared.volume,
            shared.root,
            &mut shadow,
            pending.touched,
            &mut carried,
        );
        let batch = match settled {
            Settled::Batch(batch) => batch,
            Settled::RootLost => {
                let _receiver_gone = send(&shared.out, WatchMessage::RootLost);
                return;
            }
        };
        let cleared = track_unreadable(&Spelled::new(&shared.volume), &mut unreadable, &batch);
        if (!batch.is_empty() || cleared) && send(&shared.out, WatchMessage::Batch(batch)).is_err()
        {
            return;
        }
        drop(shadow);
    }
}

pub type Opened<V> = (Arc<Shared<V>>, Option<JoinHandle<()>>);

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};
    use std::collections::VecDeque;

    use super::*;

    const TICK: Duration = Duration::from_nanos(1);

    struct Scripted {
        first: Instant,
        now: Cell<Instant>,
        arrivals: RefCell<VecDeque<(Instant, Option<Raw>)>>,
        read_time: Duration,
    }

    impl Scripted {
        fn new(offsets: impl IntoIterator<Item = Duration>) -> Scripted {
            let touched = |i| Raw::Touched(PathBuf::from(format!("{i}.md")));
            Scripted::of(
                offsets
                    .into_iter()
                    .enumerate()
                    .map(|(i, at)| (at, Some(touched(i)))),
            )
        }

        fn queued(raws: Vec<Raw>) -> Scripted {
            Scripted::of(raws.into_iter().map(|raw| (Duration::ZERO, Some(raw))))
        }

        fn of(arrivals: impl IntoIterator<Item = (Duration, Option<Raw>)>) -> Scripted {
            let opened = Instant::now();
            let first = opened + MAX_WAIT * 2;
            Scripted {
                first,
                now: Cell::new(opened),
                arrivals: RefCell::new(
                    arrivals
                        .into_iter()
                        .map(|(at, raw)| (first + at, raw))
                        .collect(),
                ),
                read_time: Duration::ZERO,
            }
        }

        fn next_batch(&self) -> (usize, Duration) {
            let pending = collect(self).expect("an event is scripted");
            assert!(!pending.root_lost && !pending.stop);
            (pending.touched.paths.len(), self.now.get() - self.first)
        }
    }

    impl Inbox for Scripted {
        fn now(&self) -> Instant {
            self.now.get()
        }

        fn wait(&self) -> Option<Raw> {
            let (at, raw) = self.arrivals.borrow_mut().pop_front()?;
            self.now.set(self.now.get().max(at));
            raw
        }

        fn wait_at_most(&self, limit: Duration) -> Result<Raw, RecvTimeoutError> {
            let now = self.now.get();
            let in_time = |(at, _): &mut (Instant, Option<Raw>)| *at <= now || *at < now + limit;
            match self.arrivals.borrow_mut().pop_front_if(in_time) {
                Some((at, raw)) => {
                    self.now.set(now.max(at) + self.read_time);
                    raw.ok_or(RecvTimeoutError::Disconnected)
                }
                None => {
                    self.now.set(now + limit);
                    Err(RecvTimeoutError::Timeout)
                }
            }
        }
    }

    fn queued(raws: Vec<Raw>) -> (Sender<Raw>, Receiver<Raw>) {
        let (tx, rx) = mpsc::channel();
        for raw in raws {
            tx.send(raw).expect("the receiver is alive");
        }
        (tx, rx)
    }

    #[test]
    fn queued_touches_are_collected_into_one_batch() {
        let script = Scripted::queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::Rescan(PathBuf::from("d")),
            Raw::Touched(PathBuf::from("b.md")),
        ]);
        let pending = collect(&script).expect("an event is scripted");
        assert_eq!(
            pending.touched.paths,
            [PathBuf::from("a.md"), PathBuf::from("b.md")].into()
        );
        assert_eq!(pending.touched.rescan, [PathBuf::from("d")].into());
        assert!(!pending.root_lost && !pending.stop);
    }

    #[test]
    fn carried_touches_and_rescans_join_the_next_batch() {
        let script = Scripted::queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::Touched(PathBuf::from("c.md")),
            Raw::Rescan(PathBuf::from("d")),
        ]);
        let mut pending = collect(&script).expect("an event is scripted");
        pending.carry(Touched {
            paths: [PathBuf::from("a.md"), PathBuf::from("b.md")].into(),
            rescan: [PathBuf::new()].into(),
        });
        assert_eq!(
            pending.touched,
            Touched {
                paths: ["a.md", "b.md", "c.md"].map(PathBuf::from).into(),
                rescan: [PathBuf::new(), PathBuf::from("d")].into(),
            }
        );
    }

    #[test]
    fn root_changed_ends_collection_at_once() {
        let script = Scripted::queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::RootChanged,
            Raw::Touched(PathBuf::from("b.md")),
        ]);
        let pending = collect(&script).expect("an event is scripted");
        assert!(pending.root_lost);
        assert_eq!(pending.touched.paths, [PathBuf::from("a.md")].into());
        assert_eq!(script.now.get(), script.first);
    }

    #[test]
    fn stop_ends_collection_at_once() {
        let (_tx, rx) = queued(vec![Raw::Stop, Raw::Touched(PathBuf::from("a.md"))]);
        let pending = collect(&rx).expect("a raw event is queued");
        assert!(pending.stop);
        assert!(pending.touched.paths.is_empty());
    }

    #[test]
    fn a_closed_channel_stops_the_worker() {
        let script = Scripted::of([
            (Duration::ZERO, Some(Raw::Touched(PathBuf::from("a.md")))),
            (Duration::ZERO, None),
        ]);
        let pending = collect(&script).expect("an event is scripted");
        assert!(pending.stop);
        assert_eq!(script.now.get(), script.first);
        assert!(collect(&script).is_none());
    }

    #[test]
    fn a_channel_hands_over_what_is_queued_and_then_reports_that_it_closed() {
        let (tx, rx) = queued(vec![Raw::Touched(PathBuf::from("a.md")), Raw::RootChanged]);
        drop(tx);
        assert_eq!(rx.wait(), Some(Raw::Touched(PathBuf::from("a.md"))));
        assert_eq!(rx.wait_at_most(QUIET), Ok(Raw::RootChanged));
        assert_eq!(rx.wait_at_most(QUIET), Err(RecvTimeoutError::Disconnected));
        assert_eq!(rx.wait(), None);
    }

    #[test]
    fn a_closed_channel_is_collected_to_its_end_in_however_many_batches() {
        let (tx, rx) = queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::Rescan(PathBuf::from("d")),
            Raw::Touched(PathBuf::from("b.md")),
        ]);
        drop(tx);
        let mut all = Pending::default();
        for pending in (0..3).map_while(|_| collect(&rx)) {
            all.carry(pending.touched);
        }
        assert!(collect(&rx).is_none());
        assert_eq!(
            all.touched,
            Touched {
                paths: [PathBuf::from("a.md"), PathBuf::from("b.md")].into(),
                rescan: [PathBuf::from("d")].into(),
            }
        );
    }

    #[test]
    fn events_less_than_quiet_apart_are_one_batch() {
        let gap = QUIET - TICK;
        let script = Scripted::new([Duration::ZERO, gap, gap * 2]);
        assert_eq!(script.next_batch(), (3, gap * 2 + QUIET));
    }

    #[test]
    fn an_event_quiet_after_the_last_one_starts_the_next_batch() {
        let gap = QUIET - TICK;
        let script = Scripted::new([Duration::ZERO, gap, gap + QUIET]);
        assert_eq!(script.next_batch(), (2, gap + QUIET));
        assert_eq!(script.next_batch(), (1, gap + QUIET * 2));
    }

    #[test]
    fn a_steady_stream_is_cut_at_max_wait() {
        let script = Scripted::new((0..200).map(|i| MAX_WAIT / 50 * i));
        for batch in 1..=4 {
            assert_eq!(script.next_batch(), (50, MAX_WAIT * batch));
        }
    }

    #[test]
    fn an_event_just_before_max_wait_is_in_the_batch_and_one_at_max_wait_is_not() {
        let stream_then = |last| (0..25).map(|i| MAX_WAIT / 25 * i).chain([last]);
        let before = Scripted::new(stream_then(MAX_WAIT - TICK));
        assert_eq!(before.next_batch(), (26, MAX_WAIT));
        let at = Scripted::new(stream_then(MAX_WAIT));
        assert_eq!(at.next_batch(), (25, MAX_WAIT));
        assert_eq!(at.next_batch(), (1, MAX_WAIT + QUIET));
    }

    #[test]
    fn a_backlog_that_never_empties_is_cut_at_max_wait() {
        let script = Scripted {
            read_time: MAX_WAIT / 50,
            ..Scripted::new([Duration::ZERO; 200])
        };
        assert_eq!(script.next_batch(), (51, MAX_WAIT));
    }

    #[test]
    fn a_channel_is_waited_on_in_real_time() {
        let (_tx, rx) = queued(vec![]);
        let before = Instant::now();
        assert_eq!(rx.wait_at_most(QUIET), Err(RecvTimeoutError::Timeout));
        let after = rx.now();
        assert!(before + QUIET <= after && after <= Instant::now());
    }
}
