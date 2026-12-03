use std::fs;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use notify::{Config, Event, FsEventWatcher, RecursiveMode, Watcher as _};

use super::disk::{DiskView, meta_of};
use super::normalise::{Touched, normalise};
use super::{Shadow, WatchBatch, WatchError, WatchMessage, is_ignored, is_vault_relative};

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
        .filter(|rel| !rel.as_os_str().is_empty())
        .map(Raw::Touched)
        .collect()
}

struct Shared {
    view: DiskView,
    shadow: Mutex<Shadow>,
}

pub struct Watcher {
    shared: Arc<Shared>,
    stop: Sender<Raw>,
    notify: Option<FsEventWatcher>,
    worker: Option<JoinHandle<()>>,
}

pub struct OwnWrites<'a> {
    shadow: MutexGuard<'a, Shadow>,
}

fn checked(rel: &Path) -> Result<&Path, WatchError> {
    if rel.as_os_str().is_empty() || !is_vault_relative(rel) || is_ignored(rel) {
        Err(WatchError::NotInVault(rel.to_path_buf()))
    } else {
        Ok(rel)
    }
}

impl OwnWrites<'_> {
    pub fn wrote(&mut self, rel: &Path, meta: &fs::Metadata) -> Result<(), WatchError> {
        let rel = checked(rel)?;
        let meta = meta_of(meta).ok_or_else(|| WatchError::NotWatchable(rel.to_path_buf()))?;
        self.shadow.insert(rel.to_path_buf(), meta);
        Ok(())
    }

    pub fn renamed(&mut self, from: &Path, to: &Path) -> Result<(), WatchError> {
        let (from, to) = (checked(from)?, checked(to)?);
        self.shadow.move_tree(from, to);
        Ok(())
    }

    pub fn removed(&mut self, rel: &Path) -> Result<(), WatchError> {
        let rel = checked(rel)?;
        self.shadow.remove_tree(rel);
        Ok(())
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
        mut shadow: Shadow,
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

        let initial = normalise(
            &mut shadow,
            &Touched {
                rescan: [PathBuf::new()].into(),
                ..Touched::default()
            },
            &view,
        );
        let report = if report_events {
            initial
        } else {
            WatchBatch {
                unreadable: initial.unreadable,
                ..WatchBatch::default()
            }
        };
        if !report.is_empty() {
            out_tx
                .send(WatchMessage::Batch(report))
                .map_err(|_| WatchError::Disconnected)?;
        }
        let shared = Arc::new(Shared {
            view,
            shadow: Mutex::new(shadow),
        });
        let worker_shared = Arc::clone(&shared);
        let worker = thread::Builder::new()
            .name("strata-watcher".into())
            .spawn(move || work(&worker_shared, &raw_rx, &out_tx))
            .map_err(|source| WatchError::Io {
                path: shared.view.root().to_path_buf(),
                source,
            })?;
        Ok((
            Watcher {
                shared,
                stop: raw_tx,
                notify: Some(notify),
                worker: Some(worker),
            },
            out_rx,
        ))
    }

    pub fn root(&self) -> &Path {
        self.shared.view.root()
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        self.shared.view.relative(absolute)
    }

    pub fn has_volfs(&self) -> bool {
        self.shared.view.has_volfs()
    }

    pub fn own_writes(&self) -> Result<OwnWrites<'_>, WatchError> {
        let shadow = self
            .shared
            .shadow
            .lock()
            .map_err(|_| WatchError::Poisoned)?;
        Ok(OwnWrites { shadow })
    }

    pub fn shadow_snapshot(&self) -> Result<Shadow, WatchError> {
        Ok(self
            .shared
            .shadow
            .lock()
            .map_err(|_| WatchError::Poisoned)?
            .clone())
    }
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
}

fn collect(raw_rx: &Receiver<Raw>) -> Option<Pending> {
    let first = raw_rx.recv().ok()?;
    let mut pending = Pending::default();
    pending.absorb(first);
    let deadline = Instant::now() + MAX_WAIT;
    while !pending.stop && !pending.root_lost {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            break;
        }
        match raw_rx.recv_timeout(QUIET.min(left)) {
            Ok(raw) => pending.absorb(raw),
            Err(RecvTimeoutError::Timeout) => break,
            Err(RecvTimeoutError::Disconnected) => pending.stop = true,
        }
    }
    Some(pending)
}

fn work(shared: &Shared, raw_rx: &Receiver<Raw>, out_tx: &Sender<WatchMessage>) {
    while let Some(pending) = collect(raw_rx) {
        if pending.stop {
            return;
        }
        if pending.root_lost {
            let _receiver_gone = out_tx.send(WatchMessage::RootLost);
            return;
        }
        let batch = match shared.shadow.lock() {
            Ok(mut shadow) => normalise(&mut shadow, &pending.touched, &shared.view),
            Err(_) => {
                let _receiver_gone = out_tx.send(WatchMessage::Stopped(WatchError::Poisoned));
                return;
            }
        };
        if !batch.is_empty() && out_tx.send(WatchMessage::Batch(batch)).is_err() {
            return;
        }
    }
}
