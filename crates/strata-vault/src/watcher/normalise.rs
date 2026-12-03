use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};

use super::{Item, Kind, Meta, Shadow, WatchBatch, WatchEvent, is_ignored, is_vault_relative};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Observed {
    Absent,
    Present { exact: PathBuf, meta: Meta },
    Unreadable(io::ErrorKind),
}

pub trait FsView {
    fn observe(&self, rel: &Path) -> Observed;
    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, io::ErrorKind>;
    fn locate(&self, ino: u64) -> Option<PathBuf>;
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Touched {
    pub paths: BTreeSet<PathBuf>,
    pub rescan: BTreeSet<PathBuf>,
}

impl Touched {
    pub fn is_empty(&self) -> bool {
        self.paths.is_empty() && self.rescan.is_empty()
    }
}

fn wanted(rel: &Path) -> bool {
    !rel.as_os_str().is_empty() && is_vault_relative(rel) && !is_ignored(rel)
}

struct Scan<'a, F: FsView> {
    shadow: &'a Shadow,
    fs: &'a F,
    scope: BTreeSet<PathBuf>,
    new: BTreeMap<PathBuf, Meta>,
    unreadable: BTreeMap<PathBuf, io::ErrorKind>,
    opaque: BTreeSet<PathBuf>,
    located: BTreeSet<u64>,
    queue: Vec<PathBuf>,
}

impl<F: FsView> Scan<'_, F> {
    fn drain(&mut self, deep: &BTreeSet<PathBuf>) {
        while let Some(path) = self.queue.pop() {
            if !self.scope.insert(path.clone()) {
                continue;
            }
            self.visit(&path, deep.contains(&path));
        }
    }

    fn visit(&mut self, path: &Path, deep: bool) {
        match self.fs.observe(path) {
            Observed::Absent => {}
            Observed::Present { exact, meta } => {
                if exact == path {
                    self.new.insert(path.to_path_buf(), meta);
                } else if wanted(&exact) {
                    self.queue.push(exact);
                }
            }
            Observed::Unreadable(kind) => {
                self.unreadable.insert(path.to_path_buf(), kind);
                return;
            }
        }
        let old = self.shadow.get(path).copied();
        let new = self.new.get(path).copied();
        let same_inode = matches!((old, new), (Some(o), Some(n)) if o.ino == n.ino);
        if let Some(n) = new
            && n.kind == Kind::Dir
            && (deep || !same_inode)
        {
            self.walk(path);
        }
        if let Some(o) = old
            && o.kind == Kind::Dir
            && (deep || !same_inode)
        {
            for child in self.shadow.descendants(path) {
                self.scope.insert(child);
            }
        }
    }

    fn walk(&mut self, dir: &Path) {
        match self.fs.list(dir) {
            Ok(children) => {
                for (child, meta) in children {
                    if !wanted(&child) || !child.starts_with(dir) {
                        continue;
                    }
                    self.scope.insert(child.clone());
                    self.new.insert(child.clone(), meta);
                    if meta.kind == Kind::Dir {
                        self.walk(&child);
                    }
                }
            }
            Err(kind) => {
                self.unreadable.insert(dir.to_path_buf(), kind);
                self.opaque.insert(dir.to_path_buf());
            }
        }
    }

    fn locate_vanished(&mut self) -> bool {
        let present: BTreeSet<u64> = self.new.values().map(|m| m.ino).collect();
        let vanished: BTreeSet<u64> = self
            .scope
            .iter()
            .filter_map(|p| self.shadow.get(p))
            .map(|m| m.ino)
            .filter(|ino| !present.contains(ino))
            .collect();
        let mut grew = false;
        for ino in vanished {
            if !self.located.insert(ino) {
                continue;
            }
            if let Some(found) = self.fs.locate(ino)
                && wanted(&found)
                && !self.scope.contains(&found)
            {
                self.queue.push(found);
                grew = true;
            }
        }
        grew
    }

    fn link_siblings(&mut self) -> bool {
        let inodes: BTreeSet<u64> = self
            .scope
            .iter()
            .flat_map(|p| [self.shadow.get(p), self.new.get(p)])
            .flatten()
            .filter(|m| m.kind == Kind::File)
            .map(|m| m.ino)
            .collect();
        let mut grew = false;
        for ino in inodes {
            for sibling in self.shadow.paths_with(ino) {
                if !self.scope.contains(sibling) {
                    self.queue.push(sibling.clone());
                    grew = true;
                }
            }
        }
        grew
    }

    fn excluded(&self, path: &Path) -> bool {
        path.ancestors().any(|a| {
            (self.unreadable.contains_key(a) && !self.opaque.contains(a))
                || (a != path && self.opaque.contains(a))
        })
    }
}

#[derive(Clone, Copy)]
struct Move<'p> {
    from: &'p Path,
    to: &'p Path,
}

fn accepted_moves<'p>(
    old: &'p BTreeMap<PathBuf, Meta>,
    new: &'p BTreeMap<PathBuf, Meta>,
) -> Vec<Move<'p>> {
    let mut gone: HashMap<u64, Vec<&Path>> = HashMap::new();
    for (path, meta) in old {
        if new.get(path).map(|n| n.ino) != Some(meta.ino) {
            gone.entry(meta.ino).or_default().push(path);
        }
    }
    let mut arrived: HashMap<u64, Vec<&Path>> = HashMap::new();
    for (path, meta) in new {
        if old.get(path).map(|o| o.ino) != Some(meta.ino) {
            arrived.entry(meta.ino).or_default().push(path);
        }
    }
    let mut moves: BTreeMap<&Path, Move<'p>> = BTreeMap::new();
    for (ino, froms) in &gone {
        if let ([from], Some([to])) = (froms.as_slice(), arrived.get(ino).map(Vec::as_slice))
            && old.get(*from).map(|m| m.kind) == new.get(*to).map(|m| m.kind)
        {
            moves.insert(from, Move { from, to });
        }
    }
    loop {
        let rejected: Vec<&Path> = moves
            .values()
            .filter(|m| old.contains_key(m.to) && !moves.contains_key(m.to))
            .map(|m| m.from)
            .collect();
        if rejected.is_empty() {
            break;
        }
        for from in rejected {
            moves.remove(from);
        }
    }
    moves.into_values().collect()
}

pub fn normalise<F: FsView>(shadow: &mut Shadow, touched: &Touched, fs: &F) -> WatchBatch {
    let deep: BTreeSet<PathBuf> = touched.rescan.iter().filter(|p| wanted(p)).cloned().collect();
    let rescan_root = touched.rescan.iter().any(|p| p.as_os_str().is_empty());
    let mut scan = Scan {
        shadow,
        fs,
        scope: BTreeSet::new(),
        new: BTreeMap::new(),
        unreadable: BTreeMap::new(),
        opaque: BTreeSet::new(),
        located: BTreeSet::new(),
        queue: touched.paths.iter().chain(&deep).filter(|p| wanted(p)).cloned().collect(),
    };
    if rescan_root {
        for (path, _) in shadow.iter() {
            scan.scope.insert(path.clone());
        }
        scan.walk(Path::new(""));
    }
    scan.drain(&deep);
    while scan.locate_vanished() | scan.link_siblings() {
        scan.drain(&deep);
    }

    let scope: Vec<PathBuf> = scan.scope.iter().filter(|p| !scan.excluded(p)).cloned().collect();
    let old: BTreeMap<PathBuf, Meta> = scope
        .iter()
        .filter_map(|p| shadow.get(p).map(|m| (p.clone(), *m)))
        .collect();
    let new: BTreeMap<PathBuf, Meta> = scope
        .iter()
        .filter_map(|p| scan.new.get(p).map(|m| (p.clone(), *m)))
        .collect();
    let unreadable: Vec<(PathBuf, io::ErrorKind)> = scan.unreadable.into_iter().collect();
    let moves = accepted_moves(&old, &new);
    let sources: BTreeSet<&Path> = moves.iter().map(|m| m.from).collect();
    let targets: BTreeSet<&Path> = moves.iter().map(|m| m.to).collect();

    let mut removed = Vec::new();
    let mut renamed = Vec::new();
    let mut created = Vec::new();
    let mut changed = Vec::new();
    for mv in &moves {
        if let (Some(o), Some(n)) = (old.get(mv.from), new.get(mv.to)) {
            renamed.push(WatchEvent::Renamed {
                from: Item::new(mv.from, o.kind),
                to: Item::new(mv.to, n.kind),
            });
            if n.kind != Kind::Dir && o.content_differs(n) {
                changed.push(WatchEvent::Changed(Item::new(mv.to, n.kind)));
            }
        }
    }
    for path in &scope {
        let src = sources.contains(path.as_path());
        let dst = targets.contains(path.as_path());
        match (old.get(path), new.get(path)) {
            (Some(o), Some(n)) if o.ino == n.ino => {
                if n.kind != Kind::Dir && o.differs(n) {
                    changed.push(WatchEvent::Changed(Item::new(path, n.kind)));
                }
            }
            (Some(o), Some(n)) => match (src, dst) {
                (_, true) => {}
                (true, false) => created.push(WatchEvent::Created(Item::new(path, n.kind))),
                (false, false) if o.kind == n.kind && n.kind != Kind::Dir => {
                    changed.push(WatchEvent::Changed(Item::new(path, n.kind)));
                }
                (false, false) => {
                    removed.push(WatchEvent::Removed(Item::new(path, o.kind)));
                    created.push(WatchEvent::Created(Item::new(path, n.kind)));
                }
            },
            (Some(o), None) => {
                if !src {
                    removed.push(WatchEvent::Removed(Item::new(path, o.kind)));
                }
            }
            (None, Some(n)) => {
                if !dst {
                    created.push(WatchEvent::Created(Item::new(path, n.kind)));
                }
            }
            (None, None) => {}
        }
    }

    for path in &scope {
        match new.get(path) {
            Some(meta) => shadow.insert(path.clone(), *meta),
            None => {
                shadow.remove(path);
            }
        }
    }

    changed.sort_by(|a, b| event_path(a).cmp(event_path(b)));
    let mut events = removed;
    events.extend(renamed);
    events.extend(created);
    events.extend(changed);
    WatchBatch {
        events,
        rescanned: touched.rescan.iter().cloned().collect(),
        unreadable,
    }
}

fn event_path(event: &WatchEvent) -> &Path {
    match event {
        WatchEvent::Removed(item) | WatchEvent::Created(item) | WatchEvent::Changed(item) => {
            &item.path
        }
        WatchEvent::Renamed { to, .. } => &to.path,
    }
}
