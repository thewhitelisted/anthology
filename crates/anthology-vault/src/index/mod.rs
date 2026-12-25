pub mod feed;
pub mod files;
mod seq;
mod state;
pub mod store;
pub mod vault;

use std::fmt::Debug;
use std::sync::Arc;

pub use crate::agenda_index::Edit;
pub use crate::watcher::{Kind, Meta};
pub use state::{Index, Journal};

pub type Name = Arc<[u8]>;
pub type Path = Arc<[Name]>;
pub type Content = Arc<[u8]>;
pub type Link = Arc<[u8]>;
pub type Time = i128;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    Removed(Path, Kind),
    Renamed(Path, Path, Kind, bool),
    Created(Path, Kind),
    Changed(Path, Kind),
}

impl Event {
    pub fn pre_subject(&self) -> Option<&Path> {
        match self {
            Event::Removed(p, _) | Event::Renamed(p, _, _, _) | Event::Changed(p, _) => Some(p),
            Event::Created(_, _) => None,
        }
    }

    pub fn post_subject(&self) -> Option<&Path> {
        match self {
            Event::Created(p, _) | Event::Renamed(_, p, _, _) | Event::Changed(p, _) => Some(p),
            Event::Removed(_, _) => None,
        }
    }

    fn leaves(&self) -> Option<&Path> {
        match self {
            Event::Removed(p, _) | Event::Renamed(p, _, _, _) => Some(p),
            Event::Created(_, _) | Event::Changed(_, _) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub event: Event,
    pub stat: Option<Meta>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Wrote {
    Saved(Content),
    Edited {
        id: u64,
        base: Content,
        content: Content,
        edit: Edit,
    },
    Stopped {
        id: u64,
        base: Content,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written {
    pub path: Path,
    pub what: Wrote,
    pub since: Time,
}

impl Written {
    pub fn content(&self) -> &Content {
        match &self.what {
            Wrote::Saved(c) | Wrote::Edited { content: c, .. } | Wrote::Stopped { base: c, .. } => {
                c
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Msg {
    Startup {
        table: Vec<(Path, Meta)>,
        unreadable: Vec<Path>,
    },
    Batch {
        reports: Vec<Report>,
        rescanned: Vec<Path>,
        unreadable: Vec<Path>,
        listed: Vec<Path>,
    },
    Own {
        reports: Vec<Report>,
        written: Option<Written>,
    },
    Tick,
    RootLost,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Known {
    pub stat: Option<Meta>,
    pub content: Content,
    pub since: Time,
    pub borrowed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    pub content: Option<Content>,
    pub stale: bool,
    pub links: Vec<(Link, Option<Path>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Write {
    Put(Path, Row),
    Stale(Path, bool),
    Link(Path, usize, Option<Path>),
    Drop(Path),
}

impl Write {
    pub fn path(&self) -> &Path {
        match self {
            Write::Put(p, _) | Write::Stale(p, _) | Write::Link(p, _, _) | Write::Drop(p) => p,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Change<T> {
    External {
        path: Path,
        tasks: Vec<T>,
    },
    Ours {
        path: Path,
        tasks: Vec<T>,
        id: u64,
        edit: Edit,
    },
    Failed {
        path: Path,
        id: u64,
    },
}

impl<T> Change<T> {
    pub fn path(&self) -> &Path {
        match self {
            Change::External { path, .. }
            | Change::Ours { path, .. }
            | Change::Failed { path, .. } => path,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Out<T> {
    pub reads: Vec<Path>,
    pub writes: Vec<Write>,
    pub agenda: Vec<Change<T>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parsed<T> {
    pub links: Vec<Link>,
    pub tasks: Vec<T>,
}

pub trait Env {
    type Task: Clone + Eq + Debug;
    fn fold(&self, name: &[u8]) -> Name;
    fn hidden(&self, name: &[u8]) -> bool;
    fn note(&self, name: &[u8]) -> bool;
    fn parse(&self, content: &[u8]) -> Parsed<Self::Task>;
    fn link_key(&self, src: &Path, link: &[u8]) -> Path;
    fn resolve(&self, src: &Path, link: &[u8], candidates: &[Path]) -> Option<Path>;

    fn fold_path(&self, p: &[Name]) -> Path {
        p.iter().map(|n| self.fold(n)).collect()
    }

    fn visible(&self, p: &[Name]) -> bool {
        wanted(p) && p.iter().all(|n| !self.hidden(n))
    }

    fn eligible(&self, p: &[Name]) -> bool {
        self.visible(p) && p.last().is_some_and(|n| self.note(n))
    }
}

pub trait View {
    fn read(&self, path: &Path, expected: &Meta) -> Option<Content>;
}

pub const GIT: &[u8] = b".git";

pub fn wanted(p: &[Name]) -> bool {
    !p.is_empty() && p.iter().all(|n| &**n != GIT)
}

pub fn blocked(unreadable: &[Path], p: &[Name]) -> bool {
    unreadable.iter().any(|u| p.starts_with(u))
}

pub(crate) fn next_unreadable<E: Env>(
    env: &E,
    old: &[Path],
    reports: &[Report],
    rescanned: &[Path],
    unreadable: &[Path],
    listed: &[Path],
) -> Vec<Path> {
    if old.is_empty() {
        return unreadable.to_vec();
    }
    let roots: Vec<Path> = rescanned
        .iter()
        .chain(listed)
        .chain(reports.iter().flat_map(|r| {
            r.event
                .pre_subject()
                .into_iter()
                .chain(r.event.post_subject())
        }))
        .map(|p| env.fold_path(p))
        .collect();
    let mut next: Vec<Path> = old
        .iter()
        .filter(|x| {
            if unreadable.contains(x) {
                return false;
            }
            let folded = env.fold_path(x);
            !roots.iter().any(|r| folded.starts_with(r))
        })
        .cloned()
        .collect();
    next.extend(unreadable.iter().cloned());
    next
}
