use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;

use super::{
    Env, Event, Meta, Msg, Name, Path, Report, Time, Written, Wrote, blocked, next_unreadable,
};
use crate::watcher::{OwnWrite, Shadow, WatchBatch, WatchEvent, WatchMessage};

pub fn path_of(rel: &std::path::Path) -> Path {
    rel.components()
        .map(|c| Name::from(c.as_os_str().as_bytes()))
        .collect()
}

pub fn rel_of(p: &Path) -> PathBuf {
    p.iter().map(|n| OsStr::from_bytes(n)).collect()
}

pub fn resolution_of(fs_type: &[u8]) -> Time {
    match fs_type {
        b"apfs" => 1,
        b"hfs" => 1_000_000_000,
        _ => 2_000_000_000,
    }
}

pub fn time_resolution(root: &std::path::Path) -> io::Result<Time> {
    let stat = rustix::fs::statfs(root)?;
    let name: Vec<u8> = stat
        .f_fstypename
        .iter()
        .take_while(|&&c| c != 0)
        .map(|&c| c as u8)
        .collect();
    Ok(resolution_of(&name))
}

pub fn floor(t: Time, resolution: Time) -> Time {
    t - t.rem_euclid(resolution.max(1))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fed {
    Index(Msg),
    Failed { path: Path, id: u64 },
}

#[derive(Debug, Clone)]
pub struct Feed<E> {
    env: E,
    resolution: Time,
    unreadable: Vec<Path>,
    lost: bool,
}

fn table_of(entries: &[(PathBuf, Meta)]) -> BTreeMap<Path, Meta> {
    entries.iter().map(|(p, m)| (path_of(p), *m)).collect()
}

impl<E: Env> Feed<E> {
    pub fn new(env: E, resolution: Time) -> Feed<E> {
        Feed {
            env,
            resolution,
            unreadable: Vec::new(),
            lost: false,
        }
    }

    pub fn now(&self, t: Time) -> Time {
        floor(t, self.resolution)
    }

    fn spelled(
        &self,
        unreadable: &[(PathBuf, io::ErrorKind)],
        table: &BTreeMap<Path, Meta>,
    ) -> Vec<Path> {
        let mut out: Vec<Path> = Vec::new();
        for (rel, _) in unreadable {
            let reported = path_of(rel);
            let folded = self.env.fold_path(&reported);
            let mut found: Vec<Path> = table
                .keys()
                .filter(|p| self.env.fold_path(p) == folded)
                .cloned()
                .collect();
            if found.is_empty() {
                found.push(reported);
            }
            for p in found {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
        out
    }

    pub fn startup(&mut self, shadow: &Shadow, unreadable: &[(PathBuf, io::ErrorKind)]) -> Msg {
        let table: Vec<(Path, Meta)> = shadow.iter().map(|(p, m)| (path_of(p), *m)).collect();
        let keyed: BTreeMap<Path, Meta> = table.iter().cloned().collect();
        let unreadable = self.spelled(unreadable, &keyed);
        self.unreadable = unreadable.clone();
        self.lost = false;
        Msg::Startup { table, unreadable }
    }

    pub fn message(&mut self, message: &WatchMessage) -> Option<Fed> {
        match message {
            WatchMessage::Batch(batch) => Some(Fed::Index(self.batch(batch))),
            WatchMessage::Own(own) => Some(self.own(own)),
            WatchMessage::RootLost => {
                self.lost = true;
                Some(Fed::Index(Msg::RootLost))
            }
            WatchMessage::Stopped(_) => None,
        }
    }

    pub fn batch(&mut self, batch: &WatchBatch) -> Msg {
        let table = table_of(&batch.table);
        let mut reports: Vec<Report> = Vec::new();
        let mut named: BTreeSet<Path> = BTreeSet::new();
        for event in &batch.events {
            let event = match event {
                WatchEvent::Removed { was } => Event::Removed(path_of(&was.path), was.kind),
                WatchEvent::Renamed {
                    from,
                    to,
                    content_changed,
                } => Event::Renamed(
                    path_of(&from.path),
                    path_of(&to.path),
                    to.kind,
                    *content_changed,
                ),
                WatchEvent::Created { now } => Event::Created(path_of(&now.path), now.kind),
                WatchEvent::Changed { now } => Event::Changed(path_of(&now.path), now.kind),
            };
            named.extend(event.post_subject().cloned());
            let stat = event.post_subject().and_then(|p| table.get(p).copied());
            reports.push(Report { event, stat });
        }
        for (p, m) in &table {
            if !named.contains(p) {
                reports.push(Report {
                    event: Event::Changed(p.clone(), m.kind),
                    stat: Some(*m),
                });
            }
        }
        let unreadable = self.spelled(&batch.unreadable, &table);
        let listed: Vec<Path> = batch.listed.iter().map(|l| path_of(l)).collect();
        let mut rescanned: Vec<Path> = batch.rescanned.iter().map(|r| path_of(r)).collect();
        if std::mem::take(&mut self.lost) && !rescanned.iter().any(|r| r.is_empty()) {
            rescanned.push(Path::from(Vec::new()));
        }
        let next = next_unreadable(
            &self.env,
            &self.unreadable,
            &reports,
            &rescanned,
            &unreadable,
            &listed,
        );
        let mut extra: Vec<Path> = self
            .unreadable
            .iter()
            .filter(|u| !blocked(&next, u))
            .cloned()
            .collect();
        extra.sort_by_key(|p| p.len());
        for p in extra {
            let folded = self.env.fold_path(&p);
            if !rescanned
                .iter()
                .any(|r| folded.starts_with(&self.env.fold_path(r)))
            {
                rescanned.push(p);
            }
        }
        self.unreadable = next;
        Msg::Batch {
            reports,
            rescanned,
            unreadable,
            listed,
        }
    }

    pub fn own(&mut self, own: &OwnWrite) -> Fed {
        let path = path_of(&own.path);
        let failed = |id: u64| Fed::Failed {
            path: path.clone(),
            id,
        };
        if own.table.is_empty() {
            return match &own.what {
                Wrote::Saved(_) => Fed::Index(Msg::Own {
                    reports: Vec::new(),
                    written: None,
                }),
                Wrote::Edited { id, .. } | Wrote::Stopped { id, .. } => failed(*id),
            };
        }
        let reports = own
            .table
            .iter()
            .map(|(p, m)| Report {
                event: Event::Changed(path_of(p), m.kind),
                stat: Some(*m),
            })
            .collect();
        Fed::Index(Msg::Own {
            reports,
            written: Some(Written {
                path,
                what: own.what.clone(),
                since: self.now(own.since),
            }),
        })
    }
}
