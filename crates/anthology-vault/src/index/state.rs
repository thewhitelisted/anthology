use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::seq::Seq;
use super::{
    Change, Content, Edit, Env, Kind, Known, Link, Meta, Msg, Out, Path, Report, Row, Time, View,
    Write, Wrote, blocked, next_unreadable, wanted,
};

#[derive(Debug, Clone, Default)]
pub struct Index {
    files: Seq<Meta>,
    folders: Seq<u64>,
    by_ino: HashMap<u64, BTreeSet<Path>>,
    unreadable: Vec<Path>,
    memory: HashMap<u64, Known>,
    rows: Seq<Row>,
    unsettled: BTreeSet<Path>,
    visible: HashMap<Path, BTreeSet<Path>>,
    users: HashMap<Path, BTreeSet<(Path, usize)>>,
    journal: Journal,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Journal {
    pub files: BTreeSet<Path>,
    pub folders: BTreeSet<Path>,
    pub inos: BTreeSet<u64>,
    pub rows: BTreeSet<Path>,
    pub unreadable: bool,
}

#[derive(Default)]
struct Before {
    meta: HashMap<Path, Option<Meta>>,
    known: HashMap<u64, Option<Known>>,
    holds: HashMap<u64, bool>,
}

struct WriteBack {
    path: Path,
    id: u64,
    base: Content,
    content: Content,
    edit: Option<Edit>,
}

fn write_back(msg: &Msg) -> Option<WriteBack> {
    let Msg::Own {
        written: Some(w), ..
    } = msg
    else {
        return None;
    };
    match &w.what {
        Wrote::Saved(_) => None,
        Wrote::Edited {
            id,
            base,
            content,
            edit,
        } => Some(WriteBack {
            path: w.path.clone(),
            id: *id,
            base: base.clone(),
            content: content.clone(),
            edit: Some(*edit),
        }),
        Wrote::Stopped { id, base } => Some(WriteBack {
            path: w.path.clone(),
            id: *id,
            base: base.clone(),
            content: base.clone(),
            edit: None,
        }),
    }
}

fn racy(k: &Known) -> bool {
    k.stat.is_some_and(|m| k.since <= m.mtime_ns)
}

fn unless_racy(mut k: Known) -> Known {
    if racy(&k) {
        k.stat = None;
    }
    k
}

fn tasks_of<E: Env>(env: &E, content: Option<&Content>) -> Vec<E::Task> {
    content.map(|c| env.parse(c).tasks).unwrap_or_default()
}

fn outside<E: Env>(
    env: &E,
    p: &Path,
    old: Option<&Content>,
    new: Option<&Content>,
    into: &mut Vec<Change<E::Task>>,
) {
    if old != new {
        into.push(Change::External {
            path: p.clone(),
            tasks: tasks_of(env, new),
        });
    }
}

impl Index {
    pub fn new() -> Index {
        Index::default()
    }

    pub fn from_parts<E: Env>(
        env: &E,
        files: Vec<(i64, Path, Meta)>,
        folders: Vec<(i64, Path, u64)>,
        unreadable: Vec<Path>,
        memory: Vec<(u64, Known)>,
        rows: Vec<(i64, Path, Row)>,
    ) -> Index {
        let mut index = Index {
            unreadable,
            memory: memory.into_iter().collect(),
            ..Index::default()
        };
        for (key, p, m) in files {
            index.by_ino.entry(m.ino).or_default().insert(p.clone());
            if env.visible(&p) {
                index
                    .visible
                    .entry(env.fold_path(&p))
                    .or_default()
                    .insert(p.clone());
            }
            index.files.insert_at(key, p, m);
        }
        for (key, p, ino) in folders {
            index.folders.insert_at(key, p, ino);
        }
        for (key, p, row) in rows {
            index.add_users(env, &p, &row.links);
            index.rows.insert_at(key, p, row);
        }
        let all: Vec<Path> = index.files.paths().cloned().collect();
        for p in all {
            if index.unfit(env, &p) {
                index.unsettled.insert(p);
            }
        }
        index
    }

    pub fn journal(&self) -> &Journal {
        &self.journal
    }

    pub fn clear_journal(&mut self) {
        self.journal = Journal::default();
    }

    pub fn file_key(&self, p: &Path) -> Option<i64> {
        self.files.key(p)
    }

    pub fn folder(&self, p: &Path) -> Option<(i64, u64)> {
        Some((self.folders.key(p)?, *self.folders.get(p)?))
    }

    pub fn row_key(&self, p: &Path) -> Option<i64> {
        self.rows.key(p)
    }

    pub fn files_keyed(&self) -> impl Iterator<Item = (i64, &Path, &Meta)> {
        self.files.iter_keyed()
    }

    pub fn folders_keyed(&self) -> impl Iterator<Item = (i64, &Path, &u64)> {
        self.folders.iter_keyed()
    }

    pub fn rows_keyed(&self) -> impl Iterator<Item = (i64, &Path, &Row)> {
        self.rows.iter_keyed()
    }

    pub fn files(&self) -> impl Iterator<Item = (&Path, &Meta)> {
        self.files.iter()
    }

    pub fn folders(&self) -> impl Iterator<Item = (&Path, &u64)> {
        self.folders.iter()
    }

    pub fn unreadable(&self) -> &[Path] {
        &self.unreadable
    }

    pub fn memory(&self) -> impl Iterator<Item = (&u64, &Known)> {
        self.memory.iter()
    }

    pub fn rows(&self) -> impl Iterator<Item = (&Path, &Row)> {
        self.rows.iter()
    }

    pub fn row(&self, p: &Path) -> Option<&Row> {
        self.rows.get(p)
    }

    pub fn file(&self, p: &Path) -> Option<&Meta> {
        self.files.get(p)
    }

    pub fn known(&self, ino: u64) -> Option<&Known> {
        self.memory.get(&ino)
    }

    fn fits(&self, m: &Meta) -> bool {
        self.memory
            .get(&m.ino)
            .is_some_and(|k| k.stat.as_ref() == Some(m))
    }

    fn unfit<E: Env>(&self, env: &E, p: &Path) -> bool {
        self.files.get(p).is_some_and(|m| {
            env.eligible(p) && !m.online_only && !blocked(&self.unreadable, p) && !self.fits(m)
        })
    }

    fn online_in(&self, ino: u64) -> bool {
        self.by_ino.get(&ino).is_some_and(|ps| {
            ps.iter()
                .any(|p| self.files.get(p).is_some_and(|m| m.online_only))
        })
    }

    fn holds(&self, ino: u64) -> bool {
        self.by_ino.get(&ino).is_some_and(|ps| !ps.is_empty())
    }

    fn add_users<E: Env>(&mut self, env: &E, p: &Path, links: &[(Link, Option<Path>)]) {
        for (n, (l, _)) in links.iter().enumerate() {
            self.users
                .entry(env.link_key(p, l))
                .or_default()
                .insert((p.clone(), n));
        }
    }

    fn drop_users<E: Env>(&mut self, env: &E, p: &Path, links: &[(Link, Option<Path>)]) {
        for (n, (l, _)) in links.iter().enumerate() {
            let key = env.link_key(p, l);
            if let Some(set) = self.users.get_mut(&key) {
                set.remove(&(p.clone(), n));
                if set.is_empty() {
                    self.users.remove(&key);
                }
            }
        }
    }

    fn note_holds(&self, before: &mut Before, ino: u64) {
        before.holds.entry(ino).or_insert_with(|| self.holds(ino));
    }

    fn set_file(&mut self, before: &mut Before, p: &Path, new: Option<(i64, Meta)>) {
        let old = self.files.get(p).copied();
        before.meta.entry(p.clone()).or_insert(old);
        self.journal.files.insert(p.clone());
        if let Some(o) = old {
            self.note_holds(before, o.ino);
            self.files.remove(p);
            if let Some(set) = self.by_ino.get_mut(&o.ino) {
                set.remove(p);
                if set.is_empty() {
                    self.by_ino.remove(&o.ino);
                }
            }
        }
        if let Some((key, m)) = new {
            self.note_holds(before, m.ino);
            self.files.insert_at(key, p.clone(), m);
            self.by_ino.entry(m.ino).or_default().insert(p.clone());
        }
    }

    fn update_file(&mut self, before: &mut Before, p: &Path, m: Meta) {
        let key = self
            .files
            .key(p)
            .expect("update_file is called only for paths in the table");
        self.set_file(before, p, Some((key, m)));
    }

    fn load_table(&mut self, before: &mut Before, table: &[(Path, Meta)]) {
        let mut first: HashMap<&Path, Meta> = HashMap::new();
        let mut last: HashMap<&Path, usize> = HashMap::new();
        for (n, (p, m)) in table.iter().enumerate() {
            first.entry(p).or_insert(*m);
            last.insert(p, n);
        }
        let mut order: Vec<(&Path, usize)> = last.into_iter().collect();
        order.sort_by_key(|(_, n)| *n);
        let old: Vec<Path> = self.files.paths().cloned().collect();
        for p in &old {
            self.set_file(before, p, None);
        }
        self.journal.folders.extend(self.folders.paths().cloned());
        self.folders = Seq::default();
        let mut key = 0;
        for (p, _) in order {
            let m = first[p];
            if !wanted(p) {
                continue;
            }
            match m.kind {
                Kind::File => {
                    self.set_file(before, p, Some((key, m)));
                    key += 1;
                }
                Kind::Dir => {
                    self.journal.folders.insert(p.clone());
                    self.folders.push(p.clone(), m.ino);
                }
                Kind::Symlink => {}
            }
        }
    }

    fn follow(&mut self, before: &mut Before, reports: &[Report]) {
        let mut first: HashMap<&Path, Meta> = HashMap::new();
        let mut last: HashMap<&Path, usize> = HashMap::new();
        for (n, r) in reports.iter().enumerate() {
            if let (Some(p), Some(m)) = (r.event.post_subject(), r.stat) {
                first.entry(p).or_insert(m);
                last.insert(p, n);
            }
        }
        let leaving: HashSet<&Path> = reports.iter().filter_map(|r| r.event.leaves()).collect();
        let fmin = self.files.first_key();
        let fmax = self.files.last_key();
        let dmin = self.folders.first_key();
        let mut fresh: Vec<(&Path, usize)> = Vec::new();
        let mut to_dir: Vec<(i64, &Path, u64)> = Vec::new();
        let mut to_file: Vec<(i64, &Path, Meta)> = Vec::new();
        for (&p, &n) in &last {
            let m = first[p];
            let kept = !leaving.contains(p);
            let file_key = if kept { self.files.key(p) } else { None };
            let dir_key = if kept { self.folders.key(p) } else { None };
            match (file_key, dir_key, m.kind) {
                (Some(_), _, Kind::File) => self.update_file(before, p, m),
                (_, Some(_), Kind::Dir) => {
                    self.journal.folders.insert(p.clone());
                    self.folders.set(p, m.ino);
                }
                (Some(k), _, Kind::Dir) => to_dir.push((k, p, m.ino)),
                (_, Some(k), Kind::File) => to_file.push((k, p, m)),
                (Some(_), _, Kind::Symlink) => self.set_file(before, p, None),
                (_, Some(_), Kind::Symlink) => {
                    self.journal.folders.insert(p.clone());
                    self.folders.remove(p);
                }
                (None, None, _) => fresh.push((p, n)),
            }
        }
        for p in &leaving {
            if self.files.contains(p) {
                self.set_file(before, p, None);
            }
            if self.folders.remove(p).is_some() {
                self.journal.folders.insert((*p).clone());
            }
        }
        to_dir.sort_by_key(|x| x.0);
        to_file.sort_by_key(|x| x.0);
        fresh.sort_by_key(|x| x.1);
        for (_, p, _) in &to_dir {
            self.set_file(before, p, None);
        }
        for (_, p, _) in &to_file {
            self.journal.folders.insert((*p).clone());
            self.folders.remove(p);
        }
        let new_files: Vec<(&Path, Meta)> = fresh
            .iter()
            .filter(|(p, _)| wanted(p) && first[p].kind == Kind::File)
            .map(|(p, _)| (*p, first[p]))
            .collect();
        let new_dirs: Vec<(&Path, u64)> = fresh
            .iter()
            .filter(|(p, _)| wanted(p) && first[p].kind == Kind::Dir)
            .map(|(p, _)| (*p, first[p].ino))
            .collect();
        let nf = new_files.len() as i64;
        for (n, (p, m)) in new_files.into_iter().enumerate() {
            self.set_file(before, p, Some((fmin - nf + n as i64, m)));
        }
        for (n, (_, p, m)) in to_file.into_iter().enumerate() {
            self.set_file(before, p, Some((fmax + 1 + n as i64, m)));
        }
        let md = to_dir.len() as i64;
        let nd = new_dirs.len() as i64;
        for (n, (_, p, ino)) in to_dir.into_iter().enumerate() {
            self.journal.folders.insert(p.clone());
            self.folders.insert_at(dmin - md + n as i64, p.clone(), ino);
        }
        for (n, (p, ino)) in new_dirs.into_iter().enumerate() {
            self.journal.folders.insert(p.clone());
            self.folders
                .insert_at(dmin - md - nd + n as i64, p.clone(), ino);
        }
    }

    fn old_meta(&self, before: &Before, p: &Path) -> Option<Meta> {
        match before.meta.get(p) {
            Some(m) => *m,
            None => self.files.get(p).copied(),
        }
    }

    fn old_known<'a>(&'a self, before: &'a Before, ino: u64) -> Option<&'a Known> {
        match before.known.get(&ino) {
            Some(k) => k.as_ref(),
            None => self.memory.get(&ino),
        }
    }

    fn set_known(&mut self, before: &mut Before, ino: u64, k: Option<Known>) {
        let old = self.memory.get(&ino).cloned();
        before.known.entry(ino).or_insert(old);
        self.journal.inos.insert(ino);
        match k {
            Some(k) => {
                self.memory.insert(ino, k);
            }
            None => {
                self.memory.remove(&ino);
            }
        }
    }

    fn carried(&self, before: &Before, ino: u64) -> Option<Known> {
        let online = self.online_in(ino);
        let own = self
            .old_known(before, ino)
            .filter(|k| !(k.borrowed && online));
        if let Some(k) = own {
            return Some(k.clone());
        }
        let held_before = |n: u64| before.holds.get(&n).copied().unwrap_or(self.holds(n));
        let mut best: Option<(&Path, Known)> = None;
        for p in self.by_ino.get(&ino).into_iter().flatten() {
            let Some(o) = self.old_meta(before, p).map(|m| m.ino) else {
                continue;
            };
            if o == ino {
                continue;
            }
            let Some(k) = self.old_known(before, o) else {
                continue;
            };
            let extra = self.holds(o) || held_before(ino);
            if online && (k.borrowed || extra) {
                continue;
            }
            let k = Known {
                stat: None,
                borrowed: k.borrowed || extra,
                ..k.clone()
            };
            let better = match &best {
                None => true,
                Some((q, b)) => b.since < k.since || (b.since == k.since && p <= *q),
            };
            if better {
                best = Some((p, k));
            }
        }
        best.map(|(_, k)| k)
    }

    fn named_inos<E: Env>(&self, env: &E, msg: &Msg) -> BTreeSet<u64> {
        let mut inos = BTreeSet::new();
        let mut add = |p: &Path| {
            if let Some(m) = self.files.get(p) {
                inos.insert(m.ino);
            }
        };
        match msg {
            Msg::Startup { .. } => {
                for (_, m) in self.files.iter() {
                    inos.insert(m.ino);
                }
            }
            Msg::Batch {
                reports, rescanned, ..
            } => {
                for r in reports {
                    r.event.pre_subject().into_iter().for_each(&mut add);
                    r.event.post_subject().into_iter().for_each(&mut add);
                }
                if !rescanned.is_empty() {
                    let roots: Vec<Path> = rescanned.iter().map(|r| env.fold_path(r)).collect();
                    for (p, m) in self.files.iter() {
                        let folded = env.fold_path(p);
                        if roots.iter().any(|r| folded.starts_with(r)) {
                            inos.insert(m.ino);
                        }
                    }
                }
            }
            Msg::Own { reports, .. } => {
                for r in reports {
                    r.event.pre_subject().into_iter().for_each(&mut add);
                    r.event.post_subject().into_iter().for_each(&mut add);
                }
            }
            Msg::Tick | Msg::RootLost => {}
        }
        inos
    }

    fn paths_of(&self, inos: impl IntoIterator<Item = u64>, into: &mut BTreeSet<Path>) {
        for ino in inos {
            if let Some(ps) = self.by_ino.get(&ino) {
                into.extend(ps.iter().cloned());
            }
        }
    }

    pub fn step<E: Env, V: View>(
        &mut self,
        env: &E,
        view: &V,
        msg: &Msg,
        now: Time,
    ) -> Out<E::Task> {
        let mut out = Out {
            reads: Vec::new(),
            writes: Vec::new(),
            agenda: Vec::new(),
        };
        let mut before = Before::default();
        let old_unreadable = self.unreadable.clone();
        match msg {
            Msg::RootLost => return out,
            Msg::Startup { table, unreadable } => {
                self.unreadable = unreadable.clone();
                self.load_table(&mut before, table);
            }
            Msg::Batch {
                reports,
                rescanned,
                unreadable,
                listed,
            } => {
                self.unreadable =
                    next_unreadable(env, &old_unreadable, reports, rescanned, unreadable, listed);
                self.follow(&mut before, reports);
            }
            Msg::Own { reports, .. } => self.follow(&mut before, reports),
            Msg::Tick => {}
        }
        if self.unreadable != old_unreadable {
            self.journal.unreadable = true;
        }
        before
            .meta
            .retain(|p, old| old.as_ref() != self.files.get(p));
        let dirty: BTreeSet<Path> = before.meta.keys().cloned().collect();

        let mut dirty_inos = BTreeSet::new();
        for p in &dirty {
            dirty_inos.extend(self.old_meta(&before, p).map(|m| m.ino));
            dirty_inos.extend(self.files.get(p).map(|m| m.ino));
        }
        let carried: Vec<(u64, Option<Known>)> = dirty_inos
            .iter()
            .map(|&n| {
                let k = if self.holds(n) {
                    self.carried(&before, n)
                } else {
                    None
                };
                (n, k)
            })
            .collect();
        for (n, k) in carried {
            if self.memory.get(&n) != k.as_ref() {
                self.set_known(&mut before, n, k);
            }
        }

        for n in self.named_inos(env, msg) {
            if let Some(k) = self.memory.get(&n)
                && racy(k)
            {
                let k = unless_racy(k.clone());
                self.set_known(&mut before, n, Some(k));
            }
        }

        if let Msg::Own {
            written: Some(w), ..
        } = msg
            && let Some(m) = self.files.get(&w.path).copied()
        {
            let k = unless_racy(Known {
                stat: Some(m),
                content: w.content().clone(),
                since: w.since,
                borrowed: false,
            });
            self.set_known(&mut before, m.ino, Some(k));
        }

        let mut shifted_block = BTreeSet::new();
        if old_unreadable != self.unreadable {
            for p in self.files.paths().chain(self.rows.paths()) {
                if blocked(&old_unreadable, p) != blocked(&self.unreadable, p) {
                    shifted_block.insert(p.clone());
                }
            }
        }

        let mut maybe: BTreeSet<Path> = dirty.clone();
        maybe.extend(shifted_block.iter().cloned());
        self.paths_of(before.known.keys().copied(), &mut maybe);
        let mut first_look: BTreeSet<Path> = self.unsettled.clone();
        first_look.extend(maybe.iter().cloned());
        let unfit_inos: BTreeSet<u64> = first_look
            .iter()
            .filter(|p| self.unfit(env, p))
            .filter_map(|p| self.files.get(p).map(|m| m.ino))
            .collect();
        let mut looking: Vec<(i64, Path)> = Vec::new();
        for ino in &unfit_inos {
            for p in self.by_ino.get(ino).into_iter().flatten() {
                let key = self
                    .files
                    .key(p)
                    .expect("by_ino lists only paths in the table");
                looking.push((key, p.clone()));
            }
        }
        looking.sort();
        for (_, p) in &looking {
            if !self.unfit(env, p) {
                continue;
            }
            let m = *self
                .files
                .get(p)
                .expect("looking lists only paths in the table");
            let Some(content) = view.read(p, &m) else {
                continue;
            };
            self.set_known(
                &mut before,
                m.ino,
                Some(Known {
                    stat: Some(m),
                    content,
                    since: now,
                    borrowed: false,
                }),
            );
            out.reads.push(p.clone());
        }

        before
            .known
            .retain(|ino, old| old.as_ref() != self.memory.get(ino));
        let mut recheck: BTreeSet<Path> = maybe;
        self.paths_of(before.known.keys().copied(), &mut recheck);
        recheck.extend(looking.into_iter().map(|(_, p)| p));
        for p in recheck {
            if self.unfit(env, &p) {
                self.unsettled.insert(p);
            } else {
                self.unsettled.remove(&p);
            }
        }

        let mut candidates: BTreeSet<Path> = dirty.clone();
        candidates.extend(shifted_block.iter().cloned());
        self.paths_of(before.known.keys().copied(), &mut candidates);
        let mut fresh_scope: Vec<(i64, Path)> = Vec::new();
        let mut row_scope: Vec<(i64, Path)> = Vec::new();
        for p in candidates {
            let old_m = self.old_meta(&before, &p);
            let new_m = self.files.get(&p).copied();
            let touched = old_m != new_m
                || old_m.and_then(|m| self.old_known(&before, m.ino))
                    != new_m.and_then(|m| self.memory.get(&m.ino))
                || blocked(&old_unreadable, &p) != blocked(&self.unreadable, &p);
            if !touched {
                continue;
            }
            if let Some(k) = self.rows.key(&p) {
                row_scope.push((k, p));
            } else if let Some(k) = self.files.key(&p) {
                fresh_scope.push((k, p));
            }
        }
        fresh_scope.sort();
        row_scope.sort();
        let scope: Vec<Path> = fresh_scope
            .into_iter()
            .chain(row_scope)
            .map(|(_, p)| p)
            .collect();

        let settled: Vec<(Path, Option<Row>)> = scope
            .iter()
            .map(|p| (p.clone(), self.settle(env, p)))
            .collect();
        let indexed_now: HashMap<&Path, bool> =
            settled.iter().map(|(p, r)| (p, r.is_some())).collect();

        let mut moved_keys: BTreeSet<Path> = BTreeSet::new();
        for p in &dirty {
            if !env.visible(p) {
                continue;
            }
            let was = self.old_meta(&before, p).is_some();
            let is = self.files.contains(p);
            if was == is {
                continue;
            }
            let key = env.fold_path(p);
            if is {
                self.visible
                    .entry(key.clone())
                    .or_default()
                    .insert(p.clone());
            } else if let Some(set) = self.visible.get_mut(&key) {
                set.remove(p);
                if set.is_empty() {
                    self.visible.remove(&key);
                }
            }
            moved_keys.insert(key);
        }

        let target = |src: &Path, l: &Link| -> Option<Path> {
            let key = env.link_key(src, l);
            let candidates: Vec<Path> = self
                .visible
                .get(&key)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            env.resolve(src, l, &candidates).filter(|t| {
                indexed_now
                    .get(t)
                    .copied()
                    .unwrap_or_else(|| self.rows.contains(t))
            })
        };
        let mut cached_tasks: HashMap<Path, (Content, Vec<E::Task>)> = HashMap::new();
        let mut linked = |p: &Path, mut row: Row| -> Row {
            if let Some(c) = &row.content {
                let parsed = env.parse(c);
                row.links = parsed
                    .links
                    .into_iter()
                    .map(|l| {
                        let t = target(p, &l);
                        (l, t)
                    })
                    .collect();
                cached_tasks.insert(p.clone(), (c.clone(), parsed.tasks));
            }
            row
        };

        let mut rewritten: HashSet<Path> = HashSet::new();
        for (p, new) in &settled {
            match (self.rows.get(p), new) {
                (None, None) => {}
                (Some(_), None) => {
                    rewritten.insert(p.clone());
                    out.writes.push(Write::Drop(p.clone()));
                }
                (None, Some(n)) => {
                    rewritten.insert(p.clone());
                    out.writes.push(Write::Put(p.clone(), linked(p, n.clone())));
                }
                (Some(o), Some(n)) => {
                    if o.content == n.content {
                        if o.stale != n.stale {
                            out.writes.push(Write::Stale(p.clone(), n.stale));
                        }
                    } else {
                        rewritten.insert(p.clone());
                        out.writes.push(Write::Put(p.clone(), linked(p, n.clone())));
                    }
                }
            }
        }
        let mut relink: Vec<(i64, Path, usize)> = Vec::new();
        for key in &moved_keys {
            for (p, n) in self.users.get(key).into_iter().flatten() {
                if rewritten.contains(p) {
                    continue;
                }
                let k = self.rows.key(p).expect("users lists only links of rows");
                relink.push((k, p.clone(), *n));
            }
        }
        relink.sort();
        for (_, p, n) in relink {
            let row = self.rows.get(&p).expect("relink lists only rows");
            let (l, t) = &row.links[n];
            let t2 = target(&p, l);
            if &t2 != t {
                out.writes.push(Write::Link(p, n, t2));
            }
        }

        let back = write_back(msg);
        let mut old_content: HashMap<Path, Option<Content>> = HashMap::new();
        for p in scope.iter().chain(back.as_ref().map(|b| &b.path)) {
            old_content.insert(p.clone(), self.rows.get(p).and_then(|r| r.content.clone()));
        }
        for w in &out.writes {
            self.apply(env, w);
        }

        let content_now = |p: &Path| self.rows.get(p).and_then(|r| r.content.clone());
        let shown = |p: &Path, c: &Content| self.rows.get(p).map(|_| c.clone());
        if let Some(b) = &back {
            let base = shown(&b.path, &b.base);
            let after = if b.edit.is_none() {
                base.clone()
            } else {
                shown(&b.path, &b.content)
            };
            outside(
                env,
                &b.path,
                old_content[&b.path].as_ref(),
                base.as_ref(),
                &mut out.agenda,
            );
            out.agenda.push(match b.edit {
                Some(edit) => Change::Ours {
                    path: b.path.clone(),
                    tasks: tasks_of(env, shown(&b.path, &b.content).as_ref()),
                    id: b.id,
                    edit,
                },
                None => Change::Failed {
                    path: b.path.clone(),
                    id: b.id,
                },
            });
            outside(
                env,
                &b.path,
                after.as_ref(),
                content_now(&b.path).as_ref(),
                &mut out.agenda,
            );
        }
        for p in &scope {
            if back.as_ref().is_some_and(|b| &b.path == p) {
                continue;
            }
            let old = old_content[p].as_ref();
            let new = content_now(p);
            if old != new.as_ref() {
                let tasks = match (new.as_ref(), cached_tasks.remove(p)) {
                    (Some(c), Some((cached_c, tasks))) if &cached_c == c => tasks,
                    _ => tasks_of(env, new.as_ref()),
                };
                out.agenda.push(Change::External {
                    path: p.clone(),
                    tasks,
                });
            }
        }
        out
    }

    fn settle<E: Env>(&self, env: &E, p: &Path) -> Option<Row> {
        let m = self.files.get(p)?;
        if !env.eligible(p) {
            return None;
        }
        Some(Row {
            content: self.memory.get(&m.ino).map(|k| k.content.clone()),
            stale: m.online_only || blocked(&self.unreadable, p) || !self.fits(m),
            links: Vec::new(),
        })
    }

    fn apply<E: Env>(&mut self, env: &E, w: &Write) {
        self.journal.rows.insert(w.path().clone());
        match w {
            Write::Put(p, row) => {
                if let Some(old) = self.rows.get(p).cloned() {
                    self.drop_users(env, p, &old.links);
                    self.rows.set(p, row.clone());
                } else {
                    self.rows.push(p.clone(), row.clone());
                }
                self.add_users(env, p, &row.links);
            }
            Write::Stale(p, b) => {
                if let Some(r) = self.rows.get_mut(p) {
                    r.stale = *b;
                }
            }
            Write::Link(p, n, t) => {
                if let Some(r) = self.rows.get_mut(p)
                    && let Some(l) = r.links.get_mut(*n)
                {
                    l.1 = t.clone();
                }
            }
            Write::Drop(p) => {
                if let Some(old) = self.rows.remove(p) {
                    self.drop_users(env, p, &old.links);
                }
            }
        }
    }

    pub fn ordered_memory(&self) -> BTreeMap<u64, &Known> {
        self.memory.iter().map(|(k, v)| (*k, v)).collect()
    }
}
