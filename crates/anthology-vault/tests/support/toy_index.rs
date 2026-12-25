use std::sync::Arc;

use anthology_vault::index::{
    Change, Content, Edit, Env, Event, Index, Kind, Known, Link, Meta, Msg, Name, Out, Parsed,
    Path, Report, Row, View, Write, Written, Wrote,
};

pub const A: u64 = 20;
pub const D: u64 = 50;
pub const SMALL_A: u64 = 10;
pub const SMALL_D: u64 = 40;
pub const SS: u64 = 14;
pub const SHARP: u64 = 24;
pub const LOOKALIKE: u64 = 34;
pub const UP: u64 = 1;

pub fn name(n: u64) -> Name {
    if n == 0 {
        Arc::from(&b".git"[..])
    } else {
        Arc::from(&n.to_be_bytes()[..])
    }
}

pub fn number(name: &[u8]) -> u64 {
    if name == b".git" {
        0
    } else {
        u64::from_be_bytes(name.try_into().expect("toy names are eight bytes"))
    }
}

pub fn path(ns: &[u64]) -> Path {
    ns.iter().map(|&n| name(n)).collect()
}

pub fn numbers(p: &[Name]) -> Vec<u64> {
    p.iter().map(|n| number(n)).collect()
}

pub fn content(n: u64) -> Content {
    Arc::from(&n.to_be_bytes()[..])
}

pub fn content_number(c: &[u8]) -> u64 {
    u64::from_be_bytes(c.try_into().expect("toy contents are eight bytes"))
}

pub fn link(ns: &[u64]) -> Link {
    ns.iter().flat_map(|n| n.to_be_bytes()).collect()
}

pub fn link_numbers(l: &[u8]) -> Vec<u64> {
    l.chunks(8)
        .map(|c| u64::from_be_bytes(c.try_into().expect("toy links are eight-byte names")))
        .collect()
}

pub fn meta(ino: u64, kind: Kind, stamp: i128, cstamp: i128) -> Meta {
    Meta {
        ino,
        kind,
        size: 0,
        mtime_ns: stamp,
        ctime_ns: cstamp,
        online_only: cstamp % 2 == 1,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ToyTask {
    pub offset: u64,
    pub status: char,
    pub text: u64,
}

pub struct Toy;

fn fold_number(n: u64) -> u64 {
    match n {
        A => SMALL_A,
        D => SMALL_D,
        SHARP | LOOKALIKE => SS,
        _ => n,
    }
}

fn task(offset: u64, text: u64) -> ToyTask {
    ToyTask {
        offset,
        status: 'o',
        text,
    }
}

fn toy_parse_text(n: u64) -> (Vec<Vec<u64>>, Vec<ToyTask>) {
    match n {
        101 => (vec![], vec![task(0, 1)]),
        102 => (vec![], vec![task(0, 1), task(20, 2)]),
        103 => (vec![vec![A]], vec![]),
        105 => (vec![vec![11], vec![UP, SMALL_A]], vec![task(5, 3)]),
        106 => (vec![vec![SHARP]], vec![]),
        107 => (vec![vec![35]], vec![]),
        108 => (vec![vec![LOOKALIKE]], vec![]),
        110 => (vec![], vec![task(0, 1), task(20, 1), task(60, 3)]),
        111 => (
            vec![],
            vec![task(0, 9), task(20, 1), task(40, 1), task(80, 3)],
        ),
        112 => (
            vec![],
            vec![
                task(0, 9),
                task(20, 1),
                task(40, 1),
                ToyTask {
                    offset: 80,
                    status: 'd',
                    text: 3,
                },
            ],
        ),
        113 => (vec![], vec![task(0, 1), task(35, 1), task(75, 3)]),
        _ => (vec![], vec![]),
    }
}

fn toy_target(src: &[Name], l: &[u8]) -> Vec<u64> {
    let mut acc = numbers(src);
    acc.pop();
    for n in link_numbers(l) {
        if n == UP {
            acc.pop();
        } else {
            acc.push(n);
        }
    }
    acc
}

impl Env for Toy {
    type Task = ToyTask;

    fn fold(&self, n: &[u8]) -> Name {
        name(fold_number(number(n)))
    }

    fn hidden(&self, n: &[u8]) -> bool {
        (60..70).contains(&number(n))
    }

    fn note(&self, n: &[u8]) -> bool {
        (10..30).contains(&number(n))
    }

    fn parse(&self, c: &[u8]) -> Parsed<ToyTask> {
        let n = content_number(c);
        let (links, tasks) = if n == 109 {
            (vec![vec![60, SMALL_A]], vec![])
        } else {
            toy_parse_text(n)
        };
        Parsed {
            links: links.iter().map(|l| link(l)).collect(),
            tasks,
        }
    }

    fn link_key(&self, src: &Path, l: &[u8]) -> Path {
        toy_target(src, l)
            .into_iter()
            .map(|n| name(fold_number(n)))
            .collect()
    }

    fn resolve(&self, src: &Path, l: &[u8], candidates: &[Path]) -> Option<Path> {
        let exact = path(&toy_target(src, l));
        if candidates.contains(&exact) {
            Some(exact)
        } else {
            candidates.iter().min().cloned()
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Disk(pub Vec<(Path, Meta, Content)>);

impl View for Disk {
    fn read(&self, p: &Path, expected: &Meta) -> Option<Content> {
        self.0
            .iter()
            .find(|(q, _, _)| q == p)
            .filter(|(_, m, _)| m == expected)
            .map(|(_, _, c)| c.clone())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub msg: Msg,
    pub view: Disk,
    pub now: i128,
}

pub fn show_path(p: &[Name]) -> String {
    if p.is_empty() {
        ".".to_owned()
    } else {
        numbers(p)
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join("/")
    }
}

fn show_kind(k: Kind) -> &'static str {
    match k {
        Kind::File => "f",
        Kind::Dir => "d",
        Kind::Symlink => "s",
    }
}

pub fn show_list<T>(items: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    let shown: Vec<String> = items.into_iter().map(f).collect();
    if shown.is_empty() {
        "-".to_owned()
    } else {
        shown.join(",")
    }
}

pub fn show_meta(m: &Meta) -> String {
    format!(
        "{}:{}:{}:{}",
        m.ino,
        show_kind(m.kind),
        m.mtime_ns,
        m.ctime_ns
    )
}

fn bit(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn show_event(e: &Event) -> String {
    match e {
        Event::Removed(p, k) => format!("r~{}~{}", show_path(p), show_kind(*k)),
        Event::Renamed(p, q, k, c) => format!(
            "n~{}~{}~{}~{}",
            show_path(p),
            show_path(q),
            show_kind(*k),
            bit(*c)
        ),
        Event::Created(p, k) => format!("c~{}~{}", show_path(p), show_kind(*k)),
        Event::Changed(p, k) => format!("h~{}~{}", show_path(p), show_kind(*k)),
    }
}

fn show_report(r: &Report) -> String {
    format!(
        "{}@{}",
        show_event(&r.event),
        r.stat.as_ref().map(show_meta).unwrap_or_else(|| "-".into())
    )
}

fn show_written(w: &Option<Written>) -> String {
    let Some(w) = w else {
        return "-".to_owned();
    };
    let what = match &w.what {
        Wrote::Saved(c) => format!("s.{}", content_number(c)),
        Wrote::Edited {
            id,
            base,
            content: c,
            edit,
        } => format!(
            "e.{id}.{}.{}.{}.{}.{}",
            content_number(base),
            content_number(c),
            edit.start,
            edit.old_len,
            edit.new_len
        ),
        Wrote::Stopped { id, base } => format!("p.{id}.{}", content_number(base)),
    };
    format!("{}~{what}~{}", show_path(&w.path), w.since)
}

fn show_table_entry((p, m): (&Path, &Meta)) -> String {
    format!("{}={}", show_path(p), show_meta(m))
}

fn show_msg(msg: &Msg) -> String {
    match msg {
        Msg::Startup { table, unreadable } => format!(
            "S {} {}",
            show_list(table.iter().map(|(p, m)| (p, m)), show_table_entry),
            show_list(unreadable, |p| show_path(p))
        ),
        Msg::Batch {
            reports,
            rescanned,
            unreadable,
            listed,
        } => format!(
            "B {} {} {} {}",
            show_list(reports, show_report),
            show_list(rescanned, |p| show_path(p)),
            show_list(unreadable, |p| show_path(p)),
            show_list(listed, |p| show_path(p))
        ),
        Msg::Own { reports, written } => format!(
            "O {} {}",
            show_list(reports, show_report),
            show_written(written)
        ),
        Msg::Tick => "T".to_owned(),
        Msg::RootLost => "L".to_owned(),
    }
}

pub fn show_step(s: &Step) -> String {
    format!(
        "{} | {} | {}",
        show_msg(&s.msg),
        show_list(&s.view.0, |(p, m, c)| format!(
            "{}={}={}",
            show_path(p),
            show_meta(m),
            content_number(c)
        )),
        s.now
    )
}

pub fn show_history(steps: &[Step]) -> String {
    steps.iter().map(show_step).collect::<Vec<_>>().join(" ; ")
}

fn show_opt_path(p: &Option<Path>) -> String {
    p.as_ref()
        .map(|p| show_path(p))
        .unwrap_or_else(|| "-".into())
}

fn show_known((ino, k): (&u64, &Known)) -> String {
    format!(
        "{ino}={}={}={}={}",
        k.stat.as_ref().map(show_meta).unwrap_or_else(|| "-".into()),
        content_number(&k.content),
        k.since,
        bit(k.borrowed)
    )
}

pub fn show_row(p: &Path, r: &Row) -> String {
    let links = if r.links.is_empty() {
        "-".to_owned()
    } else {
        r.links
            .iter()
            .map(|(l, t)| {
                let ns: Vec<String> = link_numbers(l).iter().map(u64::to_string).collect();
                let l = if ns.is_empty() {
                    ".".to_owned()
                } else {
                    ns.join("/")
                };
                format!("{l}>{}", show_opt_path(t))
            })
            .collect::<Vec<_>>()
            .join("+")
    };
    format!(
        "{}={}={}={links}",
        show_path(p),
        r.content
            .as_ref()
            .map(|c| content_number(c).to_string())
            .unwrap_or_else(|| "-".into()),
        bit(r.stale)
    )
}

fn show_write(w: &Write) -> String {
    match w {
        Write::Put(p, r) => format!("put={}", show_row(p, r)),
        Write::Stale(p, b) => format!("stale={}={}", show_path(p), bit(*b)),
        Write::Link(p, n, t) => format!("link={}={n}={}", show_path(p), show_opt_path(t)),
        Write::Drop(p) => format!("drop={}", show_path(p)),
    }
}

fn show_tasks(ts: &[ToyTask]) -> String {
    if ts.is_empty() {
        "-".to_owned()
    } else {
        ts.iter()
            .map(|t| format!("{}.{}.{}", t.offset, t.status, t.text))
            .collect::<Vec<_>>()
            .join("+")
    }
}

fn show_change(c: &Change<ToyTask>) -> String {
    match c {
        Change::External { path, tasks } => format!("x~{}~{}", show_path(path), show_tasks(tasks)),
        Change::Ours {
            path,
            tasks,
            id,
            edit,
        } => format!(
            "o~{}~{}~{id}~{}.{}.{}",
            show_path(path),
            show_tasks(tasks),
            edit.start,
            edit.old_len,
            edit.new_len
        ),
        Change::Failed { path, id } => format!("f~{}~{id}", show_path(path)),
    }
}

pub fn show_out(i: &Index, out: &Out<ToyTask>) -> String {
    [
        show_list(i.files(), show_table_entry),
        show_list(i.folders(), |(p, ino)| format!("{}={ino}", show_path(p))),
        show_list(i.unreadable(), |p| show_path(p)),
        show_list(i.ordered_memory(), |(ino, k)| show_known((&ino, k))),
        show_list(i.rows(), |(p, r)| show_row(p, r)),
        show_list(&out.reads, |p| show_path(p)),
        show_list(&out.writes, show_write),
        show_list(&out.agenda, show_change),
    ]
    .join(" | ")
}

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())].clone()
    }

    pub fn chance(&mut self, numerator: usize, denominator: usize) -> bool {
        self.below(denominator) < numerator
    }
}

const NAMES: &[u64] = &[10, 11, 12, 20, 14, 24, 35, 60, 0, 40, 50];
const FOLDERS: &[u64] = &[40, 50, 60, 41];
const CONTENTS: &[u64] = &[
    100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113,
];

fn random_path(rng: &mut Rng) -> Path {
    if rng.chance(2, 3) {
        path(&[rng.pick(NAMES)])
    } else {
        path(&[rng.pick(FOLDERS), rng.pick(NAMES)])
    }
}

fn random_meta(rng: &mut Rng, now: i128, kind: Kind) -> Meta {
    let stamp = now - rng.below(12) as i128;
    let cstamp = 2 * (now - rng.below(6) as i128) + i128::from(rng.chance(1, 4));
    meta(1 + rng.below(7) as u64, kind, stamp.max(0), cstamp.max(0))
}

fn random_kind(rng: &mut Rng) -> Kind {
    match rng.below(10) {
        0 => Kind::Dir,
        1 => Kind::Symlink,
        _ => Kind::File,
    }
}

fn evolve(rng: &mut Rng, disk: &mut Disk, now: i128) -> Vec<Event> {
    let mut events = Vec::new();
    for _ in 0..1 + rng.below(3) {
        match rng.below(6) {
            0 | 1 if !disk.0.is_empty() => {
                let n = rng.below(disk.0.len());
                let m = random_meta(rng, now, disk.0[n].1.kind);
                let m = if rng.chance(1, 2) {
                    Meta {
                        ino: disk.0[n].1.ino,
                        ..m
                    }
                } else {
                    m
                };
                disk.0[n].1 = m;
                if rng.chance(2, 3) {
                    disk.0[n].2 = content(rng.pick(CONTENTS));
                }
                events.push(Event::Changed(disk.0[n].0.clone(), m.kind));
            }
            5 if disk.0.len() > 1 && rng.chance(1, 2) => {
                let m = random_meta(rng, now, Kind::File);
                let c = content(rng.pick(CONTENTS));
                for _ in 0..2 {
                    let n = rng.below(disk.0.len());
                    disk.0[n].1 = m;
                    disk.0[n].2 = c.clone();
                    events.push(Event::Changed(disk.0[n].0.clone(), Kind::File));
                }
            }
            2 if !disk.0.is_empty() => {
                let n = rng.below(disk.0.len());
                let (p, m, _) = disk.0.remove(n);
                events.push(Event::Removed(p, m.kind));
            }
            3 if !disk.0.is_empty() => {
                let n = rng.below(disk.0.len());
                let to = random_path(rng);
                if disk.0.iter().all(|(q, _, _)| q != &to) {
                    let from = disk.0[n].0.clone();
                    disk.0[n].0 = to.clone();
                    let mut m = disk.0[n].1;
                    if rng.chance(1, 3) {
                        m.ctime_ns = 2 * now + i128::from(rng.chance(1, 2));
                        m.online_only = m.ctime_ns % 2 == 1;
                    }
                    disk.0[n].1 = m;
                    events.push(Event::Renamed(from, to, m.kind, rng.chance(1, 4)));
                }
            }
            _ => {
                let p = random_path(rng);
                if disk.0.iter().all(|(q, _, _)| q != &p) {
                    let kind = random_kind(rng);
                    let m = random_meta(rng, now, kind);
                    disk.0.push((p.clone(), m, content(rng.pick(CONTENTS))));
                    events.push(Event::Created(p, kind));
                }
            }
        }
    }
    events
}

fn stat_of(disk: &Disk, p: &Path) -> Option<Meta> {
    disk.0.iter().find(|(q, _, _)| q == p).map(|(_, m, _)| *m)
}

fn reports(rng: &mut Rng, disk: &Disk, events: Vec<Event>) -> Vec<Report> {
    let mut out: Vec<Report> = events
        .into_iter()
        .map(|e| {
            let stat = e.post_subject().and_then(|p| stat_of(disk, p));
            let stat = if rng.chance(1, 12) { None } else { stat };
            Report { event: e, stat }
        })
        .collect();
    if rng.chance(1, 8) {
        let p = random_path(rng);
        let kind = random_kind(rng);
        out.push(Report {
            event: Event::Changed(p.clone(), kind),
            stat: Some(random_meta(rng, 30, kind)),
        });
    }
    if rng.chance(1, 6) && out.len() > 1 {
        out.reverse();
    }
    out
}

fn view_of(rng: &mut Rng, disk: &Disk, now: i128) -> Disk {
    match rng.below(8) {
        0 => Disk::default(),
        1 => {
            let mut v = disk.clone();
            if !v.0.is_empty() {
                let n = rng.below(v.0.len());
                v.0[n].1 = random_meta(rng, now, v.0[n].1.kind);
            }
            v
        }
        2 => {
            let mut v = disk.clone();
            if !v.0.is_empty() {
                let n = rng.below(v.0.len());
                v.0.remove(n);
            }
            v
        }
        _ => disk.clone(),
    }
}

fn unreadable(rng: &mut Rng) -> Vec<Path> {
    if rng.chance(3, 4) {
        Vec::new()
    } else {
        (0..1 + rng.below(2))
            .map(|_| {
                if rng.chance(3, 4) {
                    path(&[rng.pick(FOLDERS)])
                } else {
                    random_path(rng)
                }
            })
            .collect()
    }
}

fn written(rng: &mut Rng, disk: &Disk, now: i128) -> Option<Written> {
    if rng.chance(1, 5) {
        return None;
    }
    let p = if !disk.0.is_empty() && rng.chance(4, 5) {
        disk.0[rng.below(disk.0.len())].0.clone()
    } else {
        random_path(rng)
    };
    let c = content(rng.pick(CONTENTS));
    let base = content(rng.pick(CONTENTS));
    let id = rng.below(4) as u64;
    let what = match rng.below(3) {
        0 => Wrote::Saved(c),
        1 => Wrote::Edited {
            id,
            base,
            content: c,
            edit: Edit {
                start: rng.below(30),
                old_len: rng.below(10),
                new_len: rng.below(10),
            },
        },
        _ => Wrote::Stopped { id, base },
    };
    Some(Written {
        path: p,
        what,
        since: now - rng.below(4) as i128,
    })
}

fn own_write(rng: &mut Rng, disk: &mut Disk, now: i128) -> Msg {
    let w = written(rng, disk, now);
    let mut events = Vec::new();
    if let Some(w) = &w
        && rng.chance(3, 4)
    {
        let m = random_meta(rng, now, Kind::File);
        let m = match disk.0.iter().find(|(q, _, _)| q == &w.path) {
            Some((_, old, _)) if rng.chance(1, 2) => Meta { ino: old.ino, ..m },
            _ => m,
        };
        let entry = (w.path.clone(), m, w.content().clone());
        match disk.0.iter().position(|(q, _, _)| q == &w.path) {
            Some(n) => disk.0[n] = entry,
            None => disk.0.push(entry),
        }
        for (q, other, c) in disk.0.iter_mut() {
            if other.ino == m.ino && q != &w.path && rng.chance(1, 2) {
                *other = m;
                *c = w.content().clone();
                events.push(Event::Changed(q.clone(), Kind::File));
            }
        }
        events.push(Event::Changed(w.path.clone(), Kind::File));
    }
    let reports = reports(rng, disk, events);
    Msg::Own {
        reports,
        written: w,
    }
}

pub fn history(rng: &mut Rng) -> Vec<Step> {
    history_with(rng, 2..9, 1)
}

pub fn long_history(rng: &mut Rng) -> Vec<Step> {
    history_with(rng, 30..61, 5)
}

fn history_with(rng: &mut Rng, steps_in: std::ops::Range<usize>, rarity: usize) -> Vec<Step> {
    let mut disk = Disk::default();
    let mut steps = Vec::new();
    let mut now: i128 = 10;
    let mut first = true;
    for _ in 0..steps_in.start + rng.below(steps_in.len()) {
        now += 1 + rng.below(8) as i128;
        let msg = if first {
            first = false;
            evolve(rng, &mut disk, now);
            evolve(rng, &mut disk, now);
            Msg::Startup {
                table: disk.0.iter().map(|(p, m, _)| (p.clone(), *m)).collect(),
                unreadable: unreadable(rng),
            }
        } else {
            let rare = rarity == 1 || rng.chance(1, rarity);
            match rng.below(12) {
                0 if rare => {
                    evolve(rng, &mut disk, now);
                    let mut table: Vec<(Path, Meta)> =
                        disk.0.iter().map(|(p, m, _)| (p.clone(), *m)).collect();
                    if rng.chance(1, 2) {
                        table.reverse();
                    }
                    Msg::Startup {
                        table,
                        unreadable: unreadable(rng),
                    }
                }
                1 => Msg::Tick,
                2 if rare => Msg::RootLost,
                3 | 4 => own_write(rng, &mut disk, now),
                _ => {
                    let events = evolve(rng, &mut disk, now);
                    let reports = reports(rng, &disk, events);
                    let rescanned = if rng.chance(1, 6) {
                        vec![path(&[rng.pick(FOLDERS)])]
                    } else {
                        Vec::new()
                    };
                    let listed = if rng.chance(1, 5) {
                        (0..1 + rng.below(2))
                            .map(|_| {
                                if rng.chance(1, 5) {
                                    path(&[])
                                } else {
                                    path(&[rng.pick(FOLDERS)])
                                }
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    Msg::Batch {
                        reports,
                        rescanned,
                        unreadable: unreadable(rng),
                        listed,
                    }
                }
            }
        };
        let view = view_of(rng, &disk, now);
        steps.push(Step { msg, view, now });
    }
    steps
}
