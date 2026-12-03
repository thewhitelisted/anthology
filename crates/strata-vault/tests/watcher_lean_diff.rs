use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;
use strata_vault::watcher::{
    FsView, Item, Kind, Meta, Observed, Shadow, Touched, WatchEvent, normalise,
};

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "the 26 recorded FSEvents fixtures, batches as recorded and merged, locate off and on",
        "lean_watch_model_matches_rust",
    ),
    (
        "random well-formed disk, shadow and batch triples: creates, writes, chmods, removes, renames, \
         dir moves, swaps, rename chains, replacements, kind changes, inode reuse, hard links, \
         symlinks, .git paths and hard links into .git, stale shadows",
        "lean_watch_model_matches_rust",
    ),
    (
        "touched sets that are complete, partial, padded with unrelated paths, the root and .git paths",
        "lean_watch_model_matches_rust",
    ),
    (
        "rescans of the root and of single folders; locate off, complete and partial",
        "lean_watch_model_matches_rust",
    ),
    (
        "every single-rule variant of the model differs from the agreed model on some case",
        "lean_watch_model_matches_rust",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("watcher_lean_diff.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

const NAMES: [&str; 8] = [".git", "a.md", "b.md", "d", "e", ".h", "x.md", "y"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct M {
    ino: u64,
    kind: Kind,
    stamp: u64,
    cstamp: u64,
}

type Lp = Vec<u32>;
type Table = BTreeMap<Lp, M>;

fn to_meta(m: M) -> Meta {
    Meta {
        ino: m.ino,
        kind: m.kind,
        size: m.stamp % 3,
        mtime_ns: i128::from(m.stamp / 3),
        ctime_ns: i128::from(m.cstamp),
    }
}

fn from_meta(m: &Meta) -> M {
    let mtime = u64::try_from(m.mtime_ns).expect("model mtimes are small and positive");
    let ctime = u64::try_from(m.ctime_ns).expect("model ctimes are small and positive");
    M {
        ino: m.ino,
        kind: m.kind,
        stamp: mtime * 3 + m.size,
        cstamp: ctime,
    }
}

struct Names {
    names: Vec<String>,
}

impl Names {
    fn fixed() -> Names {
        Names {
            names: NAMES.iter().map(|s| (*s).to_owned()).collect(),
        }
    }

    fn id(&mut self, name: &str) -> u32 {
        let found = self.names.iter().position(|n| n == name);
        let index = found.unwrap_or_else(|| {
            self.names.push(name.to_owned());
            self.names.len() - 1
        });
        u32::try_from(index).expect("few names")
    }

    fn path(&self, lp: &[u32]) -> PathBuf {
        lp.iter()
            .map(|&i| self.names[i as usize].as_str())
            .collect()
    }

    fn lp(&mut self, path: &Path) -> Lp {
        path.components()
            .map(|c| self.id(&c.as_os_str().to_string_lossy()))
            .collect()
    }
}

fn is_wanted(lp: &[u32]) -> bool {
    !lp.is_empty() && !lp.contains(&0)
}

fn show_path(lp: &[u32]) -> String {
    if lp.is_empty() {
        ".".to_owned()
    } else {
        lp.iter().map(u32::to_string).collect::<Vec<_>>().join("/")
    }
}

fn show_kind(kind: Kind) -> &'static str {
    match kind {
        Kind::File => "f",
        Kind::Dir => "d",
        Kind::Symlink => "s",
    }
}

fn show_entry(lp: &[u32], m: &M) -> String {
    format!(
        "{}:{}:{}:{}:{}",
        show_path(lp),
        m.ino,
        show_kind(m.kind),
        m.stamp,
        m.cstamp
    )
}

fn show_list(items: impl IntoIterator<Item = String>) -> String {
    let items: Vec<String> = items.into_iter().collect();
    if items.is_empty() {
        "-".to_owned()
    } else {
        items.join(",")
    }
}

struct ExactFs {
    entries: BTreeMap<PathBuf, Meta>,
    located: Option<BTreeMap<u64, PathBuf>>,
}

impl ExactFs {
    fn new(names: &Names, disk: &Table, locate: &Option<BTreeMap<u64, Lp>>) -> ExactFs {
        ExactFs {
            entries: disk
                .iter()
                .map(|(p, m)| (names.path(p), to_meta(*m)))
                .collect(),
            located: locate
                .as_ref()
                .map(|l| l.iter().map(|(i, p)| (*i, names.path(p))).collect()),
        }
    }
}

impl FsView for ExactFs {
    fn observe(&self, rel: &Path) -> Observed {
        match self.entries.get(rel) {
            Some(meta) => Observed::Present {
                exact: rel.to_path_buf(),
                meta: *meta,
            },
            None => Observed::Absent,
        }
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, io::ErrorKind> {
        Ok(self
            .entries
            .iter()
            .filter(|(p, _)| p.parent() == Some(dir))
            .map(|(p, m)| (p.clone(), *m))
            .collect())
    }

    fn locate(&self, ino: u64) -> Option<PathBuf> {
        self.located.as_ref()?.get(&ino).cloned()
    }
}

struct Case {
    input: String,
    rust: String,
}

fn render(names: &mut Names, event: &WatchEvent) -> String {
    let mut p = |i: &Item| show_path(&names.lp(&i.path));
    match event {
        WatchEvent::Removed { was } => format!("removed {} {}", p(was), show_kind(was.kind)),
        WatchEvent::Renamed {
            from,
            to,
            content_changed,
        } => format!(
            "renamed {} {} {} {}",
            p(from),
            p(to),
            show_kind(to.kind),
            u8::from(*content_changed)
        ),
        WatchEvent::Created { now } => format!("created {} {}", p(now), show_kind(now.kind)),
        WatchEvent::Changed { now } => format!("changed {} {}", p(now), show_kind(now.kind)),
    }
}

fn sorted_fields(s: &str) -> Vec<String> {
    let mut v: Vec<String> = if s == "-" {
        Vec::new()
    } else {
        s.split(',').map(str::to_owned).collect()
    };
    v.sort();
    v
}

fn run_case(
    names: &mut Names,
    shadow: &Table,
    disk: &Table,
    locate: &Option<BTreeMap<u64, Lp>>,
    touched: &[Lp],
    rescan: &[Lp],
) -> (Case, Table) {
    let input = format!(
        "{} | {} | {} | {} | {}",
        show_list(shadow.iter().map(|(p, m)| show_entry(p, m))),
        show_list(disk.iter().map(|(p, m)| show_entry(p, m))),
        match locate {
            None => "off".to_owned(),
            Some(l) => show_list(l.iter().map(|(i, p)| format!("{i}>{}", show_path(p)))),
        },
        show_list(touched.iter().map(|p| show_path(p))),
        show_list(rescan.iter().map(|p| show_path(p))),
    );
    let fs = ExactFs::new(names, disk, locate);
    let mut rust_shadow: Shadow = shadow
        .iter()
        .map(|(p, m)| (names.path(p), to_meta(*m)))
        .collect();
    let batch = normalise(
        &mut rust_shadow,
        &Touched {
            paths: touched.iter().map(|p| names.path(p)).collect(),
            rescan: rescan.iter().map(|p| names.path(p)).collect(),
        },
        &fs,
    );
    let events: Vec<String> = batch.events.iter().map(|e| render(names, e)).collect();
    let after: Table = rust_shadow
        .iter()
        .map(|(p, m)| (names.lp(p), from_meta(m)))
        .collect();
    let rust = format!(
        "{} | {}",
        show_list(events),
        show_list(after.iter().map(|(p, m)| show_entry(p, m)))
    );
    (Case { input, rust }, after)
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

struct World {
    disk: Table,
    next_ino: u64,
    clock: u64,
    touched: Vec<Lp>,
    tags: BTreeSet<&'static str>,
}

impl World {
    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    fn fresh(&mut self, kind: Kind) -> M {
        self.next_ino += 1;
        let t = self.tick();
        M {
            ino: self.next_ino,
            kind,
            stamp: t,
            cstamp: t,
        }
    }

    fn dirs(&self) -> Vec<Lp> {
        std::iter::once(Vec::new())
            .chain(
                self.disk
                    .iter()
                    .filter(|(p, m)| m.kind == Kind::Dir && p.len() < 3)
                    .map(|(p, _)| p.clone()),
            )
            .collect()
    }

    fn pick(&self, rng: &mut Rng) -> Option<Lp> {
        let all: Vec<&Lp> = self.disk.keys().collect();
        if all.is_empty() {
            None
        } else {
            Some(all[rng.below(all.len())].clone())
        }
    }

    fn spot(&self, rng: &mut Rng) -> Lp {
        let dirs = self.dirs();
        let mut p = dirs[rng.below(dirs.len())].clone();
        let name = if rng.chance(8) {
            0
        } else {
            1 + rng.below(NAMES.len() - 1) as u32
        };
        p.push(name);
        p
    }

    fn subtree(&self, p: &[u32]) -> Vec<Lp> {
        self.disk
            .keys()
            .filter(|k| k.starts_with(p))
            .cloned()
            .collect()
    }

    fn set_ino(&mut self, ino: u64, f: impl Fn(&mut M)) {
        for m in self.disk.values_mut().filter(|m| m.ino == ino) {
            f(m);
        }
    }

    fn remove_tree(&mut self, p: &[u32]) {
        for k in self.subtree(p) {
            self.disk.remove(&k);
            self.touched.push(k);
        }
    }

    fn create(&mut self, rng: &mut Rng) {
        let p = self.spot(rng);
        if self.disk.contains_key(&p) {
            return;
        }
        let kind = [Kind::File, Kind::File, Kind::Dir, Kind::Symlink][rng.below(4)];
        let m = self.fresh(kind);
        self.disk.insert(p.clone(), m);
        self.touched.push(p);
        self.tags.insert("create");
    }

    fn write(&mut self, rng: &mut Rng, content: bool) {
        let Some(p) = self.pick(rng) else { return };
        let m = self.disk[&p];
        if m.kind != Kind::File {
            return;
        }
        let t = self.tick();
        self.set_ino(m.ino, |x| {
            if content {
                x.stamp = t;
            }
            x.cstamp = t;
        });
        self.touched.push(p);
        self.tags.insert(if content { "write" } else { "chmod" });
    }

    fn rename(&mut self, rng: &mut Rng) {
        let Some(from) = self.pick(rng) else { return };
        let to = self.spot(rng);
        if to.starts_with(&from) || from == to {
            return;
        }
        let moving = self.disk[&from];
        if let Some(existing) = self.disk.get(&to).copied() {
            if existing.kind == Kind::Dir || moving.kind == Kind::Dir {
                return;
            }
            self.disk.remove(&to);
            self.tags.insert("replace");
        }
        let t = self.tick();
        let moved: Vec<(Lp, M)> = self
            .subtree(&from)
            .into_iter()
            .filter_map(|p| {
                let m = self.disk.remove(&p)?;
                let mut q = to.clone();
                q.extend_from_slice(&p[from.len()..]);
                Some((q, m))
            })
            .collect();
        for (q, m) in moved {
            self.disk.insert(q, m);
        }
        self.set_ino(moving.ino, |x| x.cstamp = t);
        self.touched.push(from);
        self.touched.push(to);
        self.tags.insert(if moving.kind == Kind::Dir {
            "dir move"
        } else {
            "rename"
        });
    }

    fn swap(&mut self, rng: &mut Rng) {
        let (Some(a), Some(b)) = (self.pick(rng), self.pick(rng)) else {
            return;
        };
        if a == b || a.starts_with(&b) || b.starts_with(&a) {
            return;
        }
        let (ma, mb) = (self.disk[&a], self.disk[&b]);
        if ma.kind == Kind::Dir || mb.kind == Kind::Dir {
            return;
        }
        self.disk.insert(a.clone(), mb);
        self.disk.insert(b.clone(), ma);
        self.touched.push(a);
        self.touched.push(b);
        self.tags.insert("swap");
    }

    fn replace_in_place(&mut self, rng: &mut Rng) {
        let Some(p) = self.pick(rng) else { return };
        let old = self.disk[&p];
        let kind = if rng.chance(70) {
            old.kind
        } else {
            [Kind::File, Kind::Dir, Kind::Symlink][rng.below(3)]
        };
        if old.kind == Kind::Dir {
            self.remove_tree(&p);
        }
        let m = self.fresh(kind);
        self.disk.insert(p.clone(), m);
        self.touched.push(p);
        self.tags.insert(if kind == old.kind {
            "same-path replace"
        } else {
            "kind change"
        });
    }

    fn reuse_inode(&mut self, rng: &mut Rng) {
        let Some(p) = self.pick(rng) else { return };
        let old = self.disk[&p];
        if self.disk.values().filter(|m| m.ino == old.ino).count() > 1 {
            return;
        }
        let kind = [Kind::File, Kind::Dir, Kind::Symlink][rng.below(3)];
        self.remove_tree(&p);
        let t = self.tick();
        let q = self.spot(rng);
        if self.disk.contains_key(&q) {
            return;
        }
        self.disk.insert(
            q.clone(),
            M {
                ino: old.ino,
                kind,
                stamp: t,
                cstamp: t,
            },
        );
        self.touched.push(q);
        self.tags.insert("inode reuse");
    }

    fn hard_link(&mut self, rng: &mut Rng) {
        let Some(p) = self.pick(rng) else { return };
        let m = self.disk[&p];
        let q = self.spot(rng);
        if m.kind != Kind::File || self.disk.contains_key(&q) {
            return;
        }
        let t = self.tick();
        self.set_ino(m.ino, |x| x.cstamp = t);
        let linked = M { cstamp: t, ..m };
        self.disk.insert(q.clone(), linked);
        self.touched.push(q.clone());
        self.tags.insert(if q.contains(&0) {
            "hard link into .git"
        } else {
            "hard link"
        });
    }

    fn remove(&mut self, rng: &mut Rng) {
        if let Some(p) = self.pick(rng) {
            self.remove_tree(&p);
            self.tags.insert("remove");
        }
    }

    fn step(&mut self, rng: &mut Rng) {
        match rng.below(20) {
            0..=3 => self.create(rng),
            4..=5 => self.write(rng, true),
            6 => self.write(rng, false),
            7..=8 => self.remove(rng),
            9..=12 => self.rename(rng),
            13..=14 => self.swap(rng),
            15..=16 => self.replace_in_place(rng),
            17 => self.reuse_inode(rng),
            _ => self.hard_link(rng),
        }
    }
}

fn view(t: &Table) -> Table {
    t.iter()
        .filter(|(p, _)| is_wanted(p))
        .map(|(p, m)| (p.clone(), *m))
        .collect()
}

fn random_case(rng: &mut Rng, names: &mut Names, tags: &mut BTreeSet<&'static str>) -> Case {
    let mut world = World {
        disk: Table::new(),
        next_ino: 10,
        clock: 1,
        touched: Vec::new(),
        tags: BTreeSet::new(),
    };
    for _ in 0..rng.below(14) {
        world.create(rng);
        if rng.chance(20) {
            world.hard_link(rng);
        }
    }
    let mut shadow = view(&world.disk);
    if rng.chance(15) {
        world.step(rng);
        world.touched.clear();
    }
    let stale = rng.chance(10);
    if stale {
        shadow = view(&world.disk);
        for _ in 0..1 + rng.below(3) {
            world.step(rng);
        }
        world.touched.clear();
    }
    world.tags.clear();
    if stale {
        world.tags.insert("stale shadow");
    }
    for _ in 0..1 + rng.below(5) {
        world.step(rng);
    }
    let mut touched: Vec<Lp> = world.touched.clone();
    if rng.chance(25) && !touched.is_empty() {
        touched.retain(|_| rng.chance(60));
        world.tags.insert("partial touched");
    }
    for _ in 0..rng.below(3) {
        let extra = match rng.below(4) {
            0 => Vec::new(),
            1 => vec![0, 1 + rng.below(3) as u32],
            _ => world.spot(rng),
        };
        touched.push(extra);
    }
    touched.sort();
    touched.dedup();
    let mut rescan = Vec::new();
    if rng.chance(10) {
        let dirs = world.dirs();
        rescan.push(dirs[rng.below(dirs.len())].clone());
        world.tags.insert("rescan");
    }
    let locate = if rng.chance(50) {
        None
    } else {
        world.tags.insert("locate");
        let mut l = BTreeMap::new();
        for (p, m) in &world.disk {
            if rng.chance(85) {
                l.entry(m.ino).or_insert_with(|| p.clone());
            }
        }
        Some(l)
    };
    tags.extend(world.tags.iter().copied());
    run_case(names, &shadow, &world.disk, &locate, &touched, &rescan).0
}

fn fixture_cases(names: &mut Names) -> Vec<Case> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/watcher");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("fixture dir")
        .map(|e| e.expect("fixture entry").path())
        .collect();
    files.sort();
    assert_eq!(files.len(), 26);
    let mut cases = Vec::new();
    for file in files {
        let v: Value = serde_json::from_str(&fs::read_to_string(&file).expect("fixture"))
            .expect("fixture json");
        let mut stamps: BTreeMap<(u64, i64), u64> = BTreeMap::new();
        let mut cstamps: BTreeMap<i64, u64> = BTreeMap::new();
        let mut table = |key: &str, names: &mut Names| -> Table {
            let mut t = Table::new();
            for e in v[key].as_array().into_iter().flatten() {
                let kind = match e["kind"].as_str().expect("kind") {
                    "file" => Kind::File,
                    "dir" => Kind::Dir,
                    _ => Kind::Symlink,
                };
                let size = e["size"].as_u64().expect("size");
                let mtime = e["mtime_ns"].as_i64().expect("mtime");
                let ctime = e["ctime_ns"].as_i64().expect("ctime");
                let n = stamps.len() as u64;
                let stamp = *stamps.entry((size, mtime)).or_insert(n + 1);
                let n = cstamps.len() as u64;
                let cstamp = *cstamps.entry(ctime).or_insert(n + 1);
                t.insert(
                    names.lp(Path::new(e["path"].as_str().expect("path"))),
                    M {
                        ino: e["ino"].as_u64().expect("ino"),
                        kind,
                        stamp,
                        cstamp,
                    },
                );
            }
            t
        };
        let before = view(&table("before", names));
        let after = table("after", names);
        let batches: Vec<Vec<Lp>> = v["batches"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|b| {
                b.as_array()
                    .into_iter()
                    .flatten()
                    .map(|e| names.lp(Path::new(e["path"].as_str().expect("path"))))
                    .collect()
            })
            .collect();
        let located: BTreeMap<u64, Lp> = after
            .iter()
            .rev()
            .map(|(p, m)| (m.ino, p.clone()))
            .collect();
        for locate in [None, Some(located)] {
            let mut shadow = before.clone();
            for batch in &batches {
                let (case, next) = run_case(names, &shadow, &after, &locate, batch, &[]);
                cases.push(case);
                shadow = next;
            }
            let merged: Vec<Lp> = batches.iter().flatten().cloned().collect();
            cases.push(run_case(names, &before, &after, &locate, &merged, &[]).0);
            cases.push(run_case(names, &before, &after, &locate, &[], &[Vec::new()]).0);
        }
    }
    cases
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_watch_model_matches_rust() {
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let lake = std::env::var("LAKE").unwrap_or_else(|_| "lake".to_owned());
    let status = Command::new(&lake)
        .args(["build", "strata-watch-model"])
        .current_dir(&lean_dir)
        .status()
        .expect("lake runs");
    assert!(status.success(), "lake build failed");

    let mut names = Names::fixed();
    let mut cases = fixture_cases(&mut names);
    let fixtures = cases.len();
    let mut rng = Rng(0x5eed_0f0a_7c4e_5001);
    let mut tags = BTreeSet::new();
    let random: usize = std::env::var("STRATA_WATCH_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20_000);
    let mut names = Names::fixed();
    for _ in 0..random {
        cases.push(random_case(&mut rng, &mut names, &mut tags));
    }

    let mut child = Command::new(lean_dir.join(".lake/build/bin/strata-watch-model"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("model binary starts");
    let mut stdin = child.stdin.take().expect("piped stdin");
    let inputs: String = cases.iter().map(|c| format!("{}\n", c.input)).collect();
    let writer =
        std::thread::spawn(move || stdin.write_all(inputs.as_bytes()).expect("write cases"));
    let outputs: Vec<String> = BufReader::new(child.stdout.take().expect("piped stdout"))
        .lines()
        .map(|l| l.expect("utf-8 output"))
        .collect();
    writer.join().expect("writer thread");
    assert!(child.wait().expect("model exits").success());
    assert_eq!(outputs.len(), cases.len());

    let mut mismatches = Vec::new();
    let mut variants: BTreeMap<String, usize> = BTreeMap::new();
    let mut events = 0;
    for (case, out) in cases.iter().zip(&outputs) {
        let parts: Vec<&str> = out.split(" | ").collect();
        assert_eq!(parts.len(), 3, "bad model output {out} for {}", case.input);
        let rust: Vec<&str> = case.rust.split(" | ").collect();
        let lean_side = (sorted_fields(parts[0]), sorted_fields(parts[1]));
        let rust_side = (sorted_fields(rust[0]), sorted_fields(rust[1]));
        events += rust_side.0.len();
        if lean_side != rust_side {
            mismatches.push(format!(
                "{}\n  rust: {}\n  lean: {} | {}",
                case.input, case.rust, parts[0], parts[1]
            ));
        }
        for v in sorted_fields(parts[2]) {
            *variants.entry(v).or_default() += 1;
        }
    }
    println!(
        "watch differential: {} cases ({} fixture, {} random), {} events, {} mismatches",
        cases.len(),
        fixtures,
        cases.len() - fixtures,
        events,
        mismatches.len()
    );
    println!("operations covered: {tags:?}");
    println!("cases where each wrong variant differs: {variants:?}");
    assert!(
        mismatches.is_empty(),
        "{}",
        mismatches
            .iter()
            .take(10)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    for variant in [
        "dirRule",
        "siblings",
        "ancestors",
        "rescanSeeds",
        "useLocate",
        "detectRenames",
        "goneNeedsVacate",
        "acceptAll",
        "acceptVacantOnly",
        "foldReplace",
        "ctimeCounts",
        "keepUnchangedQuiet",
        "dropVanished",
        "kindIdentity",
        "walkTouched",
    ] {
        assert!(
            variants.get(variant).copied().unwrap_or(0) > 0,
            "no case exercises {variant}"
        );
    }
    for tag in [
        "create",
        "write",
        "chmod",
        "remove",
        "rename",
        "dir move",
        "swap",
        "replace",
        "same-path replace",
        "kind change",
        "inode reuse",
        "hard link",
        "hard link into .git",
        "stale shadow",
        "partial touched",
        "rescan",
        "locate",
    ] {
        assert!(tags.contains(tag), "generator never produced {tag}");
    }
}
