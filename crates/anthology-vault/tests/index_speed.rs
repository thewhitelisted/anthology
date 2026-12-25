use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use anthology_vault::db::VaultDb;
use anthology_vault::index::{
    Content, Env, Event, Index, Kind, Meta, Msg, Name, Parsed, Path, Report, View, store,
};
use anthology_vault::links::{FilePath, Volume, link_key, link_spans, locate};

const NOTES: usize = 10_000;
const VOLUME: Volume = Volume {
    case_sensitive: false,
};

struct Bench;

fn joined(p: &[Name]) -> Option<FilePath> {
    let names: Option<Vec<&str>> = p.iter().map(|n| std::str::from_utf8(n).ok()).collect();
    FilePath::new(&names?.join("/")).ok()
}

fn split(s: &str) -> Path {
    s.split('/').map(|n| Name::from(n.as_bytes())).collect()
}

impl Env for Bench {
    type Task = usize;

    fn fold(&self, name: &[u8]) -> Name {
        Name::from(name.to_ascii_lowercase())
    }

    fn hidden(&self, name: &[u8]) -> bool {
        name.first() == Some(&b'.')
    }

    fn note(&self, name: &[u8]) -> bool {
        name.len() >= 3 && name[name.len() - 3..].eq_ignore_ascii_case(b".md")
    }

    fn parse(&self, content: &[u8]) -> Parsed<usize> {
        let Ok(text) = std::str::from_utf8(content) else {
            return Parsed {
                links: Vec::new(),
                tasks: Vec::new(),
            };
        };
        Parsed {
            links: link_spans(text)
                .iter()
                .map(|s| Arc::from(&content[s.start..s.end]))
                .collect(),
            tasks: text
                .match_indices("- [ ] ")
                .map(|(offset, _)| offset)
                .collect(),
        }
    }

    fn link_key(&self, src: &Path, link: &[u8]) -> Path {
        joined(src)
            .and_then(|note| link_key(VOLUME, &note, link))
            .map(|key| split(&key))
            .unwrap_or_else(|| Path::from(Vec::new()))
    }

    fn resolve(&self, src: &Path, link: &[u8], candidates: &[Path]) -> Option<Path> {
        let exact = joined(src)
            .and_then(|note| locate(&note, link))
            .filter(|place| place.levels_above_vault() == 0)
            .and_then(|place| String::from_utf8(place.path().to_vec()).ok())
            .map(|p| split(&p));
        match exact {
            Some(p) if candidates.contains(&p) => Some(p),
            _ => candidates.iter().min().cloned(),
        }
    }
}

#[derive(Default)]
struct Memory(HashMap<Path, (Meta, Content)>);

impl View for Memory {
    fn read(&self, p: &Path, expected: &Meta) -> Option<Content> {
        self.0
            .get(p)
            .filter(|(m, _)| m == expected)
            .map(|(_, c)| c.clone())
    }
}

fn note_path(at: usize) -> String {
    format!("Area {}/Project {}/Note {at}.md", at % 10, at % 100)
}

fn note_text(at: usize, version: usize) -> Content {
    let paragraph = "Some **text** with $x^2$, `code` and a #tag in it.\n".repeat(12);
    let mut text = format!("# Note {at} v{version}\n\n{paragraph}\n");
    for k in 0..5 {
        text.push_str(&format!("- [ ] task {k} @due(2026-12-08)\n"));
    }
    for k in 1..=5 {
        let to = (at * 31 + k * 977) % NOTES;
        text.push_str(&format!(
            "\nSee [other {k}](<../../Area {}/Project {}/Note {to}.md>).\n",
            to % 10,
            to % 100
        ));
    }
    Content::from(text.into_bytes())
}

fn file(ino: u64, time: i128, size: usize) -> Meta {
    Meta {
        ino,
        kind: Kind::File,
        size: size as u64,
        mtime_ns: time,
        ctime_ns: time,
        online_only: false,
    }
}

fn vault() -> (Vec<(Path, Meta)>, Memory) {
    let mut table = Vec::new();
    let mut view = Memory::default();
    for area in 0..10 {
        table.push((
            split(&format!("Area {area}")),
            Meta {
                kind: Kind::Dir,
                ..file(1_000_000 + area, 1, 0)
            },
        ));
    }
    for project in 0..100 {
        table.push((
            split(&format!("Area {}/Project {project}", project % 10)),
            Meta {
                kind: Kind::Dir,
                ..file(2_000_000 + project, 1, 0)
            },
        ));
    }
    for at in 0..NOTES {
        let p = split(&note_path(at));
        let text = note_text(at, 0);
        let m = file(at as u64 + 1, 1, text.len());
        table.push((p.clone(), m));
        view.0.insert(p, (m, text));
    }
    (table, view)
}

fn cold() -> (
    Index,
    Memory,
    VaultDb,
    tempfile::TempDir,
    Duration,
    Duration,
) {
    let (table, view) = vault();
    let dir = tempfile::tempdir().expect("temp dir");
    let (mut db, _) = VaultDb::open(dir.path().join("index.sqlite")).expect("open");
    let mut index = Index::new();
    let started = Instant::now();
    let out = index.step(
        &Bench,
        &view,
        &Msg::Startup {
            table,
            unreadable: Vec::new(),
        },
        10,
    );
    let stepped = started.elapsed();
    assert_eq!(out.reads.len(), NOTES);
    assert_eq!(out.writes.len(), NOTES);
    let resolved = index
        .rows()
        .flat_map(|(_, r)| &r.links)
        .filter(|l| l.1.is_some())
        .count();
    assert_eq!(resolved, 5 * NOTES);
    let saving = Instant::now();
    store::save(&mut db, &mut index, &out.writes).expect("save");
    (index, view, db, dir, stepped, saving.elapsed())
}

#[test]
#[ignore = "timing; run with --release --ignored"]
fn a_cold_index_of_10k_notes_takes_under_10_s() {
    let (_, _, _, _, stepped, saved) = cold();
    println!("cold index of {NOTES} notes: step {stepped:?}, sqlite {saved:?}");
    assert!(
        stepped + saved < Duration::from_secs(10),
        "{stepped:?} + {saved:?}"
    );
}

#[test]
#[ignore = "timing; run with --release --ignored"]
fn one_changed_note_updates_the_index_and_its_tables_in_under_5_ms_at_p95_and_16_ms_at_worst() {
    let (mut index, mut view, mut db, _dir, _, _) = cold();
    let mut took = Vec::new();
    for round in 1..=300 {
        let at = (round * 7919) % NOTES;
        let p = split(&note_path(at));
        let text = note_text(at, round);
        let m = file(at as u64 + 1, 100 + round as i128, text.len());
        view.0.insert(p.clone(), (m, text));
        let msg = Msg::Batch {
            reports: vec![Report {
                event: Event::Changed(p.clone(), Kind::File),
                stat: Some(m),
            }],
            rescanned: Vec::new(),
            unreadable: Vec::new(),
            listed: Vec::new(),
        };
        let started = Instant::now();
        let out = index.step(&Bench, &view, &msg, 1_000 + round as i128);
        store::save(&mut db, &mut index, &out.writes).expect("save");
        took.push(started.elapsed());
        assert_eq!(out.reads, vec![p.clone()]);
        assert_eq!(out.writes.len(), 1);
        assert_eq!(out.agenda.len(), 1);
    }
    took.sort();
    let median = took[took.len() / 2];
    let p95 = took[took.len() * 95 / 100];
    let max = took[took.len() - 1];
    println!("one-note update on {NOTES} notes: median {median:?}, p95 {p95:?}, max {max:?}");
    assert!(p95 < Duration::from_millis(5), "{median:?} {p95:?} {max:?}");
    assert!(
        max < Duration::from_millis(16),
        "{median:?} {p95:?} {max:?}"
    );
}
