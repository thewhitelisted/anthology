use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use strata_vault::links::{
    Change, FilePath, FileSet, Move, Note, Renamed, backlinks, folder_moves, link_key, link_spans,
    rewrite_vault, undo_moves, undo_texts,
};

use super::session::{INSENSITIVE, file, mv, note, renamed_notes};

const NOTES: usize = 10_000;
const INBOUND: usize = 200;

struct Vault {
    paths: Vec<FilePath>,
    notes: Vec<Note>,
    by_key: HashMap<String, Vec<usize>>,
}

fn path_of(at: usize, accented: bool) -> String {
    let name = if accented {
        "Caf\u{e9} \u{dc}bung"
    } else {
        "Meeting notes"
    };
    format!("Area {}/Project {}/{name} {at}.md", at % 10, at % 100)
}

fn vault(accented: bool) -> Vault {
    let paths: Vec<FilePath> = (0..NOTES).map(|at| file(&path_of(at, accented))).collect();
    let paragraph = "Some **text** with $x^2$, `code` and a #tag in it.\n".repeat(12);
    let notes: Vec<Note> = paths
        .iter()
        .enumerate()
        .map(|(at, path)| {
            let mut text = format!("# Note {at}\n\n{paragraph}\n- [ ] do it @due(2026-12-08)\n");
            for k in 1..=5 {
                let to = &paths[(at * 31 + k * 977) % NOTES];
                let to = strata_vault::links::target_for(path, to);
                text.push_str(&format!("\nSee [other {k}](<{to}>) for more.\n"));
            }
            if (1..=INBOUND).contains(&at) {
                let hub = strata_vault::links::target_for(path, &paths[0]);
                text.push_str(&format!("\nThe [hub](<{hub}>).\n"));
            }
            note(path.as_str(), &text)
        })
        .collect();
    let mut by_key: HashMap<String, Vec<usize>> = HashMap::new();
    for (at, note) in notes.iter().enumerate() {
        for span in link_spans(&note.text) {
            let raw = &note.text.as_bytes()[span.start..span.end];
            if let Some(key) = link_key(INSENSITIVE, &note.path, raw) {
                by_key.entry(key).or_default().push(at);
            }
        }
    }
    Vault {
        paths,
        notes,
        by_key,
    }
}

impl Vault {
    fn concerned(
        &self,
        change: &Change,
        seen: &FileSet,
        next: &FileSet,
        moved: &[usize],
    ) -> Vec<Note> {
        let mut at: Vec<usize> = change
            .disturbed_keys(seen, next)
            .iter()
            .filter_map(|key| self.by_key.get(key))
            .flatten()
            .chain(moved)
            .copied()
            .collect();
        at.sort_unstable();
        at.dedup();
        at.into_iter().map(|at| self.notes[at].clone()).collect()
    }
}

struct Timed {
    steps: Vec<(&'static str, Duration)>,
    last: Instant,
}

impl Timed {
    fn new() -> Timed {
        Timed {
            steps: Vec::new(),
            last: Instant::now(),
        }
    }

    fn step(&mut self, name: &'static str) {
        self.steps.push((name, self.last.elapsed()));
        self.last = Instant::now();
    }

    fn total(&self) -> Duration {
        self.steps.iter().map(|(_, took)| took).sum()
    }
}

fn rename(vault: &Vault, moves: &[Move], folders: &[Move]) -> (Timed, Timed, Renamed, usize) {
    let moved: Vec<usize> = (0..NOTES)
        .filter(|&at| moves.iter().any(|m| m.old == vault.paths[at]))
        .collect();
    let mut go = Timed::new();
    let before = Arc::new(FileSet::new(INSENSITIVE, vault.paths.iter().cloned()));
    go.step("files before");
    let news: HashMap<&FilePath, &FilePath> = moves.iter().map(|m| (&m.old, &m.new)).collect();
    let files_after: Vec<FilePath> = vault
        .paths
        .iter()
        .map(|path| (*news.get(path).unwrap_or(&path)).clone())
        .collect();
    let after = Arc::new(FileSet::new(INSENSITIVE, files_after.iter().cloned()));
    go.step("files after");
    let change = Change::new(before, after, moves, folders);
    go.step("change");
    let notes = vault.concerned(&change, change.before(), change.after(), &moved);
    go.step("concerned notes");
    let renamed = rewrite_vault(&link_spans, &change, &notes);
    go.step("rewrite");

    let later = renamed_notes(&change, &renamed, &notes);
    let mut back = Timed::new();
    let undone = undo_moves(&change, &files_after).expect("nothing is in the way");
    back.step("moves back");
    change.disturbed_keys(change.after(), change.before());
    back.step("disturbed keys");
    let texts = undo_texts(
        &link_spans,
        &change,
        &renamed,
        change.after(),
        change.before(),
        &later,
    );
    back.step("texts back");
    assert_eq!(undone.len(), moves.len());
    assert_eq!(texts.restored.len(), renamed.edits.len());
    assert!(texts.broken.is_empty() && texts.skipped.is_empty());
    (go, back, renamed, notes.len())
}

fn report(name: &str, vault: &Vault, moves: &[Move], folders: &[Move]) -> (Duration, Renamed) {
    let mut runs: Vec<_> = (0..5).map(|_| rename(vault, moves, folders)).collect();
    runs.sort_by_key(|(go, ..)| go.total());
    let (go, back, renamed, looked_at) = runs.swap_remove(2);
    println!(
        "{name}: {looked_at} notes looked at, {} edited\n  rename {:?} {:?}\n  undo {:?} {:?}",
        renamed.edits.len(),
        go.total(),
        go.steps,
        back.total(),
        back.steps
    );
    (go.total().max(back.total()), renamed)
}

#[test]
fn a_rename_in_a_large_vault_looks_only_at_the_notes_it_concerns() {
    let vault = vault(false);
    let hub = [mv(vault.paths[0].as_str(), "Area 0/Hub.md")];
    let (_, _, renamed, looked_at) = rename(&vault, &hub, &[]);
    let inbound = vault.by_key[&INSENSITIVE.key(vault.paths[0].as_str())].len();
    assert!((INBOUND..INBOUND + 20).contains(&renamed.edits.len()));
    assert!(looked_at <= inbound + 1, "{looked_at} for {inbound}");
}

#[test]
#[ignore = "timing; run with --release --ignored"]
fn links_in_a_ten_thousand_note_vault_are_fast() {
    for accented in [false, true] {
        let vault = vault(accented);
        let bytes: usize = vault.notes.iter().map(|note| note.text.len()).sum();
        println!("accented names: {accented}, {} bytes a note", bytes / NOTES);
        let hub = [mv(vault.paths[0].as_str(), "Area 0/Hub.md")];
        let (took, renamed) = report("one file, 200 links in", &vault, &hub, &[]);
        assert!(renamed.edits.len() >= INBOUND);
        assert!(took < Duration::from_millis(100), "{took:?}");
        let (files, folders) = folder_moves(
            &vault.paths,
            &file("Area 1/Project 1"),
            &file("Area 1/Renamed"),
        );
        report("a folder of 100 notes", &vault, &files, &folders);
        let (files, folders) = folder_moves(&vault.paths, &file("Area 1"), &file("Renamed"));
        report("a folder of 1,000 notes", &vault, &files, &folders);
        let set = FileSet::new(INSENSITIVE, vault.paths.iter().cloned());
        let from = &vault.by_key[&INSENSITIVE.key(vault.paths[0].as_str())];
        let notes: Vec<Note> = [&0]
            .into_iter()
            .chain(from)
            .map(|&at| vault.notes[at].clone())
            .collect();
        let start = Instant::now();
        let found = backlinks(&link_spans, &set, &notes, &vault.paths[0]);
        println!("{} backlinks in {:?}", found.len(), start.elapsed());
    }
}
