use std::collections::{HashMap, HashSet};

use super::change::{Change, Move};
use super::files::FileSet;
use super::note::{IndexState, Links, Note, Outcome, Scan, Skip, is_recorded, plan_links};
use super::path::FilePath;
use crate::watcher::Kind;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edit {
    pub old: FilePath,
    pub new: FilePath,
    pub was: String,
    pub wrote: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Stray {
    pub note: FilePath,
    pub target: Vec<u8>,
    pub without_rename: Option<FilePath>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Renamed {
    pub edits: Vec<Edit>,
    pub skipped: Vec<(FilePath, Skip)>,
    pub strays: Vec<Stray>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Restored {
    pub note: FilePath,
    pub text: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Undone {
    pub restored: Vec<Restored>,
    pub skipped: Vec<(FilePath, Skip)>,
    pub broken: Vec<FilePath>,
}

pub fn rewrite_vault(scan: Scan, change: &Change, notes: &[Note]) -> Renamed {
    let mut renamed = Renamed::default();
    for note in notes.iter().filter(|note| is_recorded(change, note)) {
        let moved = change.new_path(&note.path);
        let was = Links::scan(scan, &note.path, &note.text);
        let (outcome, spans) = plan_links(scan, change, note, &was);
        let wrote = match outcome {
            Outcome::Unchanged => None,
            Outcome::Rewritten(text) => Some(text),
            Outcome::Skipped(why) => {
                renamed.skipped.push((moved.clone(), why));
                None
            }
        };
        let now = Links::at(&moved, wrote.as_ref().unwrap_or(&note.text), spans);
        let found = strays(change, change.after(), &now, change.before(), &was);
        renamed.strays.extend(found);
        renamed.edits.extend(wrote.map(|wrote| Edit {
            old: note.path.clone(),
            new: moved,
            was: note.text.clone(),
            wrote,
        }));
    }
    renamed
}

fn strays(
    change: &Change,
    files: &FileSet,
    links: &Links,
    files_then: &FileSet,
    links_then: &Links,
) -> Vec<Stray> {
    (0..links.len())
        .filter_map(|index| {
            let aims_at = links.target(files, index)?;
            let without_rename = links_then.target(files_then, index);
            if without_rename.as_ref() == Some(&change.undo_path(&aims_at)) {
                return None;
            }
            Some(Stray {
                note: links.note.clone(),
                target: links.raw(index)?.to_vec(),
                without_rename,
            })
        })
        .collect()
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FilesOnDisk(Vec<FilePath>);

impl FilesOnDisk {
    pub fn from_all_entries(entries: impl IntoIterator<Item = (FilePath, Kind)>) -> FilesOnDisk {
        let mut seen = HashSet::new();
        let files = entries
            .into_iter()
            .filter(|(path, kind)| *kind != Kind::Dir && seen.insert(path.clone()))
            .map(|(path, _)| path);
        FilesOnDisk(files.collect())
    }
}

#[derive(Debug)]
pub struct MovesBack<'a> {
    change: &'a Change,
    moves: Vec<Move>,
}

impl MovesBack<'_> {
    pub fn moves(&self) -> &[Move] {
        &self.moves
    }
}

#[derive(Clone, Copy)]
struct Returning {
    moves: bool,
    was_there: bool,
}

impl Returning {
    const ALL: [Returning; 4] = [
        Returning::new(false, false),
        Returning::new(false, true),
        Returning::new(true, false),
        Returning::new(true, true),
    ];

    const fn new(moves: bool, was_there: bool) -> Returning {
        Returning { moves, was_there }
    }

    fn slot(self) -> usize {
        usize::from(self.moves) * 2 + usize::from(self.was_there)
    }

    fn collides_with(self, other: Returning) -> bool {
        (self.moves || other.moves) && !(self.was_there && other.was_there)
    }

    fn collisions(self, there: &[usize; 4]) -> usize {
        Returning::ALL
            .iter()
            .filter(|other| self.collides_with(**other))
            .map(|other| there[other.slot()])
            .sum()
    }
}

pub fn undo_moves<'a>(change: &'a Change, files: &FilesOnDisk) -> Option<MovesBack<'a>> {
    let mut moves = Vec::new();
    let mut returning = Vec::with_capacity(files.0.len());
    let mut at_key: HashMap<String, [usize; 4]> = HashMap::new();
    for file in &files.0 {
        let undone = change.undo_path(file);
        let how = Returning::new(undone != *file, change.was_at(file, &undone));
        let key = change.volume().key(undone.as_str());
        at_key.entry(key.clone()).or_default()[how.slot()] += 1;
        returning.push((key, how));
        if how.moves {
            moves.push(Move {
                old: file.clone(),
                new: undone,
            });
        }
    }
    let blocked = returning.iter().any(|(key, how)| {
        let itself = usize::from(how.collides_with(*how));
        how.collisions(&at_key[key]) > itself
            || key
                .match_indices('/')
                .filter_map(|(end, _)| at_key.get(&key[..end]))
                .any(|there| how.collisions(there) > 0)
    });
    (!blocked).then_some(MovesBack { change, moves })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AffectedNotes {
    moved_or_edited: HashSet<FilePath>,
    link_keys: HashSet<String>,
}

impl AffectedNotes {
    pub fn moved_or_edited(&self) -> &HashSet<FilePath> {
        &self.moved_or_edited
    }

    pub fn link_keys(&self) -> &HashSet<String> {
        &self.link_keys
    }

    pub fn include<K: AsRef<str>>(
        &self,
        note: &FilePath,
        index: IndexState,
        link_keys: impl IntoIterator<Item = K>,
    ) -> bool {
        index == IndexState::Outdated
            || self.moved_or_edited.contains(note)
            || link_keys
                .into_iter()
                .any(|key| self.link_keys.contains(key.as_ref()))
    }
}

pub fn notes_affected_by_rename(change: &Change) -> AffectedNotes {
    AffectedNotes {
        moved_or_edited: change.moved_files().cloned().collect(),
        link_keys: change.disturbed_keys(change.before(), change.after()),
    }
}

pub fn notes_affected_by_undo(
    back: &MovesBack,
    renamed: &Renamed,
    visible: &FileSet,
    visible_next: &FileSet,
) -> AffectedNotes {
    let moved = back.moves.iter().map(|m| &m.old);
    let edited = renamed.edits.iter().map(|edit| &edit.new);
    AffectedNotes {
        moved_or_edited: moved.chain(edited).cloned().collect(),
        link_keys: back.change.disturbed_keys(visible, visible_next),
    }
}

fn counts(strays: &[Stray]) -> HashMap<&Stray, usize> {
    let mut counts = HashMap::new();
    for stray in strays {
        *counts.entry(stray).or_default() += 1;
    }
    counts
}

fn is_intact(edit: &Edit, note: &Note) -> bool {
    edit.new == note.path && edit.wrote == note.text && !note.online_only
}

pub fn undo_texts(
    scan: Scan,
    back: &MovesBack,
    renamed: &Renamed,
    visible: &FileSet,
    visible_next: &FileSet,
    notes: &[Note],
) -> Undone {
    let change = back.change;
    change.check_volume(visible);
    change.check_volume(visible_next);
    let recorded = counts(&renamed.strays);
    let mut edits: HashMap<&FilePath, Vec<&Edit>> = HashMap::new();
    for edit in &renamed.edits {
        edits.entry(&edit.new).or_default().push(edit);
    }
    let mut at_path: HashMap<&FilePath, Vec<&Note>> = HashMap::new();
    let mut undone = Undone::default();
    for note in notes {
        at_path.entry(&note.path).or_default().push(note);
        let path = change.undo_path(&note.path);
        let edit = edits
            .get(&note.path)
            .and_then(|edits| edits.iter().find(|edit| is_intact(edit, note)));
        if note.index != IndexState::NotIndexed && visible.contains(&note.path) {
            let now = Links::scan(scan, &note.path, &note.text);
            let next = match edit {
                Some(edit) => Links::scan(scan, &path, &edit.was),
                None => Links::at(&path, &note.text, now.spans().to_vec()),
            };
            let lost = strays(change, visible, &now, visible_next, &next);
            let is_new = |(stray, count): (&Stray, usize)| {
                recorded.get(stray).copied().unwrap_or_default() < count
            };
            if counts(&lost).into_iter().any(is_new) {
                undone.broken.push(path.clone());
            }
        }
        undone.restored.extend(edit.map(|edit| Restored {
            note: path,
            text: edit.was.clone(),
        }));
    }
    for edit in &renamed.edits {
        let found = at_path.get(&edit.new).map_or(&[][..], Vec::as_slice);
        if found.iter().any(|note| is_intact(edit, note)) {
            continue;
        }
        let why = if found.is_empty() {
            Skip::NoteMissing
        } else if found.iter().any(|note| note.online_only) {
            Skip::OnlineOnly
        } else {
            Skip::ContentChanged
        };
        undone.skipped.push((edit.old.clone(), why));
    }
    undone
}

pub fn backlinks(
    scan: Scan,
    files: &FileSet,
    notes: &[Note],
    target: &FilePath,
) -> Vec<(FilePath, usize)> {
    if !notes.iter().any(|note| note.path == *target) {
        return Vec::new();
    }
    let mut found = Vec::new();
    for note in notes {
        let links = Links::scan(scan, &note.path, &note.text);
        for index in 0..links.len() {
            if links.target(files, index).as_ref() == Some(target) {
                found.push((note.path.clone(), index));
            }
        }
    }
    found
}
