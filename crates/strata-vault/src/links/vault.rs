use std::collections::HashMap;

use super::change::{Change, Move};
use super::files::FileSet;
use super::note::{IndexState, Links, Note, Outcome, Scan, Skip, is_recorded, plan_links};
use super::path::FilePath;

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

struct Returning<'a> {
    file: &'a FilePath,
    undone: FilePath,
    key: String,
    was_there: bool,
}

impl Returning<'_> {
    fn moves(&self) -> bool {
        self.undone != *self.file
    }

    fn blocks(&self, other: &Returning) -> bool {
        self.file != other.file
            && (self.moves() || other.moves())
            && !(self.was_there && other.was_there)
    }
}

pub fn undo_moves(change: &Change, files: &[FilePath]) -> Option<Vec<Move>> {
    let returning: Vec<Returning> = files
        .iter()
        .map(|file| {
            let undone = change.undo_path(file);
            Returning {
                key: change.volume().key(undone.as_str()),
                was_there: change.was_at(file, &undone),
                file,
                undone,
            }
        })
        .collect();
    let mut at_key: HashMap<&str, Vec<&Returning>> = HashMap::new();
    for file in &returning {
        at_key.entry(&file.key).or_default().push(file);
    }
    let blocked = returning.iter().any(|file| {
        let folders = file.key.match_indices('/').map(|(end, _)| &file.key[..end]);
        folders
            .chain([&file.key[..]])
            .filter_map(|key| at_key.get(key))
            .flatten()
            .any(|other| other.blocks(file))
    });
    if blocked {
        return None;
    }
    let moves = returning.into_iter().filter(Returning::moves);
    Some(
        moves
            .map(|moving| Move {
                old: moving.file.clone(),
                new: moving.undone,
            })
            .collect(),
    )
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
    change: &Change,
    renamed: &Renamed,
    visible: &FileSet,
    visible_next: &FileSet,
    notes: &[Note],
) -> Undone {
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
