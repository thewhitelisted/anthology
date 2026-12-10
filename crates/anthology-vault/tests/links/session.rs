use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::sync::Arc;

use anthology_vault::links::{
    Change, Dest, Edit, FilePath, FileSet, FilesOnDisk, IndexState, LinkSpan, Location, Move, Note,
    Outcome, Renamed, Scan, Skip, Stray, Volume, backlinks, folder_moves, locate, plan,
    rewrite_dest, rewrite_vault, target_naming, undo_moves, undo_texts,
};

use anthology_vault::watcher::Kind;

pub fn file(path: &str) -> FilePath {
    FilePath::new(path).expect("test paths are valid")
}

pub fn files(paths: &[&str]) -> Vec<FilePath> {
    paths.iter().map(|path| file(path)).collect()
}

pub fn mv(old: &str, new: &str) -> Move {
    Move {
        old: file(old),
        new: file(new),
    }
}

pub fn note(path: &str, text: &str) -> Note {
    Note {
        path: file(path),
        text: text.to_owned(),
        index: IndexState::Current,
        online_only: false,
    }
}

pub const INSENSITIVE: Volume = Volume {
    case_sensitive: false,
};

pub const SENSITIVE: Volume = Volume {
    case_sensitive: true,
};

#[derive(Debug, Clone)]
pub struct World {
    pub volume: Volume,
    pub before: Vec<FilePath>,
    pub after: Vec<FilePath>,
    pub moves: Vec<Move>,
    pub folders: Vec<Move>,
}

impl World {
    pub fn renames(
        volume: Volume,
        before: &[FilePath],
        moves: Vec<Move>,
        folders: Vec<Move>,
    ) -> World {
        let mut after: Vec<FilePath> = Vec::new();
        for file in before {
            let new = moves
                .iter()
                .find(|m| m.old == *file)
                .map_or(file, |m| &m.new);
            if !after.contains(new) {
                after.push(new.clone());
            }
        }
        World {
            volume,
            before: before.to_vec(),
            after,
            moves,
            folders,
        }
    }

    pub fn folder(volume: Volume, before: &[FilePath], old: &str, new: &str) -> World {
        let (moves, folders) = folder_moves(before, &file(old), &file(new));
        World::renames(volume, before, moves, folders)
    }

    pub fn change(&self) -> Change {
        Change::new(
            Arc::new(FileSet::new(self.volume, self.before.iter().cloned())),
            Arc::new(FileSet::new(self.volume, self.after.iter().cloned())),
            &self.moves,
            &self.folders,
        )
    }

    pub fn unmoved_arrivals(&self, on_disk: &[FilePath]) -> Vec<FilePath> {
        let new = self.after.iter().filter(|path| !on_disk.contains(path));
        new.cloned().collect()
    }

    pub fn reversed(&self) -> World {
        let back = |moves: &[Move]| {
            moves
                .iter()
                .map(|m| Move {
                    old: m.new.clone(),
                    new: m.old.clone(),
                })
                .collect()
        };
        World {
            volume: self.volume,
            before: self.after.clone(),
            after: self.before.clone(),
            moves: back(&self.moves),
            folders: back(&self.folders),
        }
    }
}

pub fn renamed_notes(change: &Change, renamed: &Renamed, notes: &[Note]) -> Vec<Note> {
    notes
        .iter()
        .map(|note| {
            let edit = renamed.edits.iter().find(|edit| edit.old == note.path);
            Note {
                path: change.new_path(&note.path),
                text: edit.map_or(&note.text, |edit| &edit.wrote).clone(),
                index: edit.map_or(note.index, |_| IndexState::Current),
                online_only: note.online_only,
            }
        })
        .collect()
}

pub fn on_disk(files: &[FilePath]) -> FilesOnDisk {
    let folders = files.iter().flat_map(|file| {
        let path = file.as_str();
        path.match_indices('/').map(move |(end, _)| &path[..end])
    });
    let folders = folders.map(|folder| (file(folder), Kind::Dir));
    let files = files.iter().map(|file| (file.clone(), Kind::File));
    FilesOnDisk::from_all_entries(folders.chain(files))
}

pub struct Undo<'a> {
    pub files: &'a [FilePath],
    pub visible: &'a [FilePath],
    pub visible_next: &'a [FilePath],
    pub notes: &'a [Note],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UndoneVault {
    pub files: Vec<FilePath>,
    pub notes: Vec<Note>,
    pub skipped: Vec<(FilePath, Skip)>,
    pub broken: Vec<FilePath>,
}

pub fn undo(scan: Scan, change: &Change, renamed: &Renamed, from: &Undo) -> Option<UndoneVault> {
    let back = undo_moves(change, &on_disk(from.files))?;
    let volume = change.before().volume();
    let undone = undo_texts(
        scan,
        &back,
        renamed,
        &FileSet::new(volume, from.visible.iter().cloned()),
        &FileSet::new(volume, from.visible_next.iter().cloned()),
        from.notes,
    );
    let notes = from.notes.iter().map(|note| {
        let path = change.undo_path(&note.path);
        match undone.restored.iter().find(|r| r.note == path) {
            Some(restored) => Note {
                path,
                text: restored.text.clone(),
                index: match note.index {
                    IndexState::NotIndexed => IndexState::NotIndexed,
                    IndexState::Outdated | IndexState::Current => IndexState::Current,
                },
                online_only: note.online_only,
            },
            None => Note {
                path,
                ..note.clone()
            },
        }
    });
    Some(UndoneVault {
        files: from
            .files
            .iter()
            .map(|file| {
                back.moves()
                    .iter()
                    .find(|m| m.old == *file)
                    .map_or(file, |m| &m.new)
                    .clone()
            })
            .collect(),
        notes: notes.collect(),
        skipped: undone.skipped,
        broken: undone.broken,
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        write!(out, "{b:02X}").expect("writing to a String does not fail");
        out
    })
}

fn show_text(bytes: &[u8]) -> String {
    format!("x{}", hex(bytes))
}

fn show_bytes_path(path: &[u8]) -> String {
    path.split(|&b| b == b'/')
        .map(hex)
        .collect::<Vec<_>>()
        .join("/")
}

fn show_path(path: &FilePath) -> String {
    show_bytes_path(path.as_str().as_bytes())
}

fn show_found(path: Option<&FilePath>) -> String {
    path.map_or("none".to_owned(), show_path)
}

fn show_list<T>(items: &[T], show: impl Fn(&T) -> String) -> String {
    if items.is_empty() {
        "-".to_owned()
    } else {
        items.iter().map(show).collect::<Vec<_>>().join(",")
    }
}

fn show_place(place: &Location) -> String {
    format!(
        "{}:{}",
        place.levels_above_vault(),
        show_bytes_path(place.path())
    )
}

fn show_move(m: &Move) -> String {
    format!("{}>{}", show_path(&m.old), show_path(&m.new))
}

fn show_note(note: &Note) -> String {
    let state = match note.index {
        IndexState::NotIndexed => "none",
        IndexState::Outdated => "outdated",
        IndexState::Current => "current",
    };
    format!(
        "{}:{}:{state}:{}",
        show_path(&note.path),
        show_text(note.text.as_bytes()),
        u8::from(note.online_only)
    )
}

fn show_skip(skip: Skip) -> &'static str {
    match skip {
        Skip::ContentChanged => "contentChanged",
        Skip::LinksWouldChange => "linksWouldChange",
        Skip::NoteMissing => "noteMissing",
        Skip::OnlineOnly => "onlineOnly",
    }
}

fn show_skipped((path, skip): &(FilePath, Skip)) -> String {
    format!("{}:{}", show_path(path), show_skip(*skip))
}

fn show_edit(edit: &Edit) -> String {
    format!(
        "{}:{}:{}:{}",
        show_path(&edit.old),
        show_path(&edit.new),
        show_text(edit.was.as_bytes()),
        show_text(edit.wrote.as_bytes())
    )
}

fn show_stray(stray: &Stray) -> String {
    format!(
        "{}:{}:{}",
        show_path(&stray.note),
        show_text(&stray.target),
        show_found(stray.without_rename.as_ref())
    )
}

fn show_span(span: &LinkSpan) -> String {
    format!("{}:{}:{}", span.start, span.end, u8::from(span.angle))
}

fn split(raw: &[u8]) -> (&[u8], &[u8]) {
    let at = (0..raw.len())
        .find(|&at| raw[at] == b'#' || (raw[at..].starts_with(b"\\#")))
        .unwrap_or(raw.len());
    raw.split_at(at)
}

fn names_invalid_bytes(src: &FilePath, raw: &[u8]) -> bool {
    locate(src, raw).is_some_and(|place| str::from_utf8(place.path()).is_err())
}

fn seems_to_name_a_file(files: &FileSet, src: &FilePath, raw: &[u8]) -> bool {
    locate(src, raw).is_some_and(|place| {
        let seen = String::from_utf8_lossy(place.path());
        place.levels_above_vault() == 0
            && seen.as_bytes() != place.path()
            && files.contains(&file(&seen))
    })
}

fn dest_branch(change: &Change, src: &FilePath, dest: &Dest, new: &Dest) -> &'static str {
    let edited = new != dest;
    let moved = change.new_path(src) != *src;
    let Some(place) = locate(src, &dest.raw) else {
        return "dest: not a file";
    };
    let target = change.before().resolve(src, &dest.raw);
    let was: Location = target.as_ref().map_or(place, Location::from);
    let canonical = dest.angle && split(&dest.raw).0 == target_naming(src, &was).as_bytes();
    let followed = target.as_ref().and_then(|target| change.follow(target));
    match (&target, followed, moved, canonical, edited) {
        (_, Some(_), _, true, true) => "dest: canonical, rewritten",
        (_, Some(_), _, true, false) => "dest: canonical, still right",
        (_, Some(_), _, false, true) => "dest: other form, no longer reaches its file",
        (_, Some(_), _, false, false) => "dest: other form, still reaches its file",
        (_, None, false, _, _) => "dest: dangling or lost, note not moved",
        (Some(_), None, true, _, true) => "dest: file lost, moved note, rewritten",
        (Some(_), None, true, _, false) => "dest: file lost, moved note, kept",
        (None, None, true, _, _) if was.levels_above_vault() > 0 => {
            if edited {
                "dest: outside the vault, rewritten"
            } else {
                "dest: outside the vault, kept"
            }
        }
        (None, None, true, _, true) => "dest: dangling, moved note, rewritten",
        (None, None, true, _, false) => "dest: dangling, moved note, kept",
    }
}

pub struct Session {
    pub lines: Vec<(String, String)>,
    pub counts: BTreeMap<&'static str, usize>,
    names: HashSet<Vec<u8>>,
    spans: HashMap<String, Vec<LinkSpan>>,
    change: Change,
    renamed: Renamed,
}

impl Session {
    pub fn new() -> Session {
        Session {
            lines: Vec::new(),
            counts: BTreeMap::new(),
            names: HashSet::new(),
            spans: HashMap::new(),
            change: World::renames(INSENSITIVE, &[], Vec::new(), Vec::new()).change(),
            renamed: Renamed::default(),
        }
    }

    pub fn count(&mut self, branch: &'static str) {
        *self.counts.entry(branch).or_default() += 1;
    }

    fn count_if(&mut self, holds: bool, branch: &'static str) {
        if holds {
            self.count(branch);
        }
    }

    fn push(&mut self, input: String, rust: impl Into<String>) {
        self.lines.push((input, rust.into()));
    }

    fn name_keys(&mut self, path: &[u8]) {
        for name in path.split(|&b| b == b'/') {
            if name.is_ascii() || !self.names.insert(name.to_vec()) {
                continue;
            }
            let key = |volume: Volume| match str::from_utf8(name) {
                Ok(name) => hex(volume.key(name).as_bytes()),
                Err(_) => hex(name),
            };
            let line = format!("name {} {} {}", hex(name), key(SENSITIVE), key(INSENSITIVE));
            self.push(line, "ok");
        }
    }

    fn link_names(&mut self, src: &FilePath, raw: &[u8]) {
        for src in [src.clone(), self.change.new_path(src)] {
            if let Some(place) = locate(&src, raw) {
                self.name_keys(place.path());
            }
        }
    }

    fn scanned<T>(&mut self, scan: Scan, notes: &[Note], run: impl Fn(&Self, Scan) -> T) -> T {
        let seen = RefCell::new(Vec::new());
        let recording = |text: &str| {
            let spans = scan(text);
            seen.borrow_mut().push((text.to_owned(), spans.clone()));
            spans
        };
        for note in notes {
            recording(&note.text);
        }
        let out = run(self, &recording);
        for (text, spans) in seen.into_inner() {
            for note in notes {
                let found = spans.iter().filter_map(|span| {
                    text.as_bytes()
                        .get(span.start..span.end.min(text.len()))
                        .map(<[u8]>::to_vec)
                });
                for raw in found.collect::<Vec<_>>() {
                    self.link_names(&note.path, &raw);
                }
            }
            if self.spans.get(&text) != Some(&spans) {
                let line = format!(
                    "spans {} {}",
                    show_text(text.as_bytes()),
                    show_list(&spans, show_span)
                );
                self.push(line, "ok");
                self.spans.insert(text, spans);
            }
        }
        out
    }

    pub fn change(&mut self, world: &World) {
        let moves = world.moves.iter().chain(&world.folders);
        let paths: Vec<FilePath> = moves
            .flat_map(|m| [m.old.clone(), m.new.clone()])
            .chain(world.before.iter().chain(&world.after).cloned())
            .collect();
        for path in &paths {
            self.name_keys(path.as_str().as_bytes());
        }
        self.change = world.change();
        let line = format!(
            "change {} {} {} {} {}",
            u8::from(world.volume.case_sensitive),
            show_list(&world.before, show_path),
            show_list(&world.after, show_path),
            show_list(&world.moves, show_move),
            show_list(&world.folders, show_move),
        );
        self.push(line, "ok");
    }

    pub fn locate(&mut self, src: &FilePath, raw: &[u8]) {
        let place = locate(src, raw);
        self.count(match &place {
            None => "locate: not a file",
            Some(place) if place.levels_above_vault() > 0 => "locate: outside the vault",
            Some(place) if str::from_utf8(place.path()).is_err() => "locate: name not UTF-8",
            Some(_) => "locate: in the vault",
        });
        self.push(
            format!("locate {} {}", show_path(src), show_text(raw)),
            place.as_ref().map_or("none".to_owned(), show_place),
        );
    }

    pub fn resolve(&mut self, src: &FilePath, raw: &[u8]) {
        self.link_names(src, raw);
        let before = self.change.before().resolve(src, raw);
        let after = self.change.after().resolve(src, raw);
        let place = locate(src, raw);
        for (files, found) in [
            (self.change.before(), &before),
            (self.change.after(), &after),
        ] {
            let branch = match (&place, found) {
                (Some(place), Some(found)) if place.path() == found.as_str().as_bytes() => {
                    "resolve: exact spelling"
                }
                (_, Some(found)) => {
                    let key = |path: &FilePath| files.volume().key(path.as_str());
                    let rivals = files.iter().filter(|file| key(file) == key(found)).count();
                    if rivals > 1 {
                        "resolve: smallest of several"
                    } else {
                        "resolve: other spelling"
                    }
                }
                (_, None) => "resolve: nothing",
            };
            *self.counts.entry(branch).or_default() += 1;
        }
        self.count_if(
            seems_to_name_a_file(self.change.before(), src, raw),
            "resolve: invalid bytes, beside a file named with U+FFFD",
        );
        self.push(
            format!("resolve {} {}", show_path(src), show_text(raw)),
            format!(
                "{} {}",
                show_found(before.as_ref()),
                show_found(after.as_ref())
            ),
        );
    }

    pub fn write(&mut self, src: &FilePath, place: &Location) {
        let target = target_naming(src, place);
        self.count_if(target.starts_with("./"), "write: ./ guard");
        self.count_if(target.contains('%'), "write: percent-encoded");
        self.count_if(
            str::from_utf8(place.path()).is_err(),
            "write: invalid byte encoded",
        );
        self.count_if(target.starts_with("../"), "write: climbs");
        self.count_if(place.levels_above_vault() > 0, "write: outside the vault");
        self.push(
            format!("write {} {}", show_path(src), show_place(place)),
            show_text(target.as_bytes()),
        );
    }

    pub fn paths(&mut self, path: &FilePath) {
        self.name_keys(path.as_str().as_bytes());
        let new = self.change.new_path(path);
        let follow = self.change.follow(path);
        let undone = self.change.undo_path(path);
        self.count_if(follow.is_none(), "paths: not followed");
        self.count_if(undone != *path, "paths: moves back");
        self.push(
            format!("paths {}", show_path(path)),
            format!(
                "{} {} {}",
                show_path(&new),
                show_found(follow.as_ref()),
                show_path(&undone)
            ),
        );
    }

    pub fn folder(&mut self, files: &[FilePath], old: &str, new: &str) {
        let world = World::folder(INSENSITIVE, files, old, new);
        let after: Vec<FilePath> = files
            .iter()
            .map(|path| world.change().new_path(path))
            .collect();
        self.count(match world.folders.len() {
            1 => "folder: no folders inside",
            _ => "folder: folders inside",
        });
        self.push(
            format!(
                "folder {} {} {}",
                show_list(files, show_path),
                show_path(&file(old)),
                show_path(&file(new))
            ),
            format!(
                "{} {} {}",
                show_list(&after, show_path),
                show_list(&world.moves, show_move),
                show_list(&world.folders, show_move)
            ),
        );
    }

    pub fn dest(&mut self, src: &FilePath, dest: &Dest) {
        self.link_names(src, &dest.raw);
        let new = rewrite_dest(&self.change, src, dest);
        self.count(dest_branch(&self.change, src, dest, &new));
        self.count_if(
            seems_to_name_a_file(self.change.before(), src, &dest.raw),
            "dest: invalid bytes, beside a file named with U+FFFD",
        );
        if new != *dest {
            let fragment = split(&dest.raw).1;
            self.count_if(new.raw.starts_with(b"./"), "dest: ./ guard written");
            self.count_if(!fragment.is_empty(), "dest: fragment carried over");
            self.count_if(
                !new.raw.ends_with(fragment),
                "dest: fragment gained an escape",
            );
            self.count_if(
                names_invalid_bytes(src, &dest.raw),
                "dest: invalid byte encoded",
            );
        }
        if str::from_utf8(&dest.raw).is_ok() {
            assert!(str::from_utf8(&new.raw).is_ok(), "{dest:?} became {new:?}");
        }
        self.push(
            format!(
                "dest {} {} {}",
                show_path(src),
                u8::from(dest.angle),
                show_text(&dest.raw)
            ),
            format!("{}{}", u8::from(new.angle), show_text(&new.raw)),
        );
    }

    pub fn note(&mut self, scan: Scan, note: &Note) -> Outcome {
        let outcome = self.scanned(scan, std::slice::from_ref(note), |s, scan| {
            plan(scan, &s.change, note)
        });
        let any_link = |holds: &dyn Fn(&[u8]) -> bool| {
            self.spans[&note.text].iter().any(|span| {
                let raw = note.text.as_bytes().get(span.start..span.end);
                raw.is_some_and(holds)
            })
        };
        let names_invalid_bytes = any_link(&|raw| names_invalid_bytes(&note.path, raw));
        let seems_to_name_a_file =
            any_link(&|raw| seems_to_name_a_file(self.change.before(), &note.path, raw));
        self.count_if(
            seems_to_name_a_file,
            "note: invalid bytes, beside a file named with U+FFFD",
        );
        self.count_if(
            names_invalid_bytes && matches!(outcome, Outcome::Rewritten(_)),
            "note: rewritten, with an invalid byte",
        );
        let hidden = self.change.follow(&note.path).is_none();
        let revealed = !self.change.before().contains(&note.path);
        self.count(match &outcome {
            Outcome::Rewritten(_) => "note: rewritten",
            Outcome::Skipped(Skip::ContentChanged) => "note: skipped, content changed",
            Outcome::Skipped(Skip::LinksWouldChange) => "note: skipped, links would change",
            Outcome::Skipped(Skip::OnlineOnly) => "note: skipped, online-only",
            Outcome::Skipped(Skip::NoteMissing) => "note: skipped, missing",
            Outcome::Unchanged if note.index == IndexState::NotIndexed => "note: not indexed",
            Outcome::Unchanged if hidden => "note: not visible after",
            Outcome::Unchanged if revealed => "note: not visible before",
            Outcome::Unchanged => "note: no edit needed",
        });
        self.push(
            format!("note {}", show_note(note)),
            match &outcome {
                Outcome::Unchanged => "unchanged".to_owned(),
                Outcome::Rewritten(text) => format!("rewritten {}", show_text(text.as_bytes())),
                Outcome::Skipped(why) => format!("skipped {}", show_skip(*why)),
            },
        );
        outcome
    }

    pub fn vault(&mut self, scan: Scan, notes: &[Note]) -> Vec<Note> {
        let renamed = self.scanned(scan, notes, |s, scan| rewrite_vault(scan, &s.change, notes));
        for stray in &renamed.strays {
            self.count(match stray.without_rename {
                None => "record: dangling link came to reach a file",
                Some(_) => "record: link came to reach another file",
            });
        }
        for note in notes {
            let revealed = !self.change.before().contains(&note.path)
                && self.change.follow(&note.path).is_some();
            self.count_if(revealed, "vault: note revealed by the rename");
            self.count_if(
                self.change.follow(&note.path).is_none(),
                "vault: note hidden by the rename",
            );
        }
        self.count_if(renamed.edits.len() > 1, "vault: several notes edited");
        let after = renamed_notes(&self.change, &renamed, notes);
        self.push(
            format!("vault {}", show_list(notes, show_note)),
            format!(
                "{} {} {} {}",
                show_list(&after, show_note),
                show_list(&renamed.skipped, show_skipped),
                show_list(&renamed.edits, show_edit),
                show_list(&renamed.strays, show_stray)
            ),
        );
        self.renamed = renamed;
        after
    }

    pub fn undo(&mut self, scan: Scan, from: &Undo) {
        let listed = [from.files, from.visible, from.visible_next];
        let paths = from.notes.iter().map(|note| &note.path);
        let paths: Vec<FilePath> = listed.into_iter().flatten().chain(paths).cloned().collect();
        for path in &paths {
            let undone = self.change.undo_path(path);
            self.name_keys(path.as_str().as_bytes());
            self.name_keys(undone.as_str().as_bytes());
        }
        let undone = self.scanned(scan, from.notes, |s, scan| {
            undo(scan, &s.change, &s.renamed, from)
        });
        match &undone {
            None => self.count("undo: refused"),
            Some(undone) => {
                self.count("undo: done");
                self.undo_branches(from, undone);
            }
        }
        self.push(
            format!(
                "undo {} {} {} {}",
                show_list(from.files, show_path),
                show_list(from.visible, show_path),
                show_list(from.visible_next, show_path),
                show_list(from.notes, show_note)
            ),
            undone.map_or("none".to_owned(), |undone| {
                format!(
                    "{} {} {} {}",
                    show_list(&undone.files, show_path),
                    show_list(&undone.notes, show_note),
                    show_list(&undone.skipped, show_skipped),
                    show_list(&undone.broken, show_path)
                )
            }),
        );
    }

    fn undo_branches(&mut self, from: &Undo, undone: &UndoneVault) {
        for (note, after) in from.notes.iter().zip(&undone.notes) {
            self.count_if(note.text != after.text, "undo: text restored");
            let broken = undone.broken.contains(&after.path);
            let recorded = self.renamed.strays.iter().any(|s| s.note == note.path);
            self.count_if(broken, "undo: note reported as broken");
            self.count_if(broken && recorded, "undo: broken beyond the record");
            self.count_if(!broken && recorded, "undo: the record explains the loss");
        }
        for (_, why) in &undone.skipped {
            self.count(match why {
                Skip::ContentChanged => "undo: skipped, content changed",
                Skip::NoteMissing => "undo: skipped, missing",
                Skip::OnlineOnly => "undo: skipped, online-only",
                Skip::LinksWouldChange => "undo: skipped, links would change",
            });
        }
        let carried = from
            .files
            .iter()
            .zip(&undone.files)
            .filter(|(file, after)| file != after && !self.change.after().contains(file))
            .count();
        self.count_if(carried > 0, "undo: unseen file carried back");
    }

    pub fn backlinks(&mut self, scan: Scan, notes: &[Note], target: &FilePath) {
        let found = self.scanned(scan, notes, |s, scan| {
            backlinks(scan, s.change.before(), notes, target)
        });
        self.count(if found.is_empty() {
            "backlinks: none"
        } else {
            "backlinks: found"
        });
        self.push(
            format!(
                "backlinks {} {}",
                show_list(notes, show_note),
                show_path(target)
            ),
            show_list(&found, |(path, index)| {
                format!("{}:{index}", show_path(path))
            }),
        );
    }
}
