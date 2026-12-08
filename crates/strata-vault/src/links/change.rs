use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::files::FileSet;
use super::path::{FilePath, Location, Volume};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Move {
    pub old: FilePath,
    pub new: FilePath,
}

pub fn folder_moves<'a>(
    files: impl IntoIterator<Item = &'a FilePath>,
    old: &FilePath,
    new: &FilePath,
) -> (Vec<Move>, Vec<Move>) {
    let moved = |path: &FilePath| Move {
        old: path.clone(),
        new: path.with_start(old.as_str().len(), new),
    };
    let inside = |path: &str| {
        path.strip_prefix(old.as_str())
            .is_some_and(|rest| rest.starts_with('/'))
    };
    let mut seen = HashSet::new();
    let mut file_moves = Vec::new();
    let mut folder_moves = vec![moved(old)];
    for file in files.into_iter().filter(|file| inside(file.as_str())) {
        file_moves.push(moved(file));
        for folder in file.folders().filter(|folder| inside(folder)) {
            if seen.insert(folder) {
                folder_moves.push(moved(&FilePath(folder.into())));
            }
        }
    }
    (file_moves, folder_moves)
}

#[derive(Debug)]
struct Folders {
    renamed: HashMap<FilePath, FilePath>,
    known: FileSet,
    levels: usize,
}

impl Folders {
    fn new(renamed: HashMap<FilePath, FilePath>, files: &FileSet) -> Folders {
        let mut known: HashSet<Arc<str>> = HashSet::new();
        if !renamed.is_empty() {
            known.extend(renamed.keys().map(|folder| folder.0.clone()));
            for file in files.iter() {
                for folder in file.folders() {
                    if !known.contains(folder) {
                        known.insert(folder.into());
                    }
                }
            }
        }
        let levels = |folder: &FilePath| folder.folders().count() + 1;
        Folders {
            levels: renamed.keys().map(levels).max().unwrap_or(0),
            renamed,
            known: FileSet::new(files.volume(), known.into_iter().map(FilePath)),
        }
    }

    fn deepest(&self, path: &[u8]) -> Option<(usize, &FilePath)> {
        let ends: Vec<usize> = (0..=path.len())
            .filter(|&at| at == path.len() || path[at] == b'/')
            .take(self.levels)
            .collect();
        ends.into_iter().rev().find_map(|end| {
            let folder = self.known.pick(str::from_utf8(&path[..end]).ok()?)?;
            Some((end, self.renamed.get(&folder)?))
        })
    }
}

#[derive(Debug)]
pub struct Change {
    before: Arc<FileSet>,
    after: Arc<FileSet>,
    moves: HashMap<FilePath, FilePath>,
    origins: HashMap<FilePath, FilePath>,
    folders: Folders,
    folder_origins: Folders,
}

fn first_of<'a>(
    pairs: impl Iterator<Item = (&'a FilePath, &'a FilePath)>,
) -> HashMap<FilePath, FilePath> {
    let mut map = HashMap::new();
    for (from, to) in pairs {
        map.entry(from.clone()).or_insert_with(|| to.clone());
    }
    map
}

impl Change {
    pub fn new(
        before: Arc<FileSet>,
        after: Arc<FileSet>,
        moves: &[Move],
        folders: &[Move],
    ) -> Change {
        assert_eq!(
            before.volume(),
            after.volume(),
            "a rename stays on one volume"
        );
        let forward = |moves: &[Move]| first_of(moves.iter().map(|m| (&m.old, &m.new)));
        let back = |moves: &[Move]| first_of(moves.iter().map(|m| (&m.new, &m.old)));
        Change {
            moves: forward(moves),
            origins: back(moves),
            folders: Folders::new(forward(folders), &before),
            folder_origins: Folders::new(back(folders), &after),
            before,
            after,
        }
    }

    pub fn before(&self) -> &FileSet {
        &self.before
    }

    pub fn after(&self) -> &FileSet {
        &self.after
    }

    pub(super) fn volume(&self) -> Volume {
        self.before.volume()
    }

    pub fn new_path(&self, file: &FilePath) -> FilePath {
        self.moves.get(file).unwrap_or(file).clone()
    }

    pub fn follow(&self, file: &FilePath) -> Option<FilePath> {
        let followed = match self.moves.get(file) {
            Some(new) => new,
            None if self.origins.contains_key(file) => return None,
            None => file,
        };
        self.after.contains(followed).then(|| followed.clone())
    }

    pub(super) fn carry(&self, place: Location) -> Location {
        match self.folders.deepest(&place.path) {
            Some((len, new)) if place.above == 0 => Location {
                above: 0,
                path: [new.as_str().as_bytes(), &place.path[len..]].concat(),
            },
            _ => place,
        }
    }

    fn is_settled(&self, file: &FilePath) -> bool {
        self.before.contains(file) && self.follow(file).as_ref() == Some(file)
    }

    pub fn undo_path(&self, file: &FilePath) -> FilePath {
        if let Some(old) = self.origins.get(file) {
            return old.clone();
        }
        if self.is_settled(file) {
            return file.clone();
        }
        match self.folder_origins.deepest(file.as_str().as_bytes()) {
            Some((len, old)) => file.with_start(len, old),
            None => file.clone(),
        }
    }

    pub(super) fn was_at(&self, file: &FilePath, undone: &FilePath) -> bool {
        self.before.contains(undone) && self.follow(undone).as_ref() == Some(file)
    }

    pub(super) fn moved_files(&self) -> impl Iterator<Item = &FilePath> {
        self.moves.keys()
    }

    pub(super) fn check_volume(&self, files: &FileSet) {
        assert_eq!(
            files.volume(),
            self.volume(),
            "the visible files are on the volume of the rename"
        );
    }

    pub(super) fn disturbed_keys(&self, seen: &FileSet, seen_next: &FileSet) -> HashSet<String> {
        self.check_volume(seen);
        self.check_volume(seen_next);
        seen.iter()
            .chain(seen_next.iter())
            .filter(|file| {
                !(seen.contains(file) && seen_next.contains(file) && self.is_settled(file))
            })
            .map(|file| self.volume().key(file.as_str()))
            .collect()
    }
}
