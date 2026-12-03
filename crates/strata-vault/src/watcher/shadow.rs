use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Bound;
use std::path::{Path, PathBuf};

use super::Meta;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Shadow {
    entries: BTreeMap<PathBuf, Meta>,
    by_ino: HashMap<u64, BTreeSet<PathBuf>>,
}

impl Shadow {
    pub fn new() -> Shadow {
        Shadow::default()
    }

    pub fn get(&self, rel: &Path) -> Option<&Meta> {
        self.entries.get(rel)
    }

    pub fn paths_with(&self, ino: u64) -> impl Iterator<Item = &PathBuf> {
        self.by_ino.get(&ino).into_iter().flatten()
    }

    pub fn insert(&mut self, rel: PathBuf, meta: Meta) {
        if let Some(previous) = self.entries.insert(rel.clone(), meta) {
            self.unlink(previous.ino, &rel);
        }
        self.by_ino.entry(meta.ino).or_default().insert(rel);
    }

    pub fn remove(&mut self, rel: &Path) -> Option<Meta> {
        let meta = self.entries.remove(rel)?;
        self.unlink(meta.ino, rel);
        Some(meta)
    }

    fn unlink(&mut self, ino: u64, rel: &Path) {
        if let Some(paths) = self.by_ino.get_mut(&ino) {
            paths.remove(rel);
            if paths.is_empty() {
                self.by_ino.remove(&ino);
            }
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&PathBuf, &Meta)> {
        self.entries.iter()
    }

    pub fn descendants(&self, dir: &Path) -> Vec<PathBuf> {
        self.entries
            .range::<Path, _>((Bound::Excluded(dir), Bound::Unbounded))
            .map(|(path, _)| path)
            .take_while(|path| path.starts_with(dir))
            .cloned()
            .collect()
    }

    pub fn remove_tree(&mut self, rel: &Path) {
        for path in self.descendants(rel) {
            self.remove(&path);
        }
        self.remove(rel);
    }

    pub fn move_tree(&mut self, from: &Path, to: &Path) {
        let mut moved = Vec::new();
        if let Some(meta) = self.remove(from) {
            moved.push((to.to_path_buf(), meta));
        }
        for path in self.descendants(from) {
            if let (Some(meta), Ok(suffix)) = (self.remove(&path), path.strip_prefix(from)) {
                moved.push((to.join(suffix), meta));
            }
        }
        self.remove_tree(to);
        for (path, meta) in moved {
            self.insert(path, meta);
        }
    }
}

impl FromIterator<(PathBuf, Meta)> for Shadow {
    fn from_iter<I: IntoIterator<Item = (PathBuf, Meta)>>(iter: I) -> Shadow {
        let mut shadow = Shadow::new();
        for (path, meta) in iter {
            shadow.insert(path, meta);
        }
        shadow
    }
}
