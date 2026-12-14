use std::collections::{BTreeMap, HashMap};

use super::Path;

#[derive(Debug, Clone)]
pub struct Seq<V> {
    by_path: HashMap<Path, (i64, V)>,
    order: BTreeMap<i64, Path>,
}

impl<V> Default for Seq<V> {
    fn default() -> Seq<V> {
        Seq {
            by_path: HashMap::new(),
            order: BTreeMap::new(),
        }
    }
}

impl<V> Seq<V> {
    pub fn get(&self, p: &Path) -> Option<&V> {
        self.by_path.get(p).map(|(_, v)| v)
    }

    pub fn get_mut(&mut self, p: &Path) -> Option<&mut V> {
        self.by_path.get_mut(p).map(|(_, v)| v)
    }

    pub fn key(&self, p: &Path) -> Option<i64> {
        self.by_path.get(p).map(|(k, _)| *k)
    }

    pub fn contains(&self, p: &Path) -> bool {
        self.by_path.contains_key(p)
    }

    pub fn first_key(&self) -> i64 {
        self.order.keys().next().copied().unwrap_or(0)
    }

    pub fn last_key(&self) -> i64 {
        self.order.keys().next_back().copied().unwrap_or(0)
    }

    pub fn insert_at(&mut self, key: i64, p: Path, v: V) {
        if let Some((old, _)) = self.by_path.insert(p.clone(), (key, v)) {
            self.order.remove(&old);
        }
        let displaced = self.order.insert(key, p);
        assert!(
            displaced.is_none(),
            "order keys are handed out once per sequence"
        );
    }

    pub fn push(&mut self, p: Path, v: V) {
        let key = if self.order.is_empty() {
            0
        } else {
            self.last_key() + 1
        };
        self.insert_at(key, p, v);
    }

    pub fn set(&mut self, p: &Path, v: V) -> bool {
        match self.by_path.get_mut(p) {
            Some((_, old)) => {
                *old = v;
                true
            }
            None => false,
        }
    }

    pub fn remove(&mut self, p: &Path) -> Option<V> {
        let (key, v) = self.by_path.remove(p)?;
        self.order.remove(&key);
        Some(v)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Path, &V)> {
        self.order.values().map(|p| (p, &self.by_path[p].1))
    }

    pub fn iter_keyed(&self) -> impl Iterator<Item = (i64, &Path, &V)> {
        self.order.iter().map(|(k, p)| (*k, p, &self.by_path[p].1))
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.order.values()
    }
}
