use std::ops::{Deref, DerefMut, Index, IndexMut};

#[cfg(test)]
thread_local! {
    static WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn work() -> usize {
    WORK.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(crate) fn count(steps: usize) {
    WORK.with(|w| w.set(w.get() + steps));
}

#[cfg(not(test))]
#[inline(always)]
pub(crate) fn count(_: usize) {}

#[derive(Debug)]
pub(crate) struct Counted<T>(Vec<T>);

impl<T> Counted<T> {
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn push(&mut self, item: T) {
        count(1);
        self.0.push(item);
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        count(1);
        self.0.pop()
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        count(self.0.len().saturating_sub(len));
        self.0.truncate(len);
    }

    pub(crate) fn get(&self, at: usize) -> Option<&T> {
        count(1);
        self.0.get(at)
    }

    pub(crate) fn last(&self) -> Option<&T> {
        count(1);
        self.0.last()
    }

    pub(crate) fn last_mut(&mut self) -> Option<&mut T> {
        count(1);
        self.0.last_mut()
    }

    pub(crate) fn into_vec(self) -> Vec<T> {
        count(self.0.len());
        self.0
    }
}

impl<T> Default for Counted<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Index<usize> for Counted<T> {
    type Output = T;

    fn index(&self, at: usize) -> &T {
        count(1);
        &self.0[at]
    }
}

impl<T> IndexMut<usize> for Counted<T> {
    fn index_mut(&mut self, at: usize) -> &mut T {
        count(1);
        &mut self.0[at]
    }
}

impl<T> Deref for Counted<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        count(self.0.len());
        &self.0
    }
}

impl<T> DerefMut for Counted<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        count(self.0.len());
        &mut self.0
    }
}

impl<T: Clone> Clone for Counted<T> {
    fn clone(&self) -> Self {
        Self(self.to_vec())
    }
}

impl<T: PartialEq> PartialEq for Counted<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for Counted<T> {}

#[cfg(test)]
mod tests {
    use super::{Counted, work};

    #[test]
    fn visiting_every_item_is_counted_however_it_is_written() {
        type Visit = fn(Counted<usize>);
        let visits: &[(&str, Visit)] = &[
            ("iter", |v| assert_eq!(v.iter().count(), 100)),
            ("iter_mut", |mut v| v.iter_mut().for_each(|x| *x += 1)),
            ("slice", |v| assert!(!v.contains(&100))),
            ("sort", |mut v| v.sort_unstable()),
            ("index", |v| (0..100).for_each(|i| assert_eq!(v[i], i))),
            ("index_mut", |mut v| (0..100).for_each(|i| v[i] += 1)),
            ("get", |v| assert!((0..100).all(|i| v.get(i) == Some(&i)))),
            ("last", |v| assert!((0..100).all(|_| v.last() == Some(&99)))),
            ("last_mut", |mut v| {
                assert!((0..100).all(|_| v.last_mut().is_some()))
            }),
            ("pop", |mut v| while v.pop().is_some() {}),
            ("truncate", |mut v| v.truncate(0)),
            ("clone", |v| drop(v.clone())),
            ("eq", |v| assert!(v == v)),
            ("into_vec", |v| drop(v.into_vec())),
            ("take", |mut v| drop(std::mem::take(&mut v).into_vec())),
        ];
        for (name, visit) in visits {
            let start = work();
            let mut items = Counted::default();
            (0..100).for_each(|i| items.push(i));
            let pushed = work();
            assert_eq!(pushed - start, 100);
            visit(items);
            assert!(work() - pushed >= 100, "{name}");
        }
    }
}
