use std::cmp::Reverse;

use crate::model::{Block, BlockKind, Document, Inline, ListItem, Span, Task, TaskState};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ObjectKind {
    Math,
    Link,
    FencedCode,
    Section,
    OpenTask,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextObject {
    pub kind: ObjectKind,
    pub outer: Span,
    pub inner: Span,
}

impl TextObject {
    fn contains(&self, offset: usize) -> bool {
        self.outer.start <= offset && offset < self.outer.end
    }
}

fn objects_in_block(block: &Block, offset: usize, kind: ObjectKind) -> Vec<TextObject> {
    let delta = offset as isize;
    let object = |outer: Span, inner: Span| TextObject {
        kind,
        outer: outer.shifted(delta),
        inner: inner.shifted(delta),
    };
    let mut found = Vec::new();
    for node in block.nodes() {
        match (kind, &node.kind) {
            (ObjectKind::Math, BlockKind::DisplayMath { content, .. })
            | (ObjectKind::FencedCode, BlockKind::FencedCode { content, .. }) => {
                found.push(object(node.span, content.span));
            }
            (
                ObjectKind::OpenTask,
                BlockKind::ListItem(ListItem {
                    marker,
                    task:
                        Some(Task {
                            state: TaskState::Open,
                            checkbox,
                        }),
                    ..
                }),
            ) => found.push(object(Span::new(marker.start, node.span.end), *checkbox)),
            _ => {}
        }
        for inline in &node.inlines {
            match (kind, inline) {
                (ObjectKind::Math, Inline::Math { span, content, .. }) => {
                    found.push(object(*span, content.span));
                }
                (
                    ObjectKind::Link,
                    Inline::Link {
                        span,
                        label,
                        image: false,
                        ..
                    },
                ) => found.push(object(*span, *label)),
                _ => {}
            }
        }
    }
    found
}

fn earliest(objects: impl Iterator<Item = TextObject>) -> Option<TextObject> {
    objects.min_by_key(|object| (object.outer.start, Reverse(object.outer.end)))
}

fn latest(objects: impl Iterator<Item = TextObject>) -> Option<TextObject> {
    objects.max_by_key(|object| (object.outer.start, object.outer.end))
}

impl Document {
    fn heading_level(&self, index: usize) -> Option<u8> {
        match self.blocks.get(index)?.block.kind() {
            BlockKind::Heading { level, .. } => Some(*level),
            _ => None,
        }
    }

    fn section(&self, index: usize, level: u8) -> Option<TextObject> {
        let heading = self.blocks.get(index)?;
        let end = (index + 1..self.blocks.len())
            .find(|&later| {
                self.heading_level(later)
                    .is_some_and(|other| other <= level)
            })
            .and_then(|later| self.blocks.get(later))
            .map_or(self.len, |later| later.start);
        Some(TextObject {
            kind: ObjectKind::Section,
            outer: Span::new(heading.start, end),
            inner: Span::new(heading.end(), end),
        })
    }

    fn section_at(&self, index: usize) -> Option<TextObject> {
        self.section(index, self.heading_level(index)?)
    }

    fn last_block_starting_at_or_before(&self, offset: usize) -> Option<usize> {
        self.blocks.starting_at_or_before(offset).checked_sub(1)
    }

    fn block_objects(&self, index: usize, kind: ObjectKind) -> Vec<TextObject> {
        self.blocks
            .get(index)
            .map(|located| objects_in_block(located.block, located.start, kind))
            .unwrap_or_default()
    }

    pub fn object_at(&self, kind: ObjectKind, offset: usize) -> Option<TextObject> {
        if kind == ObjectKind::Section {
            let last = self.last_block_starting_at_or_before(offset)?;
            return (0..=last)
                .rev()
                .find_map(|index| self.section_at(index))
                .filter(|section| section.contains(offset));
        }
        let index = self.block_index_at(offset)?;
        self.block_objects(index, kind)
            .into_iter()
            .filter(|object| object.contains(offset))
            .min_by_key(|object| object.outer.end - object.outer.start)
    }

    pub fn next_object(&self, kind: ObjectKind, offset: usize) -> Option<TextObject> {
        let first = self.last_block_starting_at_or_before(offset).unwrap_or(0);
        (first..self.blocks.len()).find_map(|index| {
            let candidates = match kind {
                ObjectKind::Section => self.section_at(index).into_iter().collect(),
                _ => self.block_objects(index, kind),
            };
            earliest(
                candidates
                    .into_iter()
                    .filter(|object| object.outer.start > offset),
            )
        })
    }

    pub fn prev_object(&self, kind: ObjectKind, offset: usize) -> Option<TextObject> {
        let last = self.last_block_starting_at_or_before(offset)?;
        (0..=last).rev().find_map(|index| {
            let candidates = match kind {
                ObjectKind::Section => self.section_at(index).into_iter().collect(),
                _ => self.block_objects(index, kind),
            };
            latest(
                candidates
                    .into_iter()
                    .filter(|object| object.outer.start < offset),
            )
        })
    }
}
