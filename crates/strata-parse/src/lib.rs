mod block;

pub use block::MAX_NESTING;
mod frontmatter;
mod inline;
#[cfg(test)]
mod lean_diff;
mod lines;
mod model;

use std::fmt;

pub use model::{
    Block, BlockKind, Content, Diagnostic, Document, Frontmatter, Inline, ListItem, Priority, Span,
    Task, TaskState,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub old_end: usize,
    pub new_end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EditMismatch {
    pub edit: Edit,
    pub previous_len: usize,
    pub new_len: usize,
}

impl fmt::Display for EditMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "edit {:?} does not turn a {}-byte document into a {}-byte one",
            self.edit, self.previous_len, self.new_len
        )
    }
}

impl std::error::Error for EditMismatch {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reparsed {
    pub document: Document,
    pub region: Span,
}

pub fn parse(text: &str) -> Document {
    let mut blocks = Vec::new();
    let mut diagnostics = Vec::new();
    let body_start = match frontmatter::locate(text) {
        Some((span, yaml)) => {
            let (block, diagnostic) = frontmatter::block(text, span, yaml);
            blocks.push(block);
            diagnostics.extend(diagnostic);
            span.end
        }
        None => 0,
    };
    blocks.extend(block::BlockParser::new(text, body_start));
    document(text.len(), blocks, diagnostics)
}

pub fn reparse(previous: &Document, text: &str, edit: Edit) -> Result<Reparsed, EditMismatch> {
    let consistent = edit.start <= edit.old_end
        && edit.old_end <= previous.len
        && edit.start <= edit.new_end
        && previous.len - edit.old_end + edit.new_end == text.len();
    if !consistent {
        return Err(EditMismatch {
            edit,
            previous_len: previous.len,
            new_len: text.len(),
        });
    }
    let delta = edit.new_end as isize - edit.old_end as isize;
    let (old_frontmatter, old_body) = match previous.blocks.split_first() {
        Some((first, rest)) if matches!(first.kind, BlockKind::Frontmatter(_)) => {
            (Some(first), rest)
        }
        _ => (None, previous.blocks.as_slice()),
    };
    let located = frontmatter::locate(text);
    let frontmatter_unchanged = match (old_frontmatter, located) {
        (None, None) => true,
        (Some(old), Some((span, _))) => old.span == span && edit.start >= span.end,
        _ => false,
    };

    let mut blocks = Vec::new();
    let mut diagnostics = Vec::new();
    let (restart, keep) = if frontmatter_unchanged {
        let body_start = old_frontmatter.map_or(0, |fm| fm.span.end);
        blocks.extend(old_frontmatter.cloned());
        diagnostics.clone_from(&previous.diagnostics);
        restart_point(old_body, body_start, edit.start)
    } else {
        let body_start = match located {
            Some((span, yaml)) => {
                let (block, diagnostic) = frontmatter::block(text, span, yaml);
                blocks.push(block);
                diagnostics.extend(diagnostic);
                span.end
            }
            None => 0,
        };
        (body_start, 0)
    };
    blocks.extend(old_body[..keep].iter().cloned());
    let first = if frontmatter_unchanged { restart } else { 0 };
    let mut region = Span::new(first, restart);
    for block in block::BlockParser::new(text, restart) {
        if block.span.start >= edit.new_end && !follows_definitions(blocks.last(), block.span.start)
        {
            let old_start = block.span.start.wrapping_add_signed(-delta);
            let found = old_body.binary_search_by_key(&old_start, |b| b.span.start);
            if let Some(resume) = found.ok().filter(|&r| {
                !follows_definitions(r.checked_sub(1).and_then(|p| old_body.get(p)), old_start)
            }) {
                blocks.extend(old_body[resume..].iter().map(|b| {
                    let mut b = b.clone();
                    b.shift(delta);
                    b
                }));
                return Ok(Reparsed {
                    document: document(text.len(), blocks, diagnostics),
                    region,
                });
            }
        }
        region.end = block.span.end;
        blocks.push(block);
    }
    Ok(Reparsed {
        document: document(text.len(), blocks, diagnostics),
        region: Span::new(region.start, text.len()),
    })
}

pub(crate) fn restart_point(old_body: &[Block], body_start: usize, at: usize) -> (usize, usize) {
    let containing = old_body.partition_point(|b| b.span.start <= at);
    let mut keep = containing.saturating_sub(2);
    while keep > 0 && follows_definitions(old_body.get(keep - 1), old_body[keep].span.start) {
        keep -= 1;
    }
    let restart = if containing >= 2 {
        old_body[keep].span.start
    } else {
        body_start
    };
    (restart, keep)
}

fn follows_definitions(previous: Option<&Block>, start: usize) -> bool {
    previous.is_some_and(|p| matches!(p.kind, BlockKind::LinkDefinitions) && p.span.end == start)
}

fn document(len: usize, blocks: Vec<Block>, diagnostics: Vec<Diagnostic>) -> Document {
    let mut gaps = Vec::new();
    let mut pos = 0;
    for block in &blocks {
        if block.span.start > pos {
            gaps.push(Span::new(pos, block.span.start));
        }
        pos = block.span.end;
    }
    if len > pos {
        gaps.push(Span::new(pos, len));
    }
    Document {
        len,
        blocks,
        gaps,
        diagnostics,
    }
}
