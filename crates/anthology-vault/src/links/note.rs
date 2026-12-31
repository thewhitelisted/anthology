use anthology_parse::{Document, Inline, parse};

use super::change::Change;
use super::files::FileSet;
use super::path::{FilePath, Location};
use super::target::{Dest, locate};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LinkSpan {
    pub start: usize,
    pub end: usize,
    pub angle: bool,
}

impl LinkSpan {
    fn outer_start(self) -> usize {
        self.start.saturating_sub(usize::from(self.angle))
    }

    fn outer_end(self) -> usize {
        self.end + usize::from(self.angle)
    }
}

pub type Scan<'a> = &'a dyn Fn(&str) -> Vec<LinkSpan>;

pub fn link_spans(text: &str) -> Vec<LinkSpan> {
    let document = parse(text);
    link_spans_from_doc(&document)
}

pub fn link_spans_from_doc(document: &Document) -> Vec<LinkSpan> {
    let mut spans = Vec::new();
    document.visit_blocks_in_range(0..document.len, |block_ref| {
        let offset = block_ref.offset();
        for node in block_ref.relative().nodes() {
            for inline in &node.inlines {
                if let Inline::Link { target, angle, .. } = inline {
                    spans.push(LinkSpan {
                        start: offset + target.start,
                        end: offset + target.end,
                        angle: *angle,
                    });
                }
            }
        }
    });
    spans
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexState {
    NotIndexed,
    Outdated,
    Current,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Note {
    pub path: FilePath,
    pub text: String,
    pub index: IndexState,
    pub online_only: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Skip {
    ContentChanged,
    LinksWouldChange,
    NoteMissing,
    OnlineOnly,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Unchanged,
    Rewritten(String),
    Skipped(Skip),
}

pub fn rewrite_dest(change: &Change, note: &FilePath, dest: &Dest) -> Dest {
    let moved = change.new_path(note);
    let target = change.before().resolve(note, &dest.raw);
    let followed = target.as_ref().and_then(|file| change.follow(file));
    let (was, now, still_aims): (Location, Location, bool) = match (&target, &followed) {
        (Some(file), Some(new)) => (
            file.into(),
            new.into(),
            change.after().resolve(&moved, &dest.raw).as_ref() == Some(new),
        ),
        _ if moved == *note => return dest.clone(),
        _ => {
            let place = match &target {
                Some(file) => Some(file.into()),
                None => locate(note, &dest.raw),
            };
            let Some(was) = place else {
                return dest.clone();
            };
            let now = change.carry(was.clone());
            let still_aims = locate(&moved, &dest.raw)
                .is_some_and(|place| change.volume().same_place(&place, &now));
            (was, now, still_aims)
        }
    };
    if still_aims && !dest.is_canonical(note, &was) {
        dest.clone()
    } else {
        dest.naming(&moved, &now)
    }
}

fn sorted(mut spans: Vec<LinkSpan>) -> Vec<LinkSpan> {
    spans.sort_unstable();
    spans
}

pub(super) struct Links<'a> {
    pub(super) note: &'a FilePath,
    text: &'a str,
    spans: Vec<LinkSpan>,
}

impl<'a> Links<'a> {
    pub(super) fn scan(scan: Scan, note: &'a FilePath, text: &'a str) -> Links<'a> {
        let spans = sorted(scan(text));
        Links { note, text, spans }
    }

    pub(super) fn at(note: &'a FilePath, text: &'a str, spans: Vec<LinkSpan>) -> Links<'a> {
        Links { note, text, spans }
    }

    pub(super) fn spans(&self) -> &[LinkSpan] {
        &self.spans
    }

    pub(super) fn len(&self) -> usize {
        self.spans.len()
    }

    fn slice(&self, start: usize, end: usize) -> &'a [u8] {
        let text = self.text.as_bytes();
        let end = end.min(text.len());
        &text[start.min(end)..end]
    }

    pub(super) fn raw(&self, index: usize) -> Option<&'a [u8]> {
        let span = self.spans.get(index)?;
        Some(self.slice(span.start, span.end))
    }

    fn dest(&self, span: LinkSpan) -> Dest {
        Dest {
            angle: span.angle,
            raw: self.slice(span.start, span.end).to_vec(),
        }
    }

    pub(super) fn target(&self, files: &FileSet, index: usize) -> Option<FilePath> {
        files.resolve(self.note, self.raw(index)?)
    }

    fn are_where_the_text_has_them(&self) -> bool {
        let text = self.text.as_bytes();
        let mut pos = 0;
        self.spans.iter().all(|span| {
            let ok = pos <= span.outer_start()
                && span.start <= span.end
                && span.outer_end() <= text.len()
                && (!span.angle
                    || (span.start >= 1 && text[span.start - 1] == b'<' && text[span.end] == b'>'))
                && self.dest(*span).reads_back();
            pos = span.outer_end();
            ok
        })
    }

    fn with_dests(&self, scan: Scan, dests: &[Dest]) -> Option<(String, Vec<LinkSpan>)> {
        if !self.are_where_the_text_has_them() {
            return None;
        }
        let mut out = Vec::with_capacity(self.text.len());
        let mut spans = Vec::with_capacity(self.spans.len());
        let mut pos = 0;
        for (span, dest) in self.spans.iter().zip(dests) {
            out.extend(self.slice(pos, span.outer_start()));
            let start = out.len() + usize::from(dest.angle);
            spans.push(LinkSpan {
                start,
                end: start + dest.raw.len(),
                angle: dest.angle,
            });
            dest.render(&mut out);
            pos = span.outer_end();
        }
        out.extend(self.slice(pos, self.text.len()));
        let text = String::from_utf8(out).ok()?;
        (sorted(scan(&text)) == spans).then_some((text, spans))
    }
}

pub(super) fn is_recorded(change: &Change, note: &Note) -> bool {
    note.index != IndexState::NotIndexed && change.follow(&note.path).is_some()
}

pub fn plan(scan: Scan, change: &Change, note: &Note) -> Outcome {
    if !is_recorded(change, note) {
        return Outcome::Unchanged;
    }
    let links = Links::scan(scan, &note.path, &note.text);
    plan_links(scan, change, note, &links).0
}

pub(super) fn plan_links(
    scan: Scan,
    change: &Change,
    note: &Note,
    links: &Links,
) -> (Outcome, Vec<LinkSpan>) {
    let old: Vec<Dest> = links.spans.iter().map(|span| links.dest(*span)).collect();
    let new: Vec<Dest> = old
        .iter()
        .map(|dest| rewrite_dest(change, &note.path, dest))
        .collect();
    let outcome = if old == new || !change.before().contains(&note.path) {
        Outcome::Unchanged
    } else if note.online_only {
        Outcome::Skipped(Skip::OnlineOnly)
    } else if note.index != IndexState::Current {
        Outcome::Skipped(Skip::ContentChanged)
    } else if let Some((text, spans)) = links.with_dests(scan, &new) {
        return (Outcome::Rewritten(text), spans);
    } else {
        Outcome::Skipped(Skip::LinksWouldChange)
    };
    (outcome, links.spans.clone())
}
