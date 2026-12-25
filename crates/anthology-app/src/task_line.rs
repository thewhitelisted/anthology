#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Block {
    Prose,
    Verbatim,
    Heading,
    Rule,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Line {
    pub text: Vec<u8>,
    pub block: Block,
    pub quote_len: usize,
    pub quote_outer_len: usize,
    pub parent_indent: Option<Vec<u8>>,
    pub parsed_item: bool,
}

impl Line {
    fn quote(&self) -> &[u8] {
        &self.text[..self.quote_len.min(self.text.len())]
    }

    fn content(&self) -> &[u8] {
        &self.text[self.quote_len.min(self.text.len())..]
    }
}

pub trait Reader {
    fn read(&mut self, doc: &[Vec<u8>], line: usize) -> Line;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Task,
    Bullet,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Toggled {
    pub texts: Vec<Vec<u8>>,
    pub undo_steps: usize,
    pub caret: (usize, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Continued {
    pub lines: Vec<Vec<u8>>,
    pub caret_line: usize,
    pub caret_col: usize,
}

const SPACE: u8 = b' ';
const DASH: u8 = b'-';
const OPEN_BOX: &[u8] = b"[ ]";
const QUOTE_MARK: u8 = b'>';

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape<'a> {
    Blank,
    Numbered {
        indent: &'a [u8],
    },
    Plain {
        indent: &'a [u8],
        body: &'a [u8],
    },
    Bullet {
        indent: &'a [u8],
        marker: u8,
        body: &'a [u8],
    },
    Task {
        indent: &'a [u8],
        marker: u8,
        body: &'a [u8],
    },
}

impl<'a> Shape<'a> {
    fn kind(self) -> Option<Kind> {
        match self {
            Shape::Task { .. } => Some(Kind::Task),
            Shape::Bullet { .. } => Some(Kind::Bullet),
            _ => None,
        }
    }

    fn body_len(self, rest_len: usize) -> usize {
        match self {
            Shape::Blank => 0,
            Shape::Numbered { .. } => rest_len,
            Shape::Plain { body, .. } | Shape::Bullet { body, .. } | Shape::Task { body, .. } => {
                body.len()
            }
        }
    }

    fn is_eligible(self) -> bool {
        matches!(
            self,
            Shape::Plain { .. } | Shape::Bullet { .. } | Shape::Task { .. }
        )
    }

    fn lacks(self, kind: Kind) -> bool {
        self.kind() != Some(kind)
    }
}

fn is_ws(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

fn at_break(bytes: &[u8]) -> bool {
    bytes.first().is_none_or(|&b| is_ws(b))
}

fn ws_len(bytes: &[u8]) -> usize {
    bytes.iter().take_while(|&&b| is_ws(b)).count()
}

fn is_box(bytes: &[u8]) -> bool {
    matches!(bytes, b"[ ]" | b"[x]" | b"[X]" | b"[-]")
}

fn is_numbered(rest: &[u8]) -> bool {
    let digits = rest.iter().take_while(|b| b.is_ascii_digit()).count();
    match rest.get(digits) {
        Some(&d) => {
            (1..=9).contains(&digits) && (d == b'.' || d == b')') && at_break(&rest[digits + 1..])
        }
        None => false,
    }
}

struct Classified<'a> {
    shape: Shape<'a>,
    body_len: usize,
}

fn classify(text: &[u8]) -> Classified<'_> {
    let (indent, rest) = text.split_at(ws_len(text));
    let shape = match rest.split_first() {
        None => Shape::Blank,
        Some((&marker, after_marker))
            if matches!(marker, b'-' | b'*' | b'+') && at_break(after_marker) =>
        {
            let after_sep = &after_marker[ws_len(after_marker)..];
            let (candidate, after_box) = after_sep.split_at(after_sep.len().min(3));
            if is_box(candidate) && at_break(after_box) {
                Shape::Task {
                    indent,
                    marker,
                    body: &after_box[ws_len(after_box)..],
                }
            } else {
                Shape::Bullet {
                    indent,
                    marker,
                    body: after_sep,
                }
            }
        }
        Some(_) if is_numbered(rest) => Shape::Numbered { indent },
        Some(_) => Shape::Plain { indent, body: rest },
    };
    Classified {
        shape,
        body_len: shape.body_len(rest.len()),
    }
}

fn effective_shape(line: &Line) -> Option<Shape<'_>> {
    if line.block != Block::Prose {
        return None;
    }
    let shape = classify(line.content()).shape;
    if shape.kind().is_some() && !line.parsed_item {
        return None;
    }
    shape.is_eligible().then_some(shape)
}

pub fn list_kind(line: &Line) -> Option<Kind> {
    effective_shape(line).and_then(Shape::kind)
}

fn concat(parts: &[&[u8]]) -> Vec<u8> {
    parts.concat()
}

fn set_kind(kind: Kind, text: &[u8], shape: Shape<'_>) -> Vec<u8> {
    match (shape, kind) {
        (Shape::Plain { indent, body }, Kind::Task) => {
            concat(&[indent, &[DASH, SPACE], OPEN_BOX, &[SPACE], body])
        }
        (Shape::Plain { indent, body }, Kind::Bullet) => concat(&[indent, &[DASH, SPACE], body]),
        (
            Shape::Bullet {
                indent,
                marker,
                body,
            },
            Kind::Task,
        ) => concat(&[indent, &[marker, SPACE], OPEN_BOX, &[SPACE], body]),
        (
            Shape::Task {
                indent,
                marker,
                body,
            },
            Kind::Bullet,
        ) => concat(&[indent, &[marker, SPACE], body]),
        _ => text.to_vec(),
    }
}

fn strip(text: &[u8], shape: Shape<'_>) -> Vec<u8> {
    match shape {
        Shape::Bullet { indent, body, .. } | Shape::Task { indent, body, .. } => {
            concat(&[indent, body])
        }
        _ => text.to_vec(),
    }
}

pub fn line_at(reader: &mut impl Reader, doc: &[Vec<u8>], i: usize) -> Line {
    let mut line = reader.read(doc, i);
    line.text = doc.get(i).cloned().unwrap_or_default();
    line
}

fn with_line(doc: &[Vec<u8>], i: usize, text: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = doc.to_vec();
    out[i] = text;
    out
}

pub fn convert_at(
    reader: &mut impl Reader,
    kind: Kind,
    doc: &[Vec<u8>],
    i: usize,
) -> Option<Vec<u8>> {
    if i >= doc.len() {
        return None;
    }
    let line = line_at(reader, doc, i);
    let shape = effective_shape(&line).filter(|shape| shape.lacks(kind))?;
    let candidate = concat(&[line.quote(), &set_kind(kind, line.content(), shape)]);
    let after = line_at(reader, &with_line(doc, i, candidate.clone()), i);
    let accepted =
        after.parsed_item && after.block == Block::Prose && after.quote_len == line.quote_len;
    accepted.then_some(candidate)
}

fn strip_at(reader: &mut impl Reader, kind: Kind, doc: &[Vec<u8>], i: usize) -> Vec<u8> {
    let line = line_at(reader, doc, i);
    match effective_shape(&line) {
        Some(shape) if !shape.lacks(kind) => concat(&[line.quote(), &strip(line.content(), shape)]),
        _ => line.text,
    }
}

fn caret_after(line: &Line, new: &[u8], col: usize) -> usize {
    if new == line.text.as_slice() {
        return col;
    }
    let body = classify(line.content()).body_len;
    let old_start = line.text.len().saturating_sub(body);
    let new_start = new.len().saturating_sub(body);
    if old_start <= col {
        col - old_start + new_start
    } else {
        new_start
    }
}

pub fn toggle(
    reader: &mut impl Reader,
    kind: Kind,
    doc: &[Vec<u8>],
    lo: usize,
    hi: usize,
    caret: (usize, usize),
) -> Toggled {
    let in_span = |i: usize| lo <= i && i <= hi;
    let set_all = (0..doc.len()).any(|i| in_span(i) && convert_at(reader, kind, doc, i).is_some());
    let texts: Vec<Vec<u8>> = if set_all {
        let mut working = doc.to_vec();
        for i in (0..doc.len()).filter(|&i| in_span(i)) {
            if let Some(converted) = convert_at(reader, kind, &working, i) {
                working[i] = converted;
            }
        }
        working
    } else {
        (0..doc.len())
            .map(|i| {
                if in_span(i) {
                    strip_at(reader, kind, doc, i)
                } else {
                    doc[i].clone()
                }
            })
            .collect()
    };
    let col = match texts.get(caret.0) {
        Some(new) if caret.0 < doc.len() => {
            let judged = if set_all {
                [&texts[..caret.0], &doc[caret.0..]].concat()
            } else {
                doc.to_vec()
            };
            caret_after(&line_at(reader, &judged, caret.0), new, caret.1)
        }
        _ => caret.1,
    };
    Toggled {
        undo_steps: usize::from(texts.as_slice() != doc),
        texts,
        caret: (caret.0, col),
    }
}

fn split(lines: Vec<Vec<u8>>, caret_col: usize) -> Continued {
    Continued {
        lines,
        caret_line: 1,
        caret_col,
    }
}

fn joined(line: Vec<u8>) -> Continued {
    let caret_col = line.len();
    Continued {
        lines: vec![line],
        caret_line: 0,
        caret_col,
    }
}

fn text_line(line: &Line, caret: usize, is_blank: bool) -> Continued {
    let text = line.text.as_slice();
    let cut = caret.min(text.len());
    let (before, after) = text.split_at(cut);
    if line.quote_len > 0 && !is_blank {
        let typed = &before[line.quote_len.min(cut)..];
        if typed.iter().all(|&b| is_ws(b)) {
            return split(vec![line.quote().to_vec(), text.to_vec()], caret);
        }
        let moved = &after[ws_len(after)..];
        return split(
            vec![before.to_vec(), concat(&[line.quote(), moved])],
            line.quote().len(),
        );
    }
    split(vec![before.to_vec(), after.to_vec()], 0)
}

pub fn continue_line(line: &Line, caret: usize) -> Continued {
    let text = line.text.as_slice();
    let cut = caret.min(text.len());
    let (before, after) = text.split_at(cut);
    let quote = line.quote();
    let content = line.content();
    let classified = classify(content);
    let is_blank = classified.shape == Shape::Blank;

    if caret < line.quote_len {
        let blank_prose = line.block == Block::Prose && is_blank;
        let outside = !before.contains(&QUOTE_MARK);
        let above = if blank_prose || outside {
            Vec::new()
        } else {
            quote.to_vec()
        };
        return split(vec![above, text.to_vec()], caret);
    }
    if line.block != Block::Prose {
        if line.quote_len > 0 {
            return split(vec![before.to_vec(), concat(&[quote, after])], quote.len());
        }
        return split(vec![before.to_vec(), after.to_vec()], 0);
    }
    if line.quote_len > 0 && is_blank {
        return joined(text[..line.quote_outer_len.min(text.len())].to_vec());
    }
    let (indent, prefix) = match classified.shape {
        Shape::Task { indent, marker, .. } if line.parsed_item => (
            indent,
            concat(&[indent, &[marker, SPACE], OPEN_BOX, &[SPACE]]),
        ),
        Shape::Bullet { indent, marker, .. } if line.parsed_item => {
            (indent, concat(&[indent, &[marker, SPACE]]))
        }
        _ => return text_line(line, caret, is_blank),
    };
    let body_start = text.len() - classified.body_len;
    if caret < body_start {
        return split(vec![quote.to_vec(), text.to_vec()], caret);
    }
    if classified.body_len == 0 {
        return match &line.parent_indent {
            None => joined(quote.to_vec()),
            Some(parent) => joined(concat(&[quote, parent, &content[indent.len()..]])),
        };
    }
    let moved = &after[ws_len(after)..];
    let full = concat(&[quote, &prefix]);
    let full_len = full.len();
    split(vec![before.to_vec(), concat(&[&full, moved])], full_len)
}
