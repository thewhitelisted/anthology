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
}

impl Line {
    fn quote(&self) -> &[u8] {
        &self.text[..self.quote_len.min(self.text.len())]
    }

    fn content(&self) -> &[u8] {
        &self.text[self.quote_len.min(self.text.len())..]
    }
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

fn rewrite(kind: Kind, set_all: bool, line: &Line) -> Vec<u8> {
    let Some(shape) = effective_shape(line) else {
        return line.text.clone();
    };
    let content = line.content();
    let out = if !set_all {
        strip(content, shape)
    } else if shape.lacks(kind) {
        set_kind(kind, content, shape)
    } else {
        content.to_vec()
    };
    concat(&[line.quote(), &out])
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

pub fn toggle(kind: Kind, lines: &[Line], lo: usize, hi: usize, caret: (usize, usize)) -> Toggled {
    let in_span = |i: usize| lo <= i && i <= hi;
    let set_all = lines.iter().enumerate().any(|(i, line)| {
        in_span(i) && effective_shape(line).is_some_and(|shape| shape.lacks(kind))
    });
    let texts: Vec<Vec<u8>> = lines
        .iter()
        .enumerate()
        .map(|(i, line)| {
            if in_span(i) {
                rewrite(kind, set_all, line)
            } else {
                line.text.clone()
            }
        })
        .collect();
    let col = match (lines.get(caret.0), texts.get(caret.0)) {
        (Some(line), Some(new)) => caret_after(line, new, caret.1),
        _ => caret.1,
    };
    let unchanged = texts.iter().zip(lines).all(|(t, l)| *t == l.text);
    Toggled {
        undo_steps: usize::from(!unchanged),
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

pub fn continue_line(line: &Line, caret: usize) -> Continued {
    let text = line.text.as_slice();
    let cut = caret.min(text.len());
    let (before, after) = text.split_at(cut);
    let moved = &after[ws_len(after)..];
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
        Shape::Task { indent, marker, .. } => (
            indent,
            concat(&[indent, &[marker, SPACE], OPEN_BOX, &[SPACE]]),
        ),
        Shape::Bullet { indent, marker, .. } => (indent, concat(&[indent, &[marker, SPACE]])),
        _ if line.quote_len > 0 && !is_blank => {
            return split(vec![before.to_vec(), concat(&[quote, moved])], quote.len());
        }
        _ => return split(vec![before.to_vec(), after.to_vec()], 0),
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
    let full = concat(&[quote, &prefix]);
    let full_len = full.len();
    split(vec![before.to_vec(), concat(&[&full, moved])], full_len)
}
