mod environment;

use std::ops::Range;

use crate::alphabet::StyleKind;
use crate::classes::class_of;
use crate::fonts::{MathFont, MathFonts};
use crate::spacing::{Class, Size};
use crate::symbols::{
    lookup_accent, lookup_alphabet, lookup_big_op, lookup_named_function, lookup_sized_delimiter,
    lookup_symbol, primes,
};
use crate::text_runs::{TextRun, split_by_font};
use crate::{MathError, MathStyle};

pub const MAX_TEX_BYTES: usize = 16_384;
pub const MAX_NESTING_DEPTH: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MathNode {
    Row(Vec<MathNode>),
    Spliced(Vec<MathNode>),
    Atom {
        text: String,
        class: Class,
    },
    Fence {
        text: String,
        class: Class,
    },
    Function(String),
    Text(Vec<TextRun>),
    Styled {
        style: StyleKind,
        body: Box<MathNode>,
    },
    Space(Space),
    Style(Size),
    Frac {
        num: Box<MathNode>,
        den: Box<MathNode>,
    },
    Sqrt {
        index: Option<Box<MathNode>>,
        body: Box<MathNode>,
    },
    Script {
        base: Box<MathNode>,
        sub: Option<Box<MathNode>>,
        sup: Option<Box<MathNode>>,
    },
    BigOp {
        symbol: String,
        limits: bool,
        sub: Option<Box<MathNode>>,
        sup: Option<Box<MathNode>>,
    },
    Delimited {
        left: String,
        right: String,
        body: Box<MathNode>,
    },
    Accent {
        accent: AccentKind,
        body: Box<MathNode>,
    },
    Boxed(Box<MathNode>),
    Matrix {
        kind: MatrixKind,
        rows: Vec<Vec<MathNode>>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Space {
    Mu(i64),
    MuOutsideScripts(i64),
    Quads(u8),
    Word,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccentKind {
    Mark(char),
    WideMark(char),
    Overline,
    Underline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Align {
    Left,
    Center,
    Right,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatrixKind {
    Plain,
    Small,
    Array(Vec<Align>),
    Paren,
    Bracket,
    Brace,
    Bar,
    DoubleBar,
    Cases,
    Aligned,
}

impl MathNode {
    fn atom(text: &str) -> Self {
        let class = text.chars().next().map_or(Class::Ord, class_of);
        Self::Atom {
            text: text.to_owned(),
            class,
        }
    }

    fn group(mut items: Vec<Self>) -> Self {
        match items.as_slice() {
            [item] if item.stands_for_its_group() => items.remove(0),
            _ => Self::Row(items),
        }
    }

    fn stands_for_its_group(&self) -> bool {
        match self {
            Self::Atom { text, class } => *class == Class::Ord && text.chars().count() == 1,
            Self::Accent { accent, .. } => {
                matches!(accent, AccentKind::Mark(_) | AccentKind::WideMark(_))
            }
            Self::Styled { style, body } => style.joins_the_row() && body.stands_for_its_group(),
            _ => false,
        }
    }
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    display: bool,
    fonts: &'a MathFonts,
}

pub fn parse_tex(src: &str, style: MathStyle, fonts: &MathFonts) -> Result<MathNode, MathError> {
    parse_tex_with_depth(src, style, fonts, 0)
}

fn parse_tex_with_depth(
    src: &str,
    style: MathStyle,
    fonts: &MathFonts,
    initial_depth: usize,
) -> Result<MathNode, MathError> {
    if src.len() > MAX_TEX_BYTES {
        let mut end = MAX_TEX_BYTES.min(src.len());
        while end > 0 && !src.is_char_boundary(end) {
            end -= 1;
        }
        return Err(MathError {
            message: format!("TeX input exceeds {MAX_TEX_BYTES} byte limit"),
            span: 0..end,
        });
    }
    let mut parser = Parser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        depth: initial_depth,
        display: style == MathStyle::Display,
        fonts,
    };
    let nodes = parser.parse_sequence(StopCondition::Eof)?;
    Ok(MathNode::Row(nodes))
}

fn missing_glyph(font: MathFont, ch: char, start: usize) -> MathError {
    let name = match font {
        MathFont::Math => "math",
        MathFont::Text | MathFont::TextBold => "text",
    };
    MathError {
        message: format!("missing glyph in {name} font: '{ch}'"),
        span: start..start + ch.len_utf8(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StopCondition<'a> {
    Eof,
    CloseBrace,
    RightDelim,
    EndEnv(&'a str),
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b.is_ascii_whitespace() {
                self.pos += 1;
            } else if b == b'%' {
                while let Some(c) = self.peek() {
                    self.pos += 1;
                    if c == b'\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn enter_depth(&mut self, span: Range<usize>) -> Result<(), MathError> {
        self.depth += 1;
        if self.depth > MAX_NESTING_DEPTH {
            return Err(MathError {
                message: format!("nesting depth exceeds {MAX_NESTING_DEPTH}"),
                span,
            });
        }
        Ok(())
    }

    fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn eof_span(&self) -> Range<usize> {
        let start = self.src[..self.pos]
            .char_indices()
            .next_back()
            .map_or(self.pos, |(idx, _)| idx);
        start..self.pos
    }

    fn parse_sequence(&mut self, stop: StopCondition<'_>) -> Result<Vec<MathNode>, MathError> {
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            let Some(b) = self.peek() else {
                let span = self.eof_span();
                return match stop {
                    StopCondition::Eof => Ok(items),
                    StopCondition::CloseBrace => Err(MathError {
                        message: "unclosed '{'".to_owned(),
                        span,
                    }),
                    StopCondition::RightDelim => Err(MathError {
                        message: "missing \\right delimiter".to_owned(),
                        span,
                    }),
                    StopCondition::EndEnv(env) => Err(MathError {
                        message: format!("unclosed environment '\\begin{{{env}}}'"),
                        span,
                    }),
                };
            };

            if b == b'}' {
                if stop == StopCondition::CloseBrace {
                    self.pos += 1;
                    return Ok(items);
                }
                let start = self.pos;
                return Err(MathError {
                    message: "unmatched '}'".to_owned(),
                    span: start..start + 1,
                });
            }

            if b == b'\\' {
                if self.looking_at_command("right") {
                    if stop == StopCondition::RightDelim {
                        return Ok(items);
                    }
                    let start = self.pos;
                    return Err(MathError {
                        message: "unmatched \\right".to_owned(),
                        span: start..start + 6,
                    });
                }
                if self.looking_at_command("end") {
                    if let StopCondition::EndEnv(_) = stop {
                        return Ok(items);
                    }
                    let start = self.pos;
                    return Err(MathError {
                        message: "unmatched \\end".to_owned(),
                        span: start..start + 4,
                    });
                }
                if matches!(stop, StopCondition::EndEnv(_))
                    && self.bytes.get(self.pos + 1) == Some(&b'\\')
                {
                    return Ok(items);
                }
            }

            if b == b'&' && matches!(stop, StopCondition::EndEnv(_)) {
                return Ok(items);
            }

            let atom = self.parse_atom_with_scripts()?;
            items.push(atom);
        }
    }

    fn looking_at_command(&self, name: &str) -> bool {
        if self.bytes.get(self.pos) != Some(&b'\\') {
            return false;
        }
        let rest = &self.src[self.pos + 1..];
        if !rest.starts_with(name) {
            return false;
        }
        !matches!(rest.as_bytes().get(name.len()), Some(b) if b.is_ascii_alphabetic())
    }

    fn parse_atom_with_scripts(&mut self) -> Result<MathNode, MathError> {
        self.skip_ws();
        let base_start = self.pos;
        let mut base = self.parse_atom()?;
        let mut sub: Option<Box<MathNode>> = None;
        let mut sup: Option<Box<MathNode>> = None;

        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'_') => {
                    let op_start = self.pos;
                    self.pos += 1;
                    if sub.is_some() {
                        return Err(MathError {
                            message: "double subscript".to_owned(),
                            span: op_start..op_start + 1,
                        });
                    }
                    let arg = self.parse_required_arg(op_start..op_start + 1)?;
                    sub = Some(Box::new(arg));
                }
                Some(b'^') => {
                    let op_start = self.pos;
                    self.pos += 1;
                    if sup.is_some() {
                        return Err(MathError {
                            message: "double superscript".to_owned(),
                            span: op_start..op_start + 1,
                        });
                    }
                    let arg = self.parse_required_arg(op_start..op_start + 1)?;
                    sup = Some(Box::new(arg));
                }
                Some(b'\'') => {
                    let mut count = 0usize;
                    while self.peek() == Some(b'\'') {
                        self.pos += 1;
                        count += 1;
                    }
                    let prime_node = MathNode::atom(&primes(count));
                    sup = Some(match sup {
                        Some(existing) => Box::new(MathNode::Row(vec![*existing, prime_node])),
                        None => Box::new(prime_node),
                    });
                }
                _ => match &mut base {
                    MathNode::BigOp { limits, .. } if self.looking_at_command("limits") => {
                        self.pos += "\\limits".len();
                        *limits = true;
                    }
                    MathNode::BigOp { limits, .. } if self.looking_at_command("nolimits") => {
                        self.pos += "\\nolimits".len();
                        *limits = false;
                    }
                    _ => break,
                },
            }
        }

        if sub.is_none() && sup.is_none() {
            return Ok(base);
        }

        if let MathNode::BigOp {
            symbol,
            limits,
            sub: None,
            sup: None,
        } = base
        {
            return Ok(MathNode::BigOp {
                symbol,
                limits,
                sub,
                sup,
            });
        }

        let _ = base_start;
        Ok(MathNode::Script {
            base: Box::new(base),
            sub,
            sup,
        })
    }

    fn parse_required_arg(&mut self, err_span: Range<usize>) -> Result<MathNode, MathError> {
        self.skip_ws();
        if self.peek().is_none() || self.peek() == Some(b'}') {
            return Err(MathError {
                message: "missing required argument".to_owned(),
                span: err_span,
            });
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<MathNode, MathError> {
        self.skip_ws();
        let start = self.pos;
        let Some(b) = self.peek() else {
            return Err(MathError {
                message: "unexpected end of input".to_owned(),
                span: start..start,
            });
        };

        match b {
            b'{' => {
                self.enter_depth(start..start + 1)?;
                self.pos += 1;
                let items = self.parse_sequence(StopCondition::CloseBrace)?;
                self.exit_depth();
                Ok(MathNode::group(items))
            }
            b'~' => {
                self.pos += 1;
                Ok(MathNode::Space(Space::Word))
            }
            b'\\' => self.parse_command(),
            b'^' | b'_' => Err(MathError {
                message: format!("unexpected '{}' without base", b as char),
                span: start..start + 1,
            }),
            b'0'..=b'9' => {
                let mut end = start;
                while let Some(c) = self.bytes.get(end) {
                    if c.is_ascii_digit() || *c == b'.' {
                        end += 1;
                    } else {
                        break;
                    }
                }
                self.pos = end;
                Ok(MathNode::Atom {
                    text: self.src[start..end].to_owned(),
                    class: Class::Ord,
                })
            }
            b'a'..=b'z' | b'A'..=b'Z' => {
                self.pos += 1;
                Ok(MathNode::atom(&self.src[start..self.pos]))
            }
            b'+' | b'-' | b'=' | b'<' | b'>' | b':' | b';' | b',' | b'.' | b'!' | b'?' | b'/'
            | b'*' | b'|' | b'(' | b')' | b'[' | b']' => {
                self.pos += 1;
                let ch = match b {
                    b'-' => "\u{2212}",
                    b':' => "\u{2236}",
                    b'*' => "\u{2217}",
                    _ => &self.src[start..self.pos],
                };
                Ok(MathNode::atom(ch))
            }
            _ => {
                let ch = self.next_char_checked()?;
                Ok(MathNode::atom(&ch.to_string()))
            }
        }
    }

    fn next_char_checked(&mut self) -> Result<char, MathError> {
        let start = self.pos;
        let Some(ch) = self.src[start..].chars().next() else {
            return Err(MathError {
                message: "unexpected end of input".to_owned(),
                span: start..start,
            });
        };
        self.pos += ch.len_utf8();
        if !self.fonts.has_glyph(MathFont::Math, ch) {
            return Err(missing_glyph(MathFont::Math, ch, start));
        }
        Ok(ch)
    }

    fn parse_command(&mut self) -> Result<MathNode, MathError> {
        let start = self.pos;
        self.pos += 1;
        let Some(next) = self.peek() else {
            return Err(MathError {
                message: "dangling backslash".to_owned(),
                span: start..self.pos,
            });
        };

        if !next.is_ascii_alphabetic() {
            let Some(ch) = self.src[self.pos..].chars().next() else {
                return Err(MathError {
                    message: "dangling backslash".to_owned(),
                    span: start..self.pos,
                });
            };
            self.pos += ch.len_utf8();
            return match ch {
                ',' => Ok(MathNode::Space(Space::Mu(3))),
                ':' => Ok(MathNode::Space(Space::Mu(4))),
                ';' => Ok(MathNode::Space(Space::Mu(5))),
                '!' => Ok(MathNode::Space(Space::Mu(-3))),
                ' ' => Ok(MathNode::Space(Space::Word)),
                '{' | '}' | '%' | '$' | '&' | '#' | '_' => Ok(MathNode::atom(&ch.to_string())),
                '|' => Ok(MathNode::atom("\u{2016}")),
                '\\' => Ok(MathNode::Space(Space::Quads(1))),
                _ => Err(MathError {
                    message: format!("unknown command: \\{ch}"),
                    span: start..self.pos,
                }),
            };
        }

        let name_start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_alphabetic() {
                self.pos += 1;
            } else {
                break;
            }
        }
        let cmd = &self.src[name_start..self.pos];
        let cmd_span = start..self.pos;

        match cmd {
            "newcommand" | "renewcommand" | "def" | "gdef" | "edef" | "xdef" | "color"
            | "textcolor" | "colorbox" => Err(MathError {
                message: format!("unsupported command in MVP: \\{cmd}"),
                span: cmd_span,
            }),
            "frac" | "dfrac" | "tfrac" => {
                self.enter_depth(cmd_span.clone())?;
                let num = self.parse_required_arg(cmd_span.clone())?;
                let den = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Frac {
                    num: Box::new(num),
                    den: Box::new(den),
                })
            }
            "sqrt" => {
                self.enter_depth(cmd_span.clone())?;
                self.skip_ws();
                let index = if self.peek() == Some(b'[') {
                    let open_bracket = self.pos;
                    self.pos += 1;
                    let idx_start = self.pos;
                    let mut brace_depth = 0usize;
                    let mut bracket_depth = 0usize;
                    let mut found_end = None;
                    while self.pos < self.bytes.len() {
                        match self.bytes[self.pos] {
                            b'{' => brace_depth += 1,
                            b'}' => brace_depth = brace_depth.saturating_sub(1),
                            b'[' if brace_depth == 0 => bracket_depth += 1,
                            b']' if brace_depth == 0 => {
                                if bracket_depth == 0 {
                                    found_end = Some(self.pos);
                                    self.pos += 1;
                                    break;
                                }
                                bracket_depth -= 1;
                            }
                            _ => {}
                        }
                        self.pos += 1;
                    }
                    let Some(idx_end) = found_end else {
                        self.exit_depth();
                        return Err(MathError {
                            message: "unclosed '[' in \\sqrt".to_owned(),
                            span: open_bracket..self.pos,
                        });
                    };
                    let sub = parse_tex_with_depth(
                        &self.src[idx_start..idx_end],
                        MathStyle::Inline,
                        self.fonts,
                        self.depth,
                    )
                    .map_err(|err| MathError {
                        message: err.message,
                        span: err.span.start + idx_start..err.span.end + idx_start,
                    })?;
                    Some(Box::new(sub))
                } else {
                    None
                };
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Sqrt {
                    index,
                    body: Box::new(body),
                })
            }
            "operatorname" => {
                let runs = self.parse_text_runs(cmd_span, MathFont::Math)?;
                Ok(MathNode::Function(
                    runs.into_iter().map(|run| run.text).collect(),
                ))
            }
            "text" | "textrm" => Ok(MathNode::Text(
                self.parse_text_runs(cmd_span, MathFont::Text)?,
            )),
            "textbf" => Ok(MathNode::Text(
                self.parse_text_runs(cmd_span, MathFont::TextBold)?,
            )),
            "boxed" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Boxed(Box::new(body)))
            }
            "left" => {
                self.enter_depth(cmd_span.clone())?;
                let left = self.parse_delimiter(cmd_span.clone())?;
                let items = self.parse_sequence(StopCondition::RightDelim)?;
                if !self.looking_at_command("right") {
                    return Err(MathError {
                        message: "missing \\right delimiter".to_owned(),
                        span: cmd_span,
                    });
                }
                let right_start = self.pos;
                self.pos += 6;
                let right = self.parse_delimiter(right_start..self.pos)?;
                self.exit_depth();
                Ok(MathNode::Delimited {
                    left,
                    right,
                    body: Box::new(MathNode::Row(items)),
                })
            }
            "begin" => self.parse_environment(cmd_span),
            "quad" => Ok(MathNode::Space(Space::Quads(1))),
            "qquad" => Ok(MathNode::Space(Space::Quads(2))),
            "displaystyle" => Ok(MathNode::Style(Size::Display)),
            "textstyle" => Ok(MathNode::Style(Size::Text)),
            "scriptstyle" => Ok(MathNode::Style(Size::Script)),
            "limits" | "nolimits" => Ok(MathNode::Spliced(Vec::new())),
            "colon" => Ok(MathNode::Spliced(vec![
                MathNode::Space(Space::Mu(2)),
                MathNode::Fence {
                    text: String::new(),
                    class: Class::Punct,
                },
                MathNode::Space(Space::MuOutsideScripts(-3)),
                MathNode::Atom {
                    text: "\u{2236}".to_owned(),
                    class: Class::Ord,
                },
                MathNode::Space(Space::Mu(6)),
            ])),
            "implies" | "iff" => Ok(MathNode::Spliced(vec![
                MathNode::Space(Space::Mu(5)),
                MathNode::atom(if cmd == "iff" { "\u{27FA}" } else { "\u{27F9}" }),
                MathNode::Space(Space::Mu(5)),
            ])),
            "mod" => Ok(MathNode::Spliced(vec![
                MathNode::Space(Space::Mu(if self.display { 18 } else { 12 })),
                MathNode::Row(vec![MathNode::Function(cmd.to_owned())]),
                MathNode::Space(Space::Mu(6)),
            ])),
            _ => {
                if let Some(class) = lookup_sized_delimiter(cmd) {
                    let after_command = self.pos;
                    let Ok(text) = self.parse_delimiter(cmd_span) else {
                        self.pos = after_command;
                        return Ok(MathNode::Spliced(Vec::new()));
                    };
                    return Ok(MathNode::Fence { text, class });
                }
                if let Some(style) = lookup_alphabet(cmd) {
                    self.enter_depth(cmd_span.clone())?;
                    let body = self.parse_required_arg(cmd_span)?;
                    self.exit_depth();
                    return Ok(MathNode::Styled {
                        style,
                        body: Box::new(body),
                    });
                }
                if let Some(accent) = lookup_accent(cmd) {
                    return self.parse_accent(accent, cmd_span);
                }
                if let Some((sym, limits)) = lookup_big_op(cmd) {
                    return Ok(MathNode::BigOp {
                        symbol: sym.to_owned(),
                        limits: limits && self.display,
                        sub: None,
                        sup: None,
                    });
                }
                if let Some(op_name) = lookup_named_function(cmd) {
                    return Ok(MathNode::Function(op_name.to_owned()));
                }
                if let Some(sym) = lookup_symbol(cmd) {
                    return Ok(MathNode::atom(sym));
                }
                Err(MathError {
                    message: format!("unknown command: \\{cmd}"),
                    span: cmd_span,
                })
            }
        }
    }

    fn parse_accent(
        &mut self,
        accent: AccentKind,
        cmd_span: Range<usize>,
    ) -> Result<MathNode, MathError> {
        self.enter_depth(cmd_span.clone())?;
        let body = self.parse_required_arg(cmd_span)?;
        self.exit_depth();
        Ok(MathNode::Accent {
            accent,
            body: Box::new(body),
        })
    }

    fn parse_text_runs(
        &mut self,
        err_span: Range<usize>,
        font: MathFont,
    ) -> Result<Vec<TextRun>, MathError> {
        let range = self.parse_raw_group(err_span)?;
        let text =
            self.src[range.clone()].replace(|ch: char| ch.is_ascii_whitespace() || ch == '~', " ");
        split_by_font(&text, font, self.fonts)
            .map_err(|missing| missing_glyph(font, missing.ch, range.start + missing.at))
    }

    fn parse_raw_group(&mut self, err_span: Range<usize>) -> Result<Range<usize>, MathError> {
        self.skip_ws();
        if self.peek() != Some(b'{') {
            return Err(MathError {
                message: "expected '{' for text argument".to_owned(),
                span: err_span,
            });
        }
        let open_pos = self.pos;
        self.pos += 1;
        let mut depth = 1usize;
        while let Some(byte) = self.peek() {
            self.pos += 1;
            match byte {
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return Ok(open_pos + 1..self.pos - 1);
            }
        }
        Err(MathError {
            message: "unclosed '{' in text argument".to_owned(),
            span: open_pos..self.pos,
        })
    }
}
