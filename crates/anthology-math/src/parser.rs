use std::ops::Range;

use crate::{MathError, MathStyle};

pub const MAX_TEX_BYTES: usize = 16_384;
pub const MAX_NESTING_DEPTH: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MathNode {
    Row(Vec<MathNode>),
    Ident(String),
    Number(String),
    Operator(String),
    Symbol(String),
    Text {
        text: String,
        bold: bool,
    },
    Styled {
        style: StyleKind,
        body: Box<MathNode>,
    },
    Space(SpaceKind),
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
pub enum StyleKind {
    Roman,
    Bold,
    Italic,
    Blackboard,
    Calligraphic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpaceKind {
    NegThin,
    Thin,
    Medium,
    Thick,
    Quad,
    QQuad,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccentKind {
    Hat,
    Bar,
    Tilde,
    Vec,
    Dot,
    DDot,
    Overline,
    Underline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatrixKind {
    Plain,
    Paren,
    Bracket,
    Brace,
    Bar,
    DoubleBar,
    Cases,
    Aligned,
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    display: bool,
}

pub fn parse_tex(src: &str, style: MathStyle) -> Result<MathNode, MathError> {
    parse_tex_with_depth(src, style, 0)
}

fn parse_tex_with_depth(
    src: &str,
    style: MathStyle,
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
    };
    let nodes = parser.parse_sequence(StopCondition::Eof)?;
    Ok(MathNode::Row(nodes))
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
        let base = self.parse_atom()?;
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
                    let primes = "\u{2032}".repeat(count);
                    let prime_node = MathNode::Symbol(primes);
                    sup = Some(match sup {
                        Some(existing) => Box::new(MathNode::Row(vec![*existing, prime_node])),
                        None => Box::new(prime_node),
                    });
                }
                _ => break,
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
                Ok(MathNode::Row(items))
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
                Ok(MathNode::Number(self.src[start..end].to_owned()))
            }
            b'a'..=b'z' | b'A'..=b'Z' => {
                self.pos += 1;
                Ok(MathNode::Ident(self.src[start..self.pos].to_owned()))
            }
            b'+' | b'-' | b'=' | b'<' | b'>' | b':' | b';' | b',' | b'.' | b'!' | b'?' | b'/'
            | b'*' | b'|' | b'(' | b')' | b'[' | b']' => {
                self.pos += 1;
                let ch = match b {
                    b'-' => "\u{2212}",
                    _ => &self.src[start..self.pos],
                };
                Ok(MathNode::Operator(ch.to_owned()))
            }
            _ => {
                let ch = self.next_char_checked()?;
                Ok(MathNode::Symbol(ch.to_string()))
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
        if !is_supported_math_char(ch) {
            return Err(MathError {
                message: format!("missing glyph in math font: '{ch}'"),
                span: start..self.pos,
            });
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
                ',' => Ok(MathNode::Space(SpaceKind::Thin)),
                ':' => Ok(MathNode::Space(SpaceKind::Medium)),
                ';' => Ok(MathNode::Space(SpaceKind::Thick)),
                '!' => Ok(MathNode::Space(SpaceKind::NegThin)),
                ' ' => Ok(MathNode::Space(SpaceKind::Medium)),
                '{' | '}' | '%' | '$' | '&' | '#' | '_' => Ok(MathNode::Symbol(ch.to_string())),
                '|' => Ok(MathNode::Symbol("\u{2016}".to_owned())),
                '\\' => Ok(MathNode::Space(SpaceKind::Quad)),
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
            "text" | "textrm" | "textbf" | "operatorname" => {
                let text = self.parse_raw_text_group(cmd_span)?;
                Ok(MathNode::Text {
                    text,
                    bold: cmd == "textbf",
                })
            }
            "mathrm" | "mathsf" | "mathtt" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Styled {
                    style: StyleKind::Roman,
                    body: Box::new(body),
                })
            }
            "mathbf" | "boldsymbol" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Styled {
                    style: StyleKind::Bold,
                    body: Box::new(body),
                })
            }
            "mathit" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Styled {
                    style: StyleKind::Italic,
                    body: Box::new(body),
                })
            }
            "mathbb" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Styled {
                    style: StyleKind::Blackboard,
                    body: Box::new(body),
                })
            }
            "mathcal" | "mathscr" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Styled {
                    style: StyleKind::Calligraphic,
                    body: Box::new(body),
                })
            }
            "boxed" => {
                self.enter_depth(cmd_span.clone())?;
                let body = self.parse_required_arg(cmd_span)?;
                self.exit_depth();
                Ok(MathNode::Boxed(Box::new(body)))
            }
            "hat" | "widehat" => self.parse_accent(AccentKind::Hat, cmd_span),
            "bar" => self.parse_accent(AccentKind::Bar, cmd_span),
            "tilde" | "widetilde" => self.parse_accent(AccentKind::Tilde, cmd_span),
            "vec" => self.parse_accent(AccentKind::Vec, cmd_span),
            "dot" => self.parse_accent(AccentKind::Dot, cmd_span),
            "ddot" => self.parse_accent(AccentKind::DDot, cmd_span),
            "overline" => self.parse_accent(AccentKind::Overline, cmd_span),
            "underline" => self.parse_accent(AccentKind::Underline, cmd_span),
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
            "quad" => Ok(MathNode::Space(SpaceKind::Quad)),
            "qquad" => Ok(MathNode::Space(SpaceKind::QQuad)),
            "displaystyle" | "textstyle" | "scriptstyle" | "limits" | "nolimits" | "big"
            | "Big" | "bigg" | "Bigg" | "bigl" | "bigr" | "Bigl" | "Bigr" => {
                Ok(MathNode::Row(Vec::new()))
            }
            _ => {
                if let Some((sym, limits)) = lookup_big_op(cmd) {
                    return Ok(MathNode::BigOp {
                        symbol: sym.to_owned(),
                        limits: limits && self.display,
                        sub: None,
                        sup: None,
                    });
                }
                if let Some(op_name) = lookup_named_function(cmd) {
                    return Ok(MathNode::Text {
                        text: op_name.to_owned(),
                        bold: false,
                    });
                }
                if let Some(sym) = lookup_symbol(cmd) {
                    return Ok(MathNode::Symbol(sym.to_owned()));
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

    fn parse_raw_text_group(&mut self, err_span: Range<usize>) -> Result<String, MathError> {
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
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let ch_start = self.pos;
            let Some(ch) = self.src[ch_start..].chars().next() else {
                break;
            };
            self.pos += ch.len_utf8();
            match ch {
                '{' => {
                    depth += 1;
                    out.push(ch);
                }
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(out);
                    }
                    out.push(ch);
                }
                _ => {
                    if !is_supported_math_char(ch) {
                        return Err(MathError {
                            message: format!("missing glyph in math font: '{ch}'"),
                            span: ch_start..self.pos,
                        });
                    }
                    out.push(ch);
                }
            }
        }
        Err(MathError {
            message: "unclosed '{' in text argument".to_owned(),
            span: open_pos..self.pos,
        })
    }

    fn parse_delimiter(&mut self, err_span: Range<usize>) -> Result<String, MathError> {
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(MathError {
                message: "expected delimiter".to_owned(),
                span: err_span,
            });
        };
        match b {
            b'.' => {
                self.pos += 1;
                Ok(String::new())
            }
            b'(' | b')' | b'[' | b']' | b'|' | b'/' => {
                self.pos += 1;
                Ok((b as char).to_string())
            }
            b'\\' => {
                let start = self.pos;
                self.pos += 1;
                match self.peek() {
                    Some(b'{') => {
                        self.pos += 1;
                        Ok("{".to_owned())
                    }
                    Some(b'}') => {
                        self.pos += 1;
                        Ok("}".to_owned())
                    }
                    Some(b'|') => {
                        self.pos += 1;
                        Ok("\u{2016}".to_owned())
                    }
                    Some(c) if c.is_ascii_alphabetic() => {
                        let name_start = self.pos;
                        while self.peek().is_some_and(|ch| ch.is_ascii_alphabetic()) {
                            self.pos += 1;
                        }
                        let name = &self.src[name_start..self.pos];
                        match name {
                            "langle" => Ok("\u{27E8}".to_owned()),
                            "rangle" => Ok("\u{27E9}".to_owned()),
                            "lfloor" => Ok("\u{230A}".to_owned()),
                            "rfloor" => Ok("\u{230B}".to_owned()),
                            "lceil" => Ok("\u{2308}".to_owned()),
                            "rceil" => Ok("\u{2309}".to_owned()),
                            "vert" => Ok("|".to_owned()),
                            "Vert" => Ok("\u{2016}".to_owned()),
                            _ => Err(MathError {
                                message: format!("invalid delimiter: \\{name}"),
                                span: start..self.pos,
                            }),
                        }
                    }
                    _ => Err(MathError {
                        message: "invalid delimiter".to_owned(),
                        span: start..self.pos,
                    }),
                }
            }
            _ => {
                let start = self.pos;
                let ch = self.src[start..].chars().next().unwrap_or('\u{FFFD}');
                let end = start + ch.len_utf8();
                Err(MathError {
                    message: format!("invalid delimiter: '{ch}'"),
                    span: start..end,
                })
            }
        }
    }

    fn parse_environment(&mut self, begin_span: Range<usize>) -> Result<MathNode, MathError> {
        self.enter_depth(begin_span.clone())?;
        let env_name = self.parse_raw_text_group(begin_span.clone())?;
        let kind = match env_name.as_str() {
            "matrix" | "smallmatrix" | "array" => MatrixKind::Plain,
            "pmatrix" => MatrixKind::Paren,
            "bmatrix" => MatrixKind::Bracket,
            "Bmatrix" => MatrixKind::Brace,
            "vmatrix" => MatrixKind::Bar,
            "Vmatrix" => MatrixKind::DoubleBar,
            "cases" => MatrixKind::Cases,
            "aligned" | "align" | "align*" | "gathered" | "split" => MatrixKind::Aligned,
            _ => {
                self.exit_depth();
                return Err(MathError {
                    message: format!("unknown environment: {env_name}"),
                    span: begin_span,
                });
            }
        };

        if env_name == "array" {
            self.skip_ws();
            if self.peek() == Some(b'{') {
                let _ = self.parse_raw_text_group(begin_span.clone())?;
            }
        }

        let mut rows: Vec<Vec<MathNode>> = Vec::new();
        let mut current_row: Vec<MathNode> = Vec::new();

        loop {
            let cell_items = self.parse_sequence(StopCondition::EndEnv(&env_name))?;
            current_row.push(MathNode::Row(cell_items));
            self.skip_ws();
            if self.peek() == Some(b'&') {
                self.pos += 1;
                continue;
            }
            if self.bytes.get(self.pos) == Some(&b'\\')
                && self.bytes.get(self.pos + 1) == Some(&b'\\')
            {
                self.pos += 2;
                rows.push(current_row);
                current_row = Vec::new();
                continue;
            }
            if self.looking_at_command("end") {
                let end_start = self.pos;
                self.pos += 4;
                let end_name = self.parse_raw_text_group(end_start..self.pos)?;
                if end_name != env_name {
                    self.exit_depth();
                    return Err(MathError {
                        message: format!(
                            "mismatched environment: expected \\end{{{env_name}}}, found \\end{{{end_name}}}"
                        ),
                        span: end_start..self.pos,
                    });
                }
                rows.push(current_row);
                break;
            }
            self.exit_depth();
            return Err(MathError {
                message: format!("unclosed environment '\\begin{{{env_name}}}'"),
                span: begin_span,
            });
        }

        self.exit_depth();
        Ok(MathNode::Matrix { kind, rows })
    }
}

fn is_supported_math_char(ch: char) -> bool {
    let cp = ch as u32;
    if ch.is_ascii() {
        return true;
    }
    matches!(
        cp,
        0x00A0..=0x024F
            | 0x0370..=0x03FF
            | 0x2000..=0x206F
            | 0x2070..=0x209F
            | 0x2100..=0x214F
            | 0x2190..=0x21FF
            | 0x2200..=0x22FF
            | 0x2300..=0x23FF
            | 0x25A0..=0x25FF
            | 0x27C0..=0x27EF
            | 0x27F0..=0x27FF
            | 0x2900..=0x297F
            | 0x2980..=0x29FF
            | 0x2A00..=0x2AFF
            | 0x1D400..=0x1D7FF
    )
}

fn lookup_big_op(cmd: &str) -> Option<(&'static str, bool)> {
    match cmd {
        "sum" => Some(("\u{2211}", true)),
        "prod" => Some(("\u{220F}", true)),
        "coprod" => Some(("\u{2210}", true)),
        "int" => Some(("\u{222B}", false)),
        "iint" => Some(("\u{222C}", false)),
        "iiint" => Some(("\u{222D}", false)),
        "oint" => Some(("\u{222E}", false)),
        "bigcup" => Some(("\u{22C3}", true)),
        "bigcap" => Some(("\u{22C2}", true)),
        "bigoplus" => Some(("\u{2A01}", true)),
        "bigotimes" => Some(("\u{2A02}", true)),
        "bigvee" => Some(("\u{22C1}", true)),
        "bigwedge" => Some(("\u{22C0}", true)),
        "lim" => Some(("lim", true)),
        "limsup" => Some(("lim sup", true)),
        "liminf" => Some(("lim inf", true)),
        "sup" => Some(("sup", true)),
        "inf" => Some(("inf", true)),
        "max" => Some(("max", true)),
        "min" => Some(("min", true)),
        _ => None,
    }
}

fn lookup_named_function(cmd: &str) -> Option<&str> {
    match cmd {
        "sin" | "cos" | "tan" | "cot" | "sec" | "csc" | "arcsin" | "arccos" | "arctan" | "sinh"
        | "cosh" | "tanh" | "coth" | "log" | "ln" | "exp" | "det" | "dim" | "ker" | "gcd"
        | "arg" | "deg" | "hom" | "Pr" | "mod" => Some(cmd),
        _ => None,
    }
}

fn lookup_symbol(cmd: &str) -> Option<&'static str> {
    match cmd {
        "alpha" => Some("\u{03B1}"),
        "beta" => Some("\u{03B2}"),
        "gamma" => Some("\u{03B3}"),
        "delta" => Some("\u{03B4}"),
        "epsilon" => Some("\u{03F5}"),
        "varepsilon" => Some("\u{03B5}"),
        "zeta" => Some("\u{03B6}"),
        "eta" => Some("\u{03B7}"),
        "theta" => Some("\u{03B8}"),
        "vartheta" => Some("\u{03D1}"),
        "iota" => Some("\u{03B9}"),
        "kappa" => Some("\u{03BA}"),
        "lambda" => Some("\u{03BB}"),
        "mu" => Some("\u{03BC}"),
        "nu" => Some("\u{03BD}"),
        "xi" => Some("\u{03BE}"),
        "pi" => Some("\u{03C0}"),
        "varpi" => Some("\u{03D6}"),
        "rho" => Some("\u{03C1}"),
        "varrho" => Some("\u{03F1}"),
        "sigma" => Some("\u{03C3}"),
        "varsigma" => Some("\u{03C2}"),
        "tau" => Some("\u{03C4}"),
        "upsilon" => Some("\u{03C5}"),
        "phi" => Some("\u{03D5}"),
        "varphi" => Some("\u{03C6}"),
        "chi" => Some("\u{03C7}"),
        "psi" => Some("\u{03C8}"),
        "omega" => Some("\u{03C9}"),
        "Gamma" => Some("\u{0393}"),
        "Delta" => Some("\u{0394}"),
        "Theta" => Some("\u{0398}"),
        "Lambda" => Some("\u{039B}"),
        "Xi" => Some("\u{039E}"),
        "Pi" => Some("\u{03A0}"),
        "Sigma" => Some("\u{03A3}"),
        "Upsilon" => Some("\u{03A5}"),
        "Phi" => Some("\u{03A6}"),
        "Psi" => Some("\u{03A8}"),
        "Omega" => Some("\u{03A9}"),
        "pm" => Some("\u{00B1}"),
        "mp" => Some("\u{2213}"),
        "times" => Some("\u{00D7}"),
        "div" => Some("\u{00F7}"),
        "cdot" => Some("\u{22C5}"),
        "cdots" => Some("\u{22EF}"),
        "ldots" | "dots" => Some("\u{2026}"),
        "vdots" => Some("\u{22EE}"),
        "ddots" => Some("\u{22F1}"),
        "leq" | "le" => Some("\u{2264}"),
        "geq" | "ge" => Some("\u{2265}"),
        "neq" | "ne" => Some("\u{2260}"),
        "approx" => Some("\u{2248}"),
        "equiv" => Some("\u{2261}"),
        "sim" => Some("\u{223C}"),
        "simeq" => Some("\u{2243}"),
        "cong" => Some("\u{2245}"),
        "propto" => Some("\u{221D}"),
        "infty" => Some("\u{221E}"),
        "partial" => Some("\u{2202}"),
        "nabla" => Some("\u{2207}"),
        "forall" => Some("\u{2200}"),
        "exists" => Some("\u{2203}"),
        "nexists" => Some("\u{2204}"),
        "in" => Some("\u{2208}"),
        "notin" => Some("\u{2209}"),
        "ni" => Some("\u{220B}"),
        "subset" => Some("\u{2282}"),
        "subseteq" => Some("\u{2286}"),
        "supset" => Some("\u{2283}"),
        "supseteq" => Some("\u{2287}"),
        "cup" => Some("\u{222A}"),
        "cap" => Some("\u{2229}"),
        "emptyset" => Some("\u{2205}"),
        "varnothing" => Some("\u{2205}"),
        "setminus" => Some("\u{2216}"),
        "land" | "wedge" => Some("\u{2227}"),
        "lor" | "vee" => Some("\u{2228}"),
        "neg" | "lnot" => Some("\u{00AC}"),
        "to" | "rightarrow" => Some("\u{2192}"),
        "leftarrow" | "gets" => Some("\u{2190}"),
        "leftrightarrow" => Some("\u{2194}"),
        "Rightarrow" | "implies" => Some("\u{21D2}"),
        "Leftarrow" => Some("\u{21D0}"),
        "Leftrightarrow" | "iff" => Some("\u{21D4}"),
        "mapsto" => Some("\u{21A6}"),
        "langle" => Some("\u{27E8}"),
        "rangle" => Some("\u{27E9}"),
        "lfloor" => Some("\u{230A}"),
        "rfloor" => Some("\u{230B}"),
        "lceil" => Some("\u{2308}"),
        "rceil" => Some("\u{2309}"),
        "vert" | "mid" => Some("|"),
        "Vert" | "parallel" => Some("\u{2016}"),
        "ell" => Some("\u{2113}"),
        "hbar" => Some("\u{210F}"),
        "Re" => Some("\u{211C}"),
        "Im" => Some("\u{2111}"),
        "aleph" => Some("\u{2135}"),
        "wp" => Some("\u{2118}"),
        "circ" => Some("\u{2218}"),
        "bullet" => Some("\u{2022}"),
        "oplus" => Some("\u{2295}"),
        "otimes" => Some("\u{2297}"),
        "dagger" => Some("\u{2020}"),
        "ddagger" => Some("\u{2021}"),
        "star" => Some("\u{22C6}"),
        "ast" => Some("\u{2217}"),
        "prime" => Some("\u{2032}"),
        "perp" => Some("\u{22A5}"),
        "angle" => Some("\u{2220}"),
        "triangle" => Some("\u{25B3}"),
        "square" => Some("\u{25A1}"),
        "top" => Some("\u{22A4}"),
        "bot" => Some("\u{22A5}"),
        "therefore" => Some("\u{2234}"),
        "because" => Some("\u{2235}"),
        "degree" => Some("\u{00B0}"),
        _ => None,
    }
}
