use std::ops::Range;

use super::{Align, MathNode, MatrixKind, Parser, StopCondition};
use crate::MathError;

fn column_align(letter: char) -> Option<Align> {
    match letter {
        'l' => Some(Align::Left),
        'c' => Some(Align::Center),
        'r' => Some(Align::Right),
        _ => None,
    }
}

impl Parser<'_> {
    pub(super) fn parse_delimiter(&mut self, err_span: Range<usize>) -> Result<String, MathError> {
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

    pub(super) fn parse_environment(
        &mut self,
        begin_span: Range<usize>,
    ) -> Result<MathNode, MathError> {
        self.enter_depth(begin_span.clone())?;
        let name_range = self.parse_raw_group(begin_span.clone())?;
        let env_name = &self.src[name_range];
        let kind = match env_name {
            "matrix" => MatrixKind::Plain,
            "smallmatrix" => MatrixKind::Small,
            "array" => {
                self.skip_ws();
                let columns = if self.peek() == Some(b'{') {
                    let range = self.parse_raw_group(begin_span.clone())?;
                    self.src[range].chars().filter_map(column_align).collect()
                } else {
                    Vec::new()
                };
                MatrixKind::Array(columns)
            }
            "pmatrix" => MatrixKind::Paren,
            "bmatrix" => MatrixKind::Bracket,
            "Bmatrix" => MatrixKind::Brace,
            "vmatrix" => MatrixKind::Bar,
            "Vmatrix" => MatrixKind::DoubleBar,
            "cases" => MatrixKind::Cases,
            "gathered" => MatrixKind::Plain,
            "aligned" | "align" | "align*" | "split" => MatrixKind::Aligned,
            _ => {
                self.exit_depth();
                return Err(MathError {
                    message: format!("unknown environment: {env_name}"),
                    span: begin_span,
                });
            }
        };

        let mut rows: Vec<Vec<MathNode>> = Vec::new();
        let mut current_row: Vec<MathNode> = Vec::new();

        loop {
            let mut cell_items = self.parse_sequence(StopCondition::EndEnv(env_name))?;
            if kind == MatrixKind::Aligned && current_row.len() % 2 == 1 {
                cell_items.insert(0, MathNode::Row(Vec::new()));
            }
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
                let name_range = self.parse_raw_group(end_start..self.pos)?;
                let end_name = &self.src[name_range];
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
