use std::mem;
use std::ops::{Deref, Range};

use ropey::Rope;

use crate::error::{InvalidUtf8, PositionError, RangeError, ReplaceRangesError, TransactionError};

const BOM: &[u8] = b"\xEF\xBB\xBF";
const BOM_CHAR: char = '\u{feff}';

pub fn strip_bom(file_bytes: &[u8]) -> (usize, &[u8]) {
    match file_bytes.strip_prefix(BOM) {
        Some(text_bytes) => (BOM.len(), text_bytes),
        None => (0, file_bytes),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LineEnding {
    Lf,
    CrLf,
}

impl LineEnding {
    pub fn as_str(self) -> &'static str {
        match self {
            LineEnding::Lf => "\n",
            LineEnding::CrLf => "\r\n",
        }
    }

    fn of_first_line_break(text: &str) -> Self {
        match text.find('\n') {
            Some(newline) if text[..newline].ends_with('\r') => LineEnding::CrLf,
            _ => LineEnding::Lf,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edit {
    pub range: Range<usize>,
    pub text: String,
}

impl Edit {
    pub fn new(range: Range<usize>, text: impl Into<String>) -> Self {
        Edit {
            range,
            text: text.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AppliedEdit {
    pub replaced: Range<usize>,
    pub inserted: Range<usize>,
}

#[derive(Debug)]
pub enum Loaded {
    Editable(TextBuffer),
    ReadOnly(ReadOnlyText),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadOnlyText {
    bytes: Vec<u8>,
    error: InvalidUtf8,
}

impl ReadOnlyText {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn error(&self) -> InvalidUtf8 {
        self.error
    }

    pub fn bom_len(&self) -> usize {
        strip_bom(&self.bytes).0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Format {
    bom: bool,
    line_ending: LineEnding,
}

#[derive(Debug, Clone)]
struct RecordedEdit {
    start: usize,
    removed: String,
    inserted: String,
}

impl RecordedEdit {
    fn applied(&self) -> AppliedEdit {
        AppliedEdit {
            replaced: self.start..self.start + self.removed.len(),
            inserted: self.start..self.start + self.inserted.len(),
        }
    }
}

#[derive(Debug, Clone)]
struct UndoUnit {
    revision: u64,
    edits: Vec<RecordedEdit>,
    format_before: Format,
    format_after: Format,
}

#[derive(Debug, Clone)]
pub struct TextBuffer {
    rope: Rope,
    format: Format,
    undo: Vec<UndoUnit>,
    redo: Vec<UndoUnit>,
    next_revision: u64,
    saved_revision: u64,
}

const LOADED_REVISION: u64 = 0;

fn decode(file_bytes: &[u8]) -> Result<(bool, &str), InvalidUtf8> {
    let (bom_len, text_bytes) = strip_bom(file_bytes);
    std::str::from_utf8(text_bytes)
        .map(|text| (bom_len > 0, text))
        .map_err(|error| InvalidUtf8 {
            file_offset: bom_len + error.valid_up_to(),
        })
}

fn rope_is_char_boundary(rope: &Rope, offset: usize) -> bool {
    offset <= rope.len_bytes() && rope.char_to_byte(rope.byte_to_char(offset)) == offset
}

fn check_range(rope: &Rope, range: &Range<usize>) -> Result<(), RangeError> {
    if range.start > range.end {
        return Err(RangeError::Reversed {
            start: range.start,
            end: range.end,
        });
    }
    let len = rope.len_bytes();
    if range.end > len {
        return Err(RangeError::OutOfBounds {
            offset: range.end,
            len,
        });
    }
    for offset in [range.start, range.end] {
        if !rope_is_char_boundary(rope, offset) {
            return Err(RangeError::NotCharBoundary { offset });
        }
    }
    Ok(())
}

fn replace_checked_range(rope: &mut Rope, range: Range<usize>, text: &str) -> RecordedEdit {
    let start_char = rope.byte_to_char(range.start);
    let end_char = rope.byte_to_char(range.end);
    let removed = rope.slice(start_char..end_char).to_string();
    rope.remove(start_char..end_char);
    rope.insert(start_char, text);
    RecordedEdit {
        start: range.start,
        removed,
        inserted: text.to_owned(),
    }
}

fn changed_middle(old: &str, new: &str) -> Option<Edit> {
    if old == new {
        return None;
    }
    let (old_bytes, new_bytes) = (old.as_bytes(), new.as_bytes());
    let mut prefix = old_bytes
        .iter()
        .zip(new_bytes)
        .take_while(|(a, b)| a == b)
        .count();
    while !old.is_char_boundary(prefix) {
        prefix -= 1;
    }
    let suffix_limit = old_bytes.len().min(new_bytes.len()) - prefix;
    let mut suffix = old_bytes
        .iter()
        .rev()
        .zip(new_bytes.iter().rev())
        .take(suffix_limit)
        .take_while(|(a, b)| a == b)
        .count();
    while !old.is_char_boundary(old.len() - suffix) {
        suffix -= 1;
    }
    Some(Edit::new(
        prefix..old.len() - suffix,
        &new[prefix..new.len() - suffix],
    ))
}

impl TextBuffer {
    pub fn load(bytes: Vec<u8>) -> Loaded {
        match decode(&bytes) {
            Ok((bom, text)) => Loaded::Editable(TextBuffer {
                rope: Rope::from_str(text),
                format: Format {
                    bom,
                    line_ending: LineEnding::of_first_line_break(text),
                },
                undo: Vec::new(),
                redo: Vec::new(),
                next_revision: LOADED_REVISION + 1,
                saved_revision: LOADED_REVISION,
            }),
            Err(error) => Loaded::ReadOnly(ReadOnlyText { bytes, error }),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(BOM.len() + self.rope.len_bytes());
        if self.format.bom {
            bytes.extend_from_slice(BOM);
        }
        for chunk in self.rope.chunks() {
            bytes.extend_from_slice(chunk.as_bytes());
        }
        bytes
    }

    pub fn text(&self) -> String {
        self.rope.to_string()
    }

    pub fn slice(&self, range: Range<usize>) -> Result<String, RangeError> {
        check_range(&self.rope, &range)?;
        let start_char = self.rope.byte_to_char(range.start);
        let end_char = self.rope.byte_to_char(range.end);
        Ok(self.rope.slice(start_char..end_char).to_string())
    }

    pub fn len_bytes(&self) -> usize {
        self.rope.len_bytes()
    }

    pub fn is_empty(&self) -> bool {
        self.rope.len_bytes() == 0
    }

    pub fn bom_len(&self) -> usize {
        if self.format.bom { BOM.len() } else { 0 }
    }

    pub fn revision(&self) -> u64 {
        self.undo
            .last()
            .map_or(LOADED_REVISION, |unit| unit.revision)
    }

    pub fn mark_saved(&mut self) {
        self.saved_revision = self.revision();
    }

    pub fn is_dirty(&self) -> bool {
        self.revision() != self.saved_revision
    }

    pub fn line_ending(&self) -> LineEnding {
        self.format.line_ending
    }

    pub fn can_undo(&self) -> bool {
        !self.undo.is_empty()
    }

    pub fn can_redo(&self) -> bool {
        !self.redo.is_empty()
    }

    pub fn is_char_boundary(&self, offset: usize) -> bool {
        rope_is_char_boundary(&self.rope, offset)
    }

    pub fn line_count(&self) -> usize {
        self.rope.len_lines()
    }

    pub fn line_range(&self, line: usize) -> Result<Range<usize>, PositionError> {
        let line_count = self.line_count();
        if line >= line_count {
            return Err(PositionError::LineOutOfBounds { line, line_count });
        }
        Ok(self.rope.line_to_byte(line)..self.rope.line_to_byte(line + 1))
    }

    pub fn line_content_range(&self, line: usize) -> Result<Range<usize>, PositionError> {
        let Range { start, mut end } = self.line_range(line)?;
        if end > start && self.rope.byte(end - 1) == b'\n' {
            end -= 1;
            if end > start && self.rope.byte(end - 1) == b'\r' {
                end -= 1;
            }
        }
        Ok(start..end)
    }

    pub fn line_column(&self, offset: usize) -> Result<(usize, usize), PositionError> {
        let len = self.rope.len_bytes();
        if offset > len {
            return Err(PositionError::OffsetOutOfBounds { offset, len });
        }
        if !self.is_char_boundary(offset) {
            return Err(PositionError::NotCharBoundary { offset });
        }
        if offset > 0
            && offset < len
            && self.rope.byte(offset - 1) == b'\r'
            && self.rope.byte(offset) == b'\n'
        {
            return Err(PositionError::InsideLineBreak { offset });
        }
        let line = self.rope.byte_to_line(offset);
        Ok((line, offset - self.rope.line_to_byte(line)))
    }

    pub fn offset(&self, line: usize, column: usize) -> Result<usize, PositionError> {
        let range = self.line_content_range(line)?;
        let max = range.len();
        if column > max {
            return Err(PositionError::ColumnOutOfBounds { line, column, max });
        }
        let offset = range.start + column;
        if !self.is_char_boundary(offset) {
            return Err(PositionError::NotCharBoundary { offset });
        }
        Ok(offset)
    }

    pub fn group<R>(&mut self, build: impl FnOnce(&mut Group<'_>) -> R) -> R {
        let format_before = self.format;
        let mut group = Group {
            buffer: self,
            edits: Vec::new(),
            format_before,
            format_changed: false,
        };
        build(&mut group)
    }

    pub fn apply(&mut self, edits: &[Edit]) -> Result<Vec<AppliedEdit>, TransactionError> {
        self.group(|group| group.apply(edits))
    }

    pub fn insert_newline(&mut self, at: usize) -> Result<Vec<AppliedEdit>, TransactionError> {
        self.group(|group| group.insert_newline(at))
    }

    pub fn replace_ranges(
        &mut self,
        edits: &[Edit],
    ) -> Result<Vec<AppliedEdit>, ReplaceRangesError> {
        self.group(|group| group.replace_ranges(edits))
    }

    pub fn reload(&mut self, file_bytes: &[u8]) -> Result<Vec<AppliedEdit>, InvalidUtf8> {
        self.group(|group| group.reload(file_bytes))
    }

    pub fn undo(&mut self) -> Option<Vec<AppliedEdit>> {
        let unit = self.undo.pop()?;
        let applied = unit
            .edits
            .iter()
            .rev()
            .map(|edit| {
                self.replace_recorded(edit.start..edit.start + edit.inserted.len(), &edit.removed)
            })
            .collect();
        self.format = unit.format_before;
        self.redo.push(unit);
        Some(applied)
    }

    pub fn redo(&mut self) -> Option<Vec<AppliedEdit>> {
        let unit = self.redo.pop()?;
        let applied = unit
            .edits
            .iter()
            .map(|edit| {
                self.replace_recorded(edit.start..edit.start + edit.removed.len(), &edit.inserted)
            })
            .collect();
        self.format = unit.format_after;
        self.undo.push(unit);
        Some(applied)
    }

    fn replace_recorded(&mut self, range: Range<usize>, text: &str) -> AppliedEdit {
        debug_assert_eq!(check_range(&self.rope, &range), Ok(()));
        replace_checked_range(&mut self.rope, range, text).applied()
    }

    fn apply_atomically(&mut self, edits: &[Edit]) -> Result<Vec<RecordedEdit>, TransactionError> {
        let mut rope = self.rope.clone();
        let mut recorded = Vec::with_capacity(edits.len());
        for (index, edit) in edits.iter().enumerate() {
            check_range(&rope, &edit.range)
                .map_err(|reason| TransactionError::InvalidEdit { index, reason })?;
            recorded.push(replace_checked_range(
                &mut rope,
                edit.range.clone(),
                &edit.text,
            ));
        }
        if !self.format.bom && rope.get_char(0) == Some(BOM_CHAR) {
            return Err(TransactionError::LeadingBomChar);
        }
        self.rope = rope;
        Ok(recorded)
    }
}

pub struct Group<'a> {
    buffer: &'a mut TextBuffer,
    edits: Vec<RecordedEdit>,
    format_before: Format,
    format_changed: bool,
}

impl Group<'_> {
    pub fn apply(&mut self, edits: &[Edit]) -> Result<Vec<AppliedEdit>, TransactionError> {
        let recorded = self.buffer.apply_atomically(edits)?;
        let applied = recorded.iter().map(RecordedEdit::applied).collect();
        self.edits.extend(recorded);
        Ok(applied)
    }

    pub fn insert_newline(&mut self, at: usize) -> Result<Vec<AppliedEdit>, TransactionError> {
        let line_break = self.buffer.format.line_ending.as_str();
        self.apply(&[Edit::new(at..at, line_break)])
    }

    pub fn replace_ranges(
        &mut self,
        edits: &[Edit],
    ) -> Result<Vec<AppliedEdit>, ReplaceRangesError> {
        let mut previous_end = 0;
        for (index, edit) in edits.iter().enumerate() {
            check_range(&self.buffer.rope, &edit.range)
                .map_err(|reason| TransactionError::InvalidEdit { index, reason })?;
            if edit.range.start < previous_end {
                return Err(ReplaceRangesError::Overlapping {
                    index,
                    start: edit.range.start,
                    previous_end,
                });
            }
            previous_end = edit.range.end;
        }
        let back_to_front: Vec<Edit> = edits.iter().rev().cloned().collect();
        self.apply(&back_to_front).map_err(|error| match error {
            TransactionError::InvalidEdit { .. } => unreachable!(
                "sorted, non-overlapping ranges valid in the pre-edit text stay valid when applied back to front"
            ),
            TransactionError::LeadingBomChar => ReplaceRangesError::Invalid(error),
        })
    }

    pub fn reload(&mut self, file_bytes: &[u8]) -> Result<Vec<AppliedEdit>, InvalidUtf8> {
        let (bom, text) = decode(file_bytes)?;
        if file_bytes == self.buffer.to_bytes() {
            return Ok(Vec::new());
        }
        if self.buffer.format.bom != bom {
            self.buffer.format.bom = bom;
            self.format_changed = true;
        }
        let applied = match changed_middle(&self.buffer.text(), text) {
            Some(edit) => {
                let applied = self.apply(&[edit]).expect(
                    "changed_middle yields one valid range, and decoded file text starts with U+FEFF only when the file has a BOM",
                );
                self.buffer.format.line_ending = LineEnding::of_first_line_break(text);
                applied
            }
            None => Vec::new(),
        };
        Ok(applied)
    }
}

impl Deref for Group<'_> {
    type Target = TextBuffer;

    fn deref(&self) -> &TextBuffer {
        self.buffer
    }
}

impl Drop for Group<'_> {
    fn drop(&mut self) {
        if self.edits.is_empty() && !self.format_changed {
            return;
        }
        let revision = self.buffer.next_revision;
        self.buffer.next_revision += 1;
        self.buffer.undo.push(UndoUnit {
            revision,
            edits: mem::take(&mut self.edits),
            format_before: self.format_before,
            format_after: self.buffer.format,
        });
        self.buffer.redo.clear();
    }
}
