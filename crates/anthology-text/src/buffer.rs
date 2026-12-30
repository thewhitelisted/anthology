use std::mem;
use std::ops::{Deref, Range};

use ropey::Rope;

use crate::error::{
    InvalidUtf8, PositionError, RangeError, ReplaceRangesError, SessionError, TransactionError,
};
use crate::grapheme;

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bias {
    Before,
    After,
}

impl AppliedEdit {
    pub fn map(&self, offset: usize, bias: Bias) -> usize {
        if offset < self.replaced.start {
            offset
        } else if offset > self.replaced.end {
            offset - self.replaced.end + self.inserted.end
        } else {
            match bias {
                Bias::Before => self.inserted.start,
                Bias::After => self.inserted.end,
            }
        }
    }
}

pub fn map_offset(applied: &[AppliedEdit], offset: usize, bias: Bias) -> usize {
    applied
        .iter()
        .fold(offset, |offset, edit| edit.map(offset, bias))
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
struct Session {
    before: Content,
    edits: Vec<RecordedEdit>,
    revision: Option<u64>,
}

impl Session {
    fn opened_on(content: &Content) -> Self {
        Session {
            before: content.clone(),
            edits: Vec::new(),
            revision: None,
        }
    }
}

fn bytes_differ(a: &Content, b: &Content) -> bool {
    a.format.bom != b.format.bom || a.rope.len_bytes() != b.rope.len_bytes() || a.rope != b.rope
}

#[derive(Debug, Clone)]
pub struct Content {
    rope: Rope,
    format: Format,
}

#[derive(Debug, Clone)]
pub struct TextBuffer {
    content: Content,
    undo: Vec<UndoUnit>,
    redo: Vec<UndoUnit>,
    next_revision: u64,
    saved_revision: u64,
    session: Option<Session>,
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
    let len = rope.len_bytes();
    if offset == 0 || offset == len {
        return true;
    }
    if offset > len {
        return false;
    }
    let (chunk, chunk_start, _, _) = rope.chunk_at_byte(offset);
    chunk.is_char_boundary(offset - chunk_start)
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

impl Content {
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
        Ok(self.rope.byte_slice(range.start..range.end).to_string())
    }

    pub fn for_each_chunk_in_range(
        &self,
        range: Range<usize>,
        mut f: impl FnMut(&str),
    ) -> Result<(), RangeError> {
        check_range(&self.rope, &range)?;
        for chunk in self.rope.byte_slice(range.start..range.end).chunks() {
            f(chunk);
        }
        Ok(())
    }

    pub fn copy_bytes_into(&self, out: &mut Vec<u8>) {
        out.clear();
        out.reserve(self.rope.len_bytes());
        for chunk in self.rope.chunks() {
            out.extend_from_slice(chunk.as_bytes());
        }
    }

    pub fn line_start_byte(&self, line: usize) -> usize {
        self.rope.line_to_byte(line.min(self.rope.len_lines()))
    }

    pub fn line_of_byte(&self, offset: usize) -> usize {
        self.rope.byte_to_line(offset.min(self.rope.len_bytes()))
    }

    pub fn len_bytes(&self) -> usize {
        self.rope.len_bytes()
    }

    pub fn utf8_to_utf16(&self, utf8_offset: usize) -> usize {
        if utf8_offset >= self.rope.len_bytes() {
            return self.rope.len_utf16_cu();
        }
        let mut char_idx = self.rope.byte_to_char(utf8_offset);
        if self.rope.char_to_byte(char_idx) < utf8_offset {
            char_idx += 1;
        }
        self.rope.char_to_utf16_cu(char_idx)
    }

    pub fn utf16_to_utf8(&self, utf16_offset: usize) -> usize {
        if utf16_offset >= self.rope.len_utf16_cu() {
            return self.rope.len_bytes();
        }
        let mut char_idx = self.rope.utf16_cu_to_char(utf16_offset);
        if self.rope.char_to_utf16_cu(char_idx) < utf16_offset && char_idx < self.rope.len_chars() {
            char_idx += 1;
        }
        self.rope.char_to_byte(char_idx)
    }

    pub fn word_count(&self) -> usize {
        let mut count = 0usize;
        let mut in_word = false;
        for chunk in self.rope.chunks() {
            for ch in chunk.chars() {
                if ch.is_whitespace() {
                    in_word = false;
                } else if !in_word {
                    in_word = true;
                    count += 1;
                }
            }
        }
        count
    }

    pub fn is_empty(&self) -> bool {
        self.rope.len_bytes() == 0
    }

    pub fn bom_len(&self) -> usize {
        if self.format.bom { BOM.len() } else { 0 }
    }

    pub fn line_ending(&self) -> LineEnding {
        self.format.line_ending
    }

    pub fn is_char_boundary(&self, offset: usize) -> bool {
        rope_is_char_boundary(&self.rope, offset)
    }

    pub fn is_inside_line_break(&self, offset: usize) -> bool {
        offset > 0
            && offset < self.rope.len_bytes()
            && self.rope.byte(offset - 1) == b'\r'
            && self.rope.byte(offset) == b'\n'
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
        if self.is_inside_line_break(offset) {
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

    fn check_char_boundary(&self, offset: usize) -> Result<(), PositionError> {
        let len = self.rope.len_bytes();
        if offset > len {
            return Err(PositionError::OffsetOutOfBounds { offset, len });
        }
        if !self.is_char_boundary(offset) {
            return Err(PositionError::NotCharBoundary { offset });
        }
        Ok(())
    }

    pub(crate) fn check_grapheme_boundary(&self, offset: usize) -> Result<(), PositionError> {
        self.check_char_boundary(offset)?;
        if !grapheme::is_boundary(&self.rope, offset) {
            return Err(PositionError::NotGraphemeBoundary { offset });
        }
        Ok(())
    }

    pub fn is_grapheme_boundary(&self, offset: usize) -> bool {
        self.check_grapheme_boundary(offset).is_ok()
    }

    pub fn next_grapheme_boundary(&self, offset: usize) -> Result<Option<usize>, PositionError> {
        self.check_char_boundary(offset)?;
        Ok(grapheme::next_boundary(&self.rope, offset))
    }

    pub fn prev_grapheme_boundary(&self, offset: usize) -> Result<Option<usize>, PositionError> {
        self.check_char_boundary(offset)?;
        Ok(grapheme::prev_boundary(&self.rope, offset))
    }

    pub(crate) fn line_of(&self, offset: usize) -> usize {
        self.rope.byte_to_line(offset)
    }

    pub fn grapheme_column(&self, offset: usize) -> Result<usize, PositionError> {
        self.check_grapheme_boundary(offset)?;
        let mut at = self.rope.line_to_byte(self.line_of(offset));
        let mut column = 0;
        while at < offset {
            at = grapheme::next_boundary(&self.rope, at)
                .expect("a position before another position is not the end of the text");
            column += 1;
        }
        Ok(column)
    }

    pub fn offset_at_grapheme_column(
        &self,
        line: usize,
        column: usize,
    ) -> Result<usize, PositionError> {
        let content = self.line_content_range(line)?;
        let mut at = content.start;
        for _ in 0..column {
            match grapheme::next_boundary(&self.rope, at) {
                Some(next) if next <= content.end => at = next,
                _ => break,
            }
        }
        Ok(at)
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

impl TextBuffer {
    pub fn load(bytes: Vec<u8>) -> Loaded {
        match decode(&bytes) {
            Ok((bom, text)) => Loaded::Editable(TextBuffer {
                content: Content {
                    rope: Rope::from_str(text),
                    format: Format {
                        bom,
                        line_ending: LineEnding::of_first_line_break(text),
                    },
                },
                undo: Vec::new(),
                redo: Vec::new(),
                next_revision: LOADED_REVISION + 1,
                saved_revision: LOADED_REVISION,
                session: None,
            }),
            Err(error) => Loaded::ReadOnly(ReadOnlyText { bytes, error }),
        }
    }

    fn committed_revision(&self) -> u64 {
        self.undo
            .last()
            .map_or(LOADED_REVISION, |unit| unit.revision)
    }

    pub fn revision(&self) -> u64 {
        self.session
            .as_ref()
            .and_then(|session| session.revision)
            .unwrap_or_else(|| self.committed_revision())
    }

    pub fn mark_saved(&mut self) {
        self.saved_revision = self.revision();
    }

    pub fn is_dirty(&self) -> bool {
        self.revision() != self.saved_revision
    }

    fn session_changes_bytes(&self) -> bool {
        self.session
            .as_ref()
            .is_some_and(|session| session.revision.is_some())
    }

    pub fn can_undo(&self) -> bool {
        !self.undo.is_empty() || self.session_changes_bytes()
    }

    pub fn can_redo(&self) -> bool {
        !self.redo.is_empty() && !self.session_changes_bytes()
    }

    pub fn is_session_open(&self) -> bool {
        self.session.is_some()
    }

    pub fn open_session(&mut self) -> Result<(), SessionError> {
        if self.session.is_some() {
            return Err(SessionError::AlreadyOpen);
        }
        self.session = Some(Session::opened_on(&self.content));
        Ok(())
    }

    pub fn close_session(&mut self) -> Result<(), SessionError> {
        let session = self.session.take().ok_or(SessionError::NotOpen)?;
        self.commit_session(session);
        Ok(())
    }

    fn commit_session(&mut self, session: Session) {
        if let Some(revision) = session.revision {
            self.push_unit(UndoUnit {
                revision,
                edits: session.edits,
                format_before: session.before.format,
                format_after: self.content.format,
            });
        }
    }

    fn interrupting_session<R>(&mut self, operation: impl FnOnce(&mut Self) -> R) -> R {
        let Some(session) = self.session.take() else {
            return operation(self);
        };
        self.commit_session(session);
        let result = operation(self);
        self.session = Some(Session::opened_on(&self.content));
        result
    }

    fn push_unit(&mut self, unit: UndoUnit) {
        self.undo.push(unit);
        self.redo.clear();
    }

    fn fresh_revision(&mut self) -> u64 {
        let revision = self.next_revision;
        self.next_revision += 1;
        revision
    }

    fn record_group(&mut self, before: &Content, edits: Vec<RecordedEdit>) {
        if !bytes_differ(before, &self.content) {
            self.content.format = before.format;
            return;
        }
        match self.session.take() {
            None => {
                let revision = self.fresh_revision();
                self.push_unit(UndoUnit {
                    revision,
                    edits,
                    format_before: before.format,
                    format_after: self.content.format,
                });
            }
            Some(mut session) => {
                if bytes_differ(&session.before, &self.content) {
                    session.edits.extend(edits);
                    session.revision = Some(self.fresh_revision());
                } else {
                    session.edits.clear();
                    session.revision = None;
                    self.content.format = session.before.format;
                }
                self.session = Some(session);
            }
        }
    }

    pub fn group<R>(&mut self, build: impl FnOnce(&mut Group<'_>) -> R) -> R {
        let before = self.content.clone();
        let mut group = Group {
            buffer: self,
            before,
            edits: Vec::new(),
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
        decode(file_bytes)?;
        self.interrupting_session(|buffer| buffer.group(|group| group.reload(file_bytes)))
    }

    pub fn undo(&mut self) -> Option<Vec<AppliedEdit>> {
        self.interrupting_session(Self::undo_committed)
    }

    pub fn redo(&mut self) -> Option<Vec<AppliedEdit>> {
        self.interrupting_session(Self::redo_committed)
    }

    fn undo_committed(&mut self) -> Option<Vec<AppliedEdit>> {
        let unit = self.undo.pop()?;
        let applied = unit
            .edits
            .iter()
            .rev()
            .map(|edit| {
                self.content
                    .replace_recorded(edit.start..edit.start + edit.inserted.len(), &edit.removed)
            })
            .collect();
        self.content.format = unit.format_before;
        self.redo.push(unit);
        Some(applied)
    }

    fn redo_committed(&mut self) -> Option<Vec<AppliedEdit>> {
        let unit = self.redo.pop()?;
        let applied = unit
            .edits
            .iter()
            .map(|edit| {
                self.content
                    .replace_recorded(edit.start..edit.start + edit.removed.len(), &edit.inserted)
            })
            .collect();
        self.content.format = unit.format_after;
        self.undo.push(unit);
        Some(applied)
    }
}

impl Deref for TextBuffer {
    type Target = Content;

    fn deref(&self) -> &Content {
        &self.content
    }
}

pub struct Group<'a> {
    buffer: &'a mut TextBuffer,
    before: Content,
    edits: Vec<RecordedEdit>,
}

impl Group<'_> {
    pub fn apply(&mut self, edits: &[Edit]) -> Result<Vec<AppliedEdit>, TransactionError> {
        let recorded = self.buffer.content.apply_atomically(edits)?;
        let applied = recorded.iter().map(RecordedEdit::applied).collect();
        self.edits.extend(recorded);
        Ok(applied)
    }

    pub fn insert_newline(&mut self, at: usize) -> Result<Vec<AppliedEdit>, TransactionError> {
        if self.buffer.content.is_inside_line_break(at) {
            return Err(TransactionError::InsideLineBreak { offset: at });
        }
        let line_break = self.buffer.content.format.line_ending.as_str();
        self.apply(&[Edit::new(at..at, line_break)])
    }

    pub fn replace_ranges(
        &mut self,
        edits: &[Edit],
    ) -> Result<Vec<AppliedEdit>, ReplaceRangesError> {
        let mut previous_end = 0;
        for (index, edit) in edits.iter().enumerate() {
            check_range(&self.buffer.content.rope, &edit.range)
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
            TransactionError::LeadingBomChar => ReplaceRangesError::Invalid(error),
            TransactionError::InvalidEdit { .. } | TransactionError::InsideLineBreak { .. } => {
                unreachable!(
                    "sorted, non-overlapping ranges valid in the pre-edit text stay valid when applied back to front"
                )
            }
        })
    }

    pub fn reload(&mut self, file_bytes: &[u8]) -> Result<Vec<AppliedEdit>, InvalidUtf8> {
        let (bom, text) = decode(file_bytes)?;
        self.buffer.content.format.bom = bom;
        let Some(edit) = changed_middle(&self.buffer.content.text(), text) else {
            return Ok(Vec::new());
        };
        let applied = self.apply(&[edit]).expect(
            "changed_middle yields one valid range, and decoded file text starts with U+FEFF only when the file has a BOM",
        );
        self.buffer.content.format.line_ending = LineEnding::of_first_line_break(text);
        Ok(applied)
    }
}

impl Deref for Group<'_> {
    type Target = Content;

    fn deref(&self) -> &Content {
        &self.buffer.content
    }
}

impl Drop for Group<'_> {
    fn drop(&mut self) {
        self.buffer
            .record_group(&self.before, mem::take(&mut self.edits));
    }
}
