use thiserror::Error;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("invalid UTF-8 at byte {file_offset} of the file")]
pub struct InvalidUtf8 {
    pub file_offset: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum RangeError {
    #[error("range {start}..{end} is reversed")]
    Reversed { start: usize, end: usize },
    #[error("offset {offset} is past the end of the text ({len} bytes)")]
    OutOfBounds { offset: usize, len: usize },
    #[error("offset {offset} is not on a char boundary")]
    NotCharBoundary { offset: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum TransactionError {
    #[error("edit {index} of the transaction is invalid")]
    InvalidEdit {
        index: usize,
        #[source]
        reason: RangeError,
    },
    #[error("the text would start with U+FEFF in a file without a byte-order mark")]
    LeadingBomChar,
    #[error("offset {offset} is between the CR and LF of a line break")]
    InsideLineBreak { offset: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum PositionError {
    #[error("offset {offset} is past the end of the text ({len} bytes)")]
    OffsetOutOfBounds { offset: usize, len: usize },
    #[error("offset {offset} is not on a char boundary")]
    NotCharBoundary { offset: usize },
    #[error("offset {offset} is between the CR and LF of a line break")]
    InsideLineBreak { offset: usize },
    #[error("offset {offset} is inside a grapheme cluster")]
    NotGraphemeBoundary { offset: usize },
    #[error("line {line} does not exist (the text has {line_count} lines)")]
    LineOutOfBounds { line: usize, line_count: usize },
    #[error("column {column} is past the end of line {line} (at most {max})")]
    ColumnOutOfBounds {
        line: usize,
        column: usize,
        max: usize,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum ReplaceRangesError {
    #[error(transparent)]
    Invalid(#[from] TransactionError),
    #[error("range {index} starts at {start}, before the previous range ends at {previous_end}")]
    Overlapping {
        index: usize,
        start: usize,
        previous_end: usize,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum SessionError {
    #[error("an undo session is already open")]
    AlreadyOpen,
    #[error("no undo session is open")]
    NotOpen,
}
