use thiserror::Error;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("invalid UTF-8 at byte {offset}")]
pub struct InvalidUtf8 {
    pub offset: usize,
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
#[error("edit {index} of the transaction is invalid")]
pub struct TransactionError {
    pub index: usize,
    #[source]
    pub reason: RangeError,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum PositionError {
    #[error("offset {offset} is past the end of the text ({len} bytes)")]
    OffsetOutOfBounds { offset: usize, len: usize },
    #[error("offset {offset} is not on a char boundary")]
    NotCharBoundary { offset: usize },
    #[error("line {line} does not exist (the text has {line_count} lines)")]
    LineOutOfBounds { line: usize, line_count: usize },
    #[error("column {column} is past the end of line {line} (at most {max})")]
    ColumnOutOfBounds {
        line: usize,
        column: usize,
        max: usize,
    },
}
