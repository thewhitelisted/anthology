mod buffer;
mod error;

pub use buffer::{
    AppliedEdit, Content, Edit, Group, LineEnding, Loaded, ReadOnlyText, TextBuffer, strip_bom,
};
pub use error::{InvalidUtf8, PositionError, RangeError, ReplaceRangesError, TransactionError};
