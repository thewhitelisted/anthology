mod buffer;
mod error;

pub use buffer::{AppliedEdit, Edit, Group, LineEnding, Loaded, ReadOnlyText, TextBuffer};
pub use error::{InvalidUtf8, PositionError, RangeError, TransactionError};
