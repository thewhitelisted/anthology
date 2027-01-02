mod buffer;
mod error;
mod grapheme;
mod selection;

pub use buffer::{
    AppliedEdit, Bias, Content, Edit, Group, LineEnding, Loaded, ReadOnlyText, TextBuffer,
    map_offset, strip_bom,
};
pub use error::{
    InvalidUtf8, PositionError, RangeError, ReplaceRangesError, SessionError, TransactionError,
};
pub use grapheme::{UNICODE_VERSION, graphemes};
pub use selection::{SelectUnit, Selection, SelectionKind, VisualKind};

pub const INDENT: &str = "    ";
