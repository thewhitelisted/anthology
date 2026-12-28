use anthology_parse::{Document, Span};
use anthology_text::{AppliedEdit, Content, Edit, Selection};

use crate::command::{CommandCatalogue, Invocation};
use crate::key::Key;
use crate::layout::{LayoutQuery, VisualLine};
use crate::mode::Mode;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Input {
    Key(Key),
    Text(String),
    Timeout,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NoteId(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Location {
    pub note: NoteId,
    pub offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BufferEffect {
    Replace(Vec<Edit>),
    OpenUndoSession,
    CloseUndoSession,
    Undo,
    Redo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Effect {
    Buffer(BufferEffect),
    Select(Selection),
    Scroll { first: VisualLine },
    Jump(Location),
    Run(Invocation),
    OpenFile { path: String, split: bool },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Continuation {
    pub key: Key,
    pub label: String,
}

pub struct Context<'a> {
    pub text: &'a Content,
    pub document: &'a Document,
    pub selection: Selection,
    pub layout: &'a dyn LayoutQuery,
    pub commands: &'a dyn CommandCatalogue,
    pub diagnostics: &'a [Span],
    pub note: NoteId,
    pub read_only: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepOutcome<E> {
    pub engine: E,
    pub effects: Vec<Effect>,
    pub consumed: bool,
}

pub trait Engine: Sized {
    fn step(self, input: Input, context: &Context<'_>) -> StepOutcome<Self>;
    fn edited(self, applied: &[AppliedEdit]) -> Self;
    fn mode(&self) -> Mode;
    fn pending(&self) -> &[Key];
    fn continuations(&self, context: &Context<'_>) -> Vec<Continuation>;
}
