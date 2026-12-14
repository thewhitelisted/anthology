use std::collections::BTreeMap;
use std::ops::RangeInclusive;

use anthology_parse::{BlockKind, TaskState};
use anthology_text::{AppliedEdit, Content, Edit, Selection, SelectionKind};
use anthology_vim::{CommandCatalogue, CommandName, Invocation};

use crate::editor_state::EditorState;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommandAction {
    ToggleVim,
    CloseTab,
    ForceCloseTab,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CommandResult {
    pub applied: Vec<AppliedEdit>,
    pub action: Option<CommandAction>,
    pub mutated: bool,
}

impl CommandResult {
    pub fn noop() -> Self {
        Self::default()
    }

    pub fn action(action: CommandAction) -> Self {
        Self {
            applied: Vec::new(),
            action: Some(action),
            mutated: false,
        }
    }

    pub fn edited(applied: Vec<AppliedEdit>) -> Self {
        let mutated = !applied.is_empty();
        Self {
            applied,
            action: None,
            mutated,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CommandRegistry {
    labels: BTreeMap<CommandName, String>,
}

impl Default for CommandRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl CommandRegistry {
    pub fn new() -> Self {
        let mut registry = Self {
            labels: BTreeMap::new(),
        };
        let builtins = [
            ("task.toggle", "Toggle task"),
            ("task.cancel", "Cancel task"),
            ("file.save", "Save file"),
            ("file.reload", "Reload file"),
            ("file.close", "Close tab"),
            ("file.force_close", "Force close tab"),
            ("view.toggle_vim", "Toggle Vim mode"),
            ("view.toggle_caret_shape", "Toggle caret shape"),
            ("edit.undo", "Undo"),
            ("edit.redo", "Redo"),
        ];
        for (name, label) in builtins {
            if let Ok(cmd) = CommandName::new(name) {
                registry.labels.insert(cmd, label.to_owned());
            }
        }
        registry
    }

    pub fn register(&mut self, name: CommandName, label: impl Into<String>) {
        self.labels.insert(name, label.into());
    }

    pub fn names(&self) -> impl Iterator<Item = &CommandName> {
        self.labels.keys()
    }

    pub fn execute(&self, invocation: &Invocation, state: &mut EditorState) -> CommandResult {
        match invocation.name.as_str() {
            "task.toggle" => execute_task_command(state, invocation.count.map(|n| n.get()), false),
            "task.cancel" => execute_task_command(state, invocation.count.map(|n| n.get()), true),
            "file.save" => {
                let _ = state.save();
                CommandResult::noop()
            }
            "file.reload" => match state.reload_from_disk_with_edits() {
                Ok(Some(applied)) => CommandResult::edited(applied),
                _ => CommandResult::noop(),
            },
            "file.close" => {
                if state.conflict().is_some() {
                    state.set_status_message("Cannot close: unresolved conflict banner");
                    CommandResult::noop()
                } else {
                    CommandResult::action(CommandAction::CloseTab)
                }
            }
            "file.force_close" => CommandResult::action(CommandAction::ForceCloseTab),
            "view.toggle_vim" => CommandResult::action(CommandAction::ToggleVim),
            "view.toggle_caret_shape" => {
                state.toggle_caret_shape();
                CommandResult::noop()
            }
            "edit.undo" => match state.undo_with_edits() {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            "edit.redo" => match state.redo_with_edits() {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            _ => CommandResult::noop(),
        }
    }
}

impl CommandCatalogue for CommandRegistry {
    fn label(&self, name: &CommandName) -> Option<String> {
        self.labels.get(name).cloned()
    }
}

fn spanned_lines(
    content: &Content,
    selection: Selection,
    count: Option<usize>,
) -> RangeInclusive<usize> {
    let low = selection.anchor.min(selection.head);
    let high = selection.anchor.max(selection.head);
    let start_line = content.line_column(low).map(|(l, _)| l).unwrap_or(0);
    if low == high {
        let extra = count.unwrap_or(1).saturating_sub(1);
        return start_line..=start_line.saturating_add(extra);
    }
    let end_line = match selection.kind {
        SelectionKind::Exclusive => match content.line_column(high) {
            Ok((line, 0)) if line > start_line => line - 1,
            Ok((line, _)) => line,
            Err(_) => start_line,
        },
        SelectionKind::Visual(_) => content
            .line_column(high)
            .map(|(l, _)| l)
            .unwrap_or(start_line),
    };
    start_line..=end_line.max(start_line)
}

fn execute_task_command(
    state: &mut EditorState,
    count: Option<usize>,
    cancel: bool,
) -> CommandResult {
    if state.is_read_only() {
        state.set_status_message("Buffer is read-only");
        return CommandResult::noop();
    }
    let Some(content) = state.content() else {
        return CommandResult::noop();
    };
    let line_span = spanned_lines(content, state.selection(), count);
    let mut edits: Vec<Edit> = Vec::new();

    for block in state.document().blocks() {
        for idx in block.preorder() {
            let node = &block[idx];
            if let BlockKind::ListItem(item) = &node.kind
                && let Some(task) = item.task
                && let Ok((task_line, _)) = content.line_column(task.checkbox.start)
                && line_span.contains(&task_line)
            {
                let replacement = if cancel {
                    match task.state {
                        TaskState::Open | TaskState::Done => Some("[-]"),
                        TaskState::Cancelled => None,
                    }
                } else {
                    match task.state {
                        TaskState::Open => Some("[x]"),
                        TaskState::Done | TaskState::Cancelled => Some("[ ]"),
                    }
                };
                if let Some(rep) = replacement {
                    edits.push(Edit::new(task.checkbox.start..task.checkbox.end, rep));
                }
            }
        }
    }

    if edits.is_empty() {
        return CommandResult::noop();
    }
    edits.sort_by_key(|e| e.range.start);
    edits.dedup_by(|a, b| a.range == b.range);

    match state.replace_ranges_with_edits(&edits) {
        Some(applied) => CommandResult::edited(applied),
        None => CommandResult::noop(),
    }
}
