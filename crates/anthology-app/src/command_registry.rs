use std::collections::BTreeMap;
use std::ops::{Range, RangeInclusive};

use anthology_parse::{BlockKind, Span, TaskState, task_line_range};
use anthology_text::{AppliedEdit, Content, Edit, Selection, SelectionKind};
use anthology_vault::dates::{format_date, parse_date};
use anthology_vault::repeat::{TaskDates, advance};
use anthology_vault::tasks::task_line_tokens;
use anthology_vim::{CommandCatalogue, CommandName, Invocation};
use jiff::civil::Date;

use crate::date_popover::sched_token;
use crate::editor_state::EditorState;
use crate::integrity::DELETED_CLOSE;
use crate::list_editing::toggle_lines;
use crate::sched_placement::place_scheds;
use crate::task_line::Kind;
use crate::workspace_view::CONFLICTED_CLOSE;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommandAction {
    ToggleVim,
    ToggleVersions,
    ToggleAgenda,
    ToggleBacklinks,
    ToggleSourceMode,
    ImportVimConfig,
    ToggleSidebar,
    RevealCurrentNote,
    ToggleTheme,
    NewNote,
    NewFolder,
    DeleteEntry,
    RevealInFinder,
    DuplicateNote,
    CopyRelativePath,
    CopyLink,
    OpenSettings,
    ZoomIn,
    ZoomOut,
    ResetZoom,
    NextTab,
    PrevTab,
    ReopenClosedTab,
    CloseTab,
    ForceCloseTab,
    OpenFileFinder,
    OpenCommandPalette,
    OpenFullTextSearch,
    OpenFind,
    OpenFindReplace,
    OpenVaultPicker,
    OpenLinkPicker,
    OpenDatePopover,
    RenameNote,
    SplitRight,
    FollowLink { split: bool },
    OpenExternalUrl,
    WindowFocusLeft,
    WindowFocusRight,
    WindowFocusUp,
    WindowFocusDown,
    WindowFocusNext,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandInfo {
    pub name: CommandName,
    pub label: String,
    pub shortcut: Option<String>,
}

impl CommandInfo {
    pub fn category(&self) -> &'static str {
        let name = self.name.as_str();
        if name.starts_with("task.") {
            return "Tasks";
        }
        if name.starts_with("file.") || name.starts_with("note.") || name.starts_with("vault.") {
            return "File";
        }
        if name.starts_with("edit.")
            || name.starts_with("format.")
            || name.starts_with("list.")
            || name == "view.source_mode"
            || name == "view.toggle_caret_shape"
        {
            return "Editor";
        }
        if name.starts_with("view.")
            || name.starts_with("agenda.")
            || name.starts_with("backlinks.")
            || name.starts_with("versions.")
            || name.starts_with("sidebar.")
            || name.starts_with("theme.")
        {
            return "View";
        }
        if name.starts_with("link.") || name.starts_with("date.") || name.starts_with("math.") {
            return "Insert";
        }
        if name.starts_with("window.") || name.starts_with("pane.") {
            return "Window";
        }
        if name.starts_with("search.") {
            return "Search";
        }
        if name.starts_with("vim.") {
            return "Vim";
        }
        "General"
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskCommand {
    Toggle,
    Cancel,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TaskTarget {
    Selection { count: Option<usize> },
    LineOf(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepeatCompletion {
    pub checkbox: Range<usize>,
    pub advanced: Vec<Range<usize>>,
    pub next: String,
}

pub fn repeat_completion_toast(completions: &[RepeatCompletion]) -> Option<String> {
    match completions {
        [] => None,
        [one] => Some(format!("Done · next {}", one.next)),
        many => Some(format!("Done · {} tasks advanced", many.len())),
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CommandResult {
    pub applied: Vec<AppliedEdit>,
    pub action: Option<CommandAction>,
    pub mutated: bool,
    pub saved: bool,
    pub repeat_completions: Vec<RepeatCompletion>,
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
            saved: false,
            repeat_completions: Vec::new(),
        }
    }

    pub fn edited(applied: Vec<AppliedEdit>) -> Self {
        let mutated = !applied.is_empty();
        Self {
            applied,
            action: None,
            mutated,
            saved: false,
            repeat_completions: Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct CommandRegistry {
    labels: BTreeMap<CommandName, String>,
    shortcuts: BTreeMap<CommandName, String>,
    today: Option<Date>,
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
            shortcuts: BTreeMap::new(),
            today: None,
        };
        let builtins: &[(&str, &str, Option<&str>)] = &[
            ("task.toggle", "Toggle task", Some("\u{2318}\u{21A9}")),
            (
                "task.cancel",
                "Cancel task",
                Some("\u{2325}\u{2318}\u{21A9}"),
            ),
            ("task.toggle_line", "Line \u{2194} task", Some("\u{2318}L")),
            (
                "task.toggle_bullet",
                "Line \u{2194} bullet",
                Some("\u{21E7}\u{2318}L"),
            ),
            ("file.new", "New note", Some("\u{2318}N")),
            ("file.new_folder", "New Folder", Some("\u{21E7}\u{2318}N")),
            (
                "file.delete",
                "Move Note to Trash\u{2026}",
                Some("\u{2318}\u{232B}"),
            ),
            ("file.reveal_in_finder", "Reveal in Finder", None),
            ("file.duplicate", "Duplicate Note", None),
            ("file.copy_path", "Copy Relative Path", None),
            ("file.copy_link", "Copy Link", None),
            ("settings.open", "Settings\u{2026}", Some("\u{2318},")),
            ("view.zoom_in", "Zoom In", Some("\u{2318}+")),
            ("view.zoom_out", "Zoom Out", Some("\u{2318}-")),
            ("view.zoom_reset", "Reset Zoom", Some("\u{2318}0")),
            ("tab.next", "Next Tab", Some("\u{21E7}\u{2318}]")),
            ("tab.prev", "Previous Tab", Some("\u{21E7}\u{2318}[")),
            (
                "tab.reopen_closed",
                "Reopen Closed Tab",
                Some("\u{21E7}\u{2318}T"),
            ),
            ("task.date_popover", "Set task date", None),
            ("link.insert", "Insert link", Some("\u{2318}K")),
            ("link.follow", "Follow link", None),
            ("link.follow_file", "Follow link", None),
            ("link.follow_split", "Follow link in split", None),
            ("link.open_external", "Open URL under cursor", None),
            ("file.rename", "Rename Note", Some("F2")),
            ("file.save", "Save file", Some("\u{2318}S")),
            ("file.reload", "Reload file", Some("\u{2318}R")),
            ("file.close", "Close tab", Some("\u{2318}W")),
            ("file.save_and_close", "Save and close tab", None),
            ("file.force_close", "Force close tab", None),
            ("finder.open", "Find file", Some("\u{2318}P")),
            ("palette.open", "Command palette", Some("\u{21E7}\u{2318}P")),
            ("search.open", "Full-text search", Some("\u{21E7}\u{2318}F")),
            ("search.find", "Find in Note", Some("\u{2318}F")),
            (
                "search.find_replace",
                "Find and Replace",
                Some("\u{2325}\u{2318}F"),
            ),
            ("format.bold", "Toggle Bold", Some("\u{2318}B")),
            ("format.italic", "Toggle Italic", Some("\u{2318}I")),
            ("format.code", "Toggle Inline Code", Some("\u{2318}`")),
            (
                "format.strikethrough",
                "Toggle Strikethrough",
                Some("\u{21E7}\u{2318}X"),
            ),
            (
                "vault.picker",
                "Open vault\u{2026}",
                Some("\u{21E7}\u{2318}O"),
            ),
            (
                "sidebar.toggle",
                "Toggle File Tree",
                Some("\u{2303}\u{2318}S"),
            ),
            ("sidebar.reveal", "Reveal Current Note", None),
            ("agenda.toggle", "Toggle Agenda", Some("\u{2318}J")),
            (
                "backlinks.toggle",
                "Toggle Backlinks",
                Some("\u{2325}\u{2318}B"),
            ),
            ("workspace.split_right", "Split right", Some("\u{2318}\\")),
            ("window.focus_left", "Focus pane left", None),
            ("window.focus_right", "Focus pane right", None),
            ("window.focus_up", "Focus pane up", None),
            ("window.focus_down", "Focus pane down", None),
            ("window.focus_next", "Cycle pane focus", None),
            (
                "versions.toggle",
                "Toggle Previous Versions",
                Some("\u{2325}\u{2318}H"),
            ),
            ("theme.toggle", "Toggle Dark Mode", None),
            ("view.toggle_vim", "Toggle Vim mode", None),
            ("vim.import_config", "Import .vimrc config", None),
            (
                "view.source_mode",
                "Toggle Source Mode",
                Some("\u{2325}\u{2318}U"),
            ),
            (
                "view.toggle_caret_shape",
                "Toggle caret shape",
                Some("\u{21E7}\u{2318}B"),
            ),
            ("edit.undo", "Undo", Some("\u{2318}Z")),
            ("edit.redo", "Redo", Some("\u{21E7}\u{2318}Z")),
        ];
        for &(name, label, shortcut) in builtins {
            if let Ok(cmd) = CommandName::new(name) {
                registry.labels.insert(cmd.clone(), label.to_owned());
                if let Some(shortcut) = shortcut {
                    registry.shortcuts.insert(cmd, shortcut.to_owned());
                }
            }
        }
        registry
    }

    pub fn set_today(&mut self, today: Date) {
        self.today = Some(today);
    }

    pub fn register(&mut self, name: CommandName, label: impl Into<String>) {
        self.labels.insert(name, label.into());
    }

    pub fn register_with_shortcut(
        &mut self,
        name: CommandName,
        label: impl Into<String>,
        shortcut: impl Into<String>,
    ) {
        self.labels.insert(name.clone(), label.into());
        self.shortcuts.insert(name, shortcut.into());
    }

    pub fn shortcut(&self, name: &CommandName) -> Option<&str> {
        self.shortcuts.get(name).map(String::as_str)
    }

    pub fn entries(&self) -> Vec<CommandInfo> {
        self.labels
            .iter()
            .map(|(name, label)| CommandInfo {
                name: name.clone(),
                label: label.clone(),
                shortcut: self.shortcuts.get(name).cloned(),
            })
            .collect()
    }

    pub fn names(&self) -> impl Iterator<Item = &CommandName> {
        self.labels.keys()
    }

    pub fn execute(&self, invocation: &Invocation, state: &mut EditorState) -> CommandResult {
        match invocation.name.as_str() {
            "task.toggle" => self.execute_task(
                TaskCommand::Toggle,
                TaskTarget::Selection {
                    count: invocation.count.map(|n| n.get()),
                },
                state,
            ),
            "task.cancel" => self.execute_task(
                TaskCommand::Cancel,
                TaskTarget::Selection {
                    count: invocation.count.map(|n| n.get()),
                },
                state,
            ),
            "task.toggle_line" => toggle_line_kind(Kind::Task, invocation, state),
            "task.toggle_bullet" => toggle_line_kind(Kind::Bullet, invocation, state),
            "file.new" => CommandResult::action(CommandAction::NewNote),
            "file.new_folder" => CommandResult::action(CommandAction::NewFolder),
            "file.delete" => CommandResult::action(CommandAction::DeleteEntry),
            "file.reveal_in_finder" => CommandResult::action(CommandAction::RevealInFinder),
            "file.duplicate" => CommandResult::action(CommandAction::DuplicateNote),
            "file.copy_path" => CommandResult::action(CommandAction::CopyRelativePath),
            "file.copy_link" => CommandResult::action(CommandAction::CopyLink),
            "settings.open" => CommandResult::action(CommandAction::OpenSettings),
            "view.zoom_in" => CommandResult::action(CommandAction::ZoomIn),
            "view.zoom_out" => CommandResult::action(CommandAction::ZoomOut),
            "view.zoom_reset" => CommandResult::action(CommandAction::ResetZoom),
            "tab.next" => CommandResult::action(CommandAction::NextTab),
            "tab.prev" => CommandResult::action(CommandAction::PrevTab),
            "tab.reopen_closed" => CommandResult::action(CommandAction::ReopenClosedTab),
            "task.date_popover" => CommandResult::action(CommandAction::OpenDatePopover),
            "link.insert" => CommandResult::action(CommandAction::OpenLinkPicker),
            "link.follow" | "link.follow_file" => {
                CommandResult::action(CommandAction::FollowLink { split: false })
            }
            "link.follow_split" => CommandResult::action(CommandAction::FollowLink { split: true }),
            "link.open_external" => CommandResult::action(CommandAction::OpenExternalUrl),
            "file.rename" => CommandResult::action(CommandAction::RenameNote),
            "file.save" => {
                let mut result = CommandResult::noop();
                if state.save().is_ok() {
                    result.saved = true;
                }
                result
            }
            "file.reload" => match state.reload_from_disk_with_edits() {
                Ok(Some(applied)) => CommandResult::edited(applied),
                _ => CommandResult::noop(),
            },
            "file.close" => {
                if state.conflict().is_some() {
                    state.set_status_message(CONFLICTED_CLOSE);
                    return CommandResult::noop();
                }
                if state.is_deleted_on_disk() {
                    state.set_status_message(DELETED_CLOSE);
                    return CommandResult::noop();
                }
                if state.is_dirty() && state.file_path().is_some() {
                    match state.save() {
                        Ok(_) => CommandResult::action(CommandAction::CloseTab),
                        Err(_) => CommandResult::noop(),
                    }
                } else {
                    CommandResult::action(CommandAction::CloseTab)
                }
            }
            "file.save_and_close" => match state.save() {
                Ok(_) => {
                    let mut result = CommandResult::action(CommandAction::CloseTab);
                    result.saved = true;
                    result
                }
                Err(_) => CommandResult::noop(),
            },
            "file.force_close" => CommandResult::action(CommandAction::ForceCloseTab),
            "finder.open" => CommandResult::action(CommandAction::OpenFileFinder),
            "palette.open" => CommandResult::action(CommandAction::OpenCommandPalette),
            "search.open" => CommandResult::action(CommandAction::OpenFullTextSearch),
            "search.find" => CommandResult::action(CommandAction::OpenFind),
            "search.find_replace" => CommandResult::action(CommandAction::OpenFindReplace),
            "format.bold" => match state.toggle_inline_format("**") {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            "format.italic" => match state.toggle_inline_format("*") {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            "format.code" => match state.toggle_inline_format("`") {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            "format.strikethrough" => match state.toggle_inline_format("~~") {
                Some(applied) => CommandResult::edited(applied),
                None => CommandResult::noop(),
            },
            "vault.picker" => CommandResult::action(CommandAction::OpenVaultPicker),
            "sidebar.toggle" => CommandResult::action(CommandAction::ToggleSidebar),
            "sidebar.reveal" => CommandResult::action(CommandAction::RevealCurrentNote),
            "agenda.toggle" => CommandResult::action(CommandAction::ToggleAgenda),
            "backlinks.toggle" => CommandResult::action(CommandAction::ToggleBacklinks),
            "workspace.split_right" => CommandResult::action(CommandAction::SplitRight),
            "window.focus_left" => CommandResult::action(CommandAction::WindowFocusLeft),
            "window.focus_right" => CommandResult::action(CommandAction::WindowFocusRight),
            "window.focus_up" => CommandResult::action(CommandAction::WindowFocusUp),
            "window.focus_down" => CommandResult::action(CommandAction::WindowFocusDown),
            "window.focus_next" => CommandResult::action(CommandAction::WindowFocusNext),
            "versions.toggle" => CommandResult::action(CommandAction::ToggleVersions),
            "theme.toggle" => CommandResult::action(CommandAction::ToggleTheme),
            "view.toggle_vim" => CommandResult::action(CommandAction::ToggleVim),
            "vim.import_config" => CommandResult::action(CommandAction::ImportVimConfig),
            "view.source_mode" => CommandResult::action(CommandAction::ToggleSourceMode),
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

impl CommandRegistry {
    pub fn execute_task_at(
        &self,
        command: TaskCommand,
        offset: usize,
        state: &mut EditorState,
    ) -> CommandResult {
        self.execute_task(command, TaskTarget::LineOf(offset), state)
    }

    fn execute_task(
        &self,
        command: TaskCommand,
        target: TaskTarget,
        state: &mut EditorState,
    ) -> CommandResult {
        execute_task_command(state, target, command, self.today)
    }
}

impl CommandCatalogue for CommandRegistry {
    fn label(&self, name: &CommandName) -> Option<String> {
        self.labels.get(name).cloned()
    }
}

fn toggle_line_kind(kind: Kind, invocation: &Invocation, state: &mut EditorState) -> CommandResult {
    let Some(content) = state.content() else {
        return CommandResult::noop();
    };
    let lines = spanned_lines(
        content,
        state.selection(),
        invocation.count.map(|n| n.get()),
    );
    match toggle_lines(state, kind, lines) {
        Some(applied) => CommandResult::edited(applied),
        None => CommandResult::noop(),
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

fn push_done_removals(
    edits: &mut Vec<Edit>,
    text: &str,
    line_content: &std::ops::Range<usize>,
    done_spans: &[Span],
) {
    for done_span in done_spans {
        let remove_start = if done_span.start > line_content.start
            && text.as_bytes().get(done_span.start - 1) == Some(&b' ')
        {
            done_span.start - 1
        } else {
            done_span.start
        };
        let remove_end = if remove_start == done_span.start
            && done_span.end < line_content.end
            && text.as_bytes().get(done_span.end) == Some(&b' ')
        {
            done_span.end + 1
        } else {
            done_span.end
        };
        edits.push(Edit::new(remove_start..remove_end, ""));
    }
}

fn execute_task_command(
    state: &mut EditorState,
    target: TaskTarget,
    command: TaskCommand,
    today: Option<Date>,
) -> CommandResult {
    if state.is_read_only() {
        state.set_status_message("Buffer is read-only");
        return CommandResult::noop();
    }
    let Some(content) = state.content() else {
        return CommandResult::noop();
    };
    let text = content.text();
    let line_span = match target {
        TaskTarget::Selection { count } => spanned_lines(content, state.selection(), count),
        TaskTarget::LineOf(offset) => match content.line_column(offset) {
            Ok((line, _)) => line..=line,
            Err(_) => return CommandResult::noop(),
        },
    };

    let mut edits: Vec<Edit> = Vec::new();
    let mut completions: Vec<PendingCompletion> = Vec::new();
    let mut unplaced: Vec<(usize, Date)> = Vec::new();
    let mut unplaced_completions: Vec<usize> = Vec::new();

    for block in state.document().blocks() {
        for idx in block.preorder() {
            let node = &block[idx];
            if let BlockKind::ListItem(item) = &node.kind
                && let Some(task) = item.task
                && let Ok((task_line, _)) = content.line_column(task.checkbox.start)
                && line_span.contains(&task_line)
            {
                let line_content = task_line_range(&text, task);
                let tokens = task_line_tokens(&block, &text, line_content.clone());
                match (command, task.state) {
                    (TaskCommand::Cancel, TaskState::Open | TaskState::Done) => {
                        edits.push(Edit::new(task.checkbox.start..task.checkbox.end, "[-]"));
                        push_done_removals(&mut edits, &text, &line_content, &tokens.done_spans);
                    }
                    (TaskCommand::Toggle, TaskState::Open) => {
                        if let Some(rule) = tokens.repeat {
                            let dates = TaskDates {
                                sched: tokens.sched.as_ref().and_then(|(_, s)| parse_date(s).ok()),
                                due: tokens.due.as_ref().and_then(|(_, s)| parse_date(s).ok()),
                            };
                            let Some(today) = today else {
                                state.set_status_message(
                                    "Cannot complete a repeat: today's date is unknown",
                                );
                                return CommandResult::noop();
                            };
                            let next = match advance(dates, rule, today) {
                                Ok(next) => next,
                                Err(err) => {
                                    state.set_status_message(err.to_string());
                                    return CommandResult::noop();
                                }
                            };
                            let mut advanced = Vec::new();
                            match (tokens.sched, next.sched) {
                                (Some((span, _)), Some(new_sched)) => {
                                    advanced.push((span.start, 0));
                                    edits.push(Edit::new(
                                        span.start..span.end,
                                        format!("@sched({})", format_date(new_sched)),
                                    ));
                                }
                                (None, Some(new_sched)) => {
                                    unplaced.push((line_content.start, new_sched));
                                    unplaced_completions.push(completions.len());
                                }
                                _ => {}
                            }
                            if let (Some((span, _)), Some(new_due)) = (tokens.due, next.due) {
                                advanced.push((span.start, 0));
                                edits.push(Edit::new(
                                    span.start..span.end,
                                    format!("@due({})", format_date(new_due)),
                                ));
                            }
                            if let Some(placement) = next.placement() {
                                completions.push(PendingCompletion {
                                    checkbox: task.checkbox.start..task.checkbox.end,
                                    advanced,
                                    next: format_date(placement),
                                });
                            }
                        } else {
                            edits.push(Edit::new(task.checkbox.start..task.checkbox.end, "[x]"));
                        }
                    }
                    (TaskCommand::Toggle, TaskState::Done | TaskState::Cancelled)
                    | (TaskCommand::Cancel, TaskState::Cancelled) => {
                        edits.push(Edit::new(task.checkbox.start..task.checkbox.end, "[ ]"));
                        push_done_removals(&mut edits, &text, &line_content, &tokens.done_spans);
                    }
                }
            }
        }
    }

    if let Some(today) = today
        && !unplaced.is_empty()
    {
        match place_scheds(&text, &unplaced, today) {
            Ok(places) => {
                for ((at, (_, date)), index) in
                    places.into_iter().zip(unplaced).zip(unplaced_completions)
                {
                    completions[index].advanced.push((at, 1));
                    edits.push(Edit::new(at..at, format!(" {}", sched_token(date))));
                }
            }
            Err(reason) => {
                state.set_status_message(reason);
                return CommandResult::noop();
            }
        }
    }

    if edits.is_empty() {
        return CommandResult::noop();
    }
    edits.sort_by_key(|e| (e.range.start, e.range.end));
    edits.dedup_by(|a, b| a.range == b.range);

    let applied = match target {
        TaskTarget::Selection { .. } => state.replace_ranges_with_edits(&edits),
        TaskTarget::LineOf(_) => state.replace_ranges_preserving_selection(&edits),
    };
    let Some(applied) = applied else {
        return CommandResult::noop();
    };
    let mut result = CommandResult::edited(applied);
    result.repeat_completions = completions
        .into_iter()
        .map(|pending| pending.resolve(&edits))
        .collect();
    if let Some(toast) = repeat_completion_toast(&result.repeat_completions) {
        state.set_status_message(toast);
    }
    result
}

struct PendingCompletion {
    checkbox: Range<usize>,
    advanced: Vec<(usize, usize)>,
    next: String,
}

impl PendingCompletion {
    fn resolve(self, edits: &[Edit]) -> RepeatCompletion {
        let shift = |offset: usize| -> usize {
            edits
                .iter()
                .filter(|e| e.range.start < offset && e.range.end <= offset)
                .fold(offset, |at, e| at + e.text.len() - e.range.len())
        };
        let advanced = self
            .advanced
            .iter()
            .filter_map(|&(start, lead)| {
                let edit = edits.iter().find(|e| e.range.start == start)?;
                let new_start = shift(start) + lead;
                Some(new_start..new_start + edit.text.len() - lead)
            })
            .collect();
        RepeatCompletion {
            checkbox: shift(self.checkbox.start)..shift(self.checkbox.end),
            advanced,
            next: self.next,
        }
    }
}
