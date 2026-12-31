use std::env;
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};

use anthology_layout::{CaretShape, Layout};
use anthology_parse::Span;
use anthology_text::{
    AppliedEdit, Bias, Edit, Loaded, Selection, SelectionKind, TextBuffer, VisualKind, map_offset,
};
use anthology_vim::{
    BufferEffect, CommandName, ConfigError, Context, Continuation, Effect, Engine, Input, Key,
    KeyCode, KeyMapping, Location, MapMode, MapTarget, Mode, Modifiers, NoteId, Operator,
    RecordedChange, VimConfig, VimEngine, clamp_normal_caret, parse_key_sequence, snap_grapheme,
};
use gpui::Keystroke;

use crate::command_registry::{CommandAction, CommandRegistry, RepeatCompletion};
use crate::editor_state::EditorState;
use crate::layout_adapter::VimLayoutAdapter;
use crate::list_editing::{continue_at_caret, replay_typed};
use crate::math_snippets::{SnippetStack, SnippetTabOutcome};

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct VimStepReport {
    pub consumed: bool,
    pub actions: Vec<CommandAction>,
    pub jump: Option<Location>,
    pub open_file: Option<(String, bool)>,
    pub mutated: bool,
    pub saved: bool,
    pub repeat_completions: Vec<RepeatCompletion>,
}

pub struct VimHost {
    engine: VimEngine,
    registry: CommandRegistry,
    enabled: bool,
    note_id: NoteId,
    config_warnings: Vec<String>,
    last_config_error: Option<String>,
    empty_fallback: TextBuffer,
    snippets: SnippetStack,
    insert_session_range: Option<Range<usize>>,
    insert_session_used_snippet: bool,
    last_snippet_replay: Option<String>,
}

impl Default for VimHost {
    fn default() -> Self {
        Self::new()
    }
}

impl VimHost {
    pub fn new() -> Self {
        Self::with_config(VimConfig::default())
    }

    pub fn with_config(mut config: VimConfig) -> Self {
        let registry = CommandRegistry::new();
        apply_default_bindings(&mut config);
        let enabled = config.enabled;
        let engine = VimEngine::new(config);
        Self {
            engine,
            registry,
            enabled,
            note_id: NoteId(1),
            config_warnings: Vec::new(),
            last_config_error: None,
            empty_fallback: empty_buffer(),
            snippets: SnippetStack::new(),
            insert_session_range: None,
            insert_session_used_snippet: false,
            last_snippet_replay: None,
        }
    }

    pub fn from_toml(src: &str) -> Result<Self, ConfigError> {
        let registry = CommandRegistry::new();
        let loaded = VimConfig::parse_toml(src, Some(&registry))?;
        let mut config = loaded.config;
        apply_default_bindings(&mut config);
        let enabled = config.enabled;
        let engine = VimEngine::new(config);
        Ok(Self {
            engine,
            registry,
            enabled,
            note_id: NoteId(1),
            config_warnings: loaded.warnings,
            last_config_error: None,
            empty_fallback: empty_buffer(),
            snippets: SnippetStack::new(),
            insert_session_range: None,
            insert_session_used_snippet: false,
            last_snippet_replay: None,
        })
    }

    pub fn from_config_file(path: &Path) -> Self {
        match fs::read_to_string(path) {
            Ok(src) => match Self::from_toml(&src) {
                Ok(host) => host,
                Err(err) => {
                    let mut host = Self::new();
                    host.last_config_error = Some(format!("Vim config error: {err}"));
                    host
                }
            },
            Err(_) => Self::new(),
        }
    }

    pub fn default_config_path() -> Option<PathBuf> {
        let home = env::var_os("HOME")?;
        Some(
            PathBuf::from(home)
                .join("Library")
                .join("Application Support")
                .join("Anthology")
                .join("config.toml"),
        )
    }

    pub fn load_default_config() -> Self {
        match Self::default_config_path() {
            Some(path) if path.exists() => Self::from_config_file(&path),
            _ => Self::new(),
        }
    }

    pub fn reload_toml(&mut self, src: &str) -> Result<Vec<String>, ConfigError> {
        match VimConfig::parse_toml(src, Some(&self.registry)) {
            Ok(loaded) => {
                let mut config = loaded.config;
                apply_default_bindings(&mut config);
                self.enabled = config.enabled;
                self.engine.set_config(config);
                self.config_warnings = loaded.warnings.clone();
                self.last_config_error = None;
                Ok(loaded.warnings)
            }
            Err(err) => {
                self.last_config_error = Some(format!("Vim config error: {err}"));
                Err(err)
            }
        }
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled
    }

    pub fn set_enabled(&mut self, enabled: bool, state: &mut EditorState) {
        if self.enabled == enabled {
            return;
        }
        self.enabled = enabled;
        if enabled {
            let mut config = self.engine.config().clone();
            config.enabled = true;
            self.engine = VimEngine::new(config);
            state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
            let head = state.selection().head;
            state.set_caret(head);
            state.set_status_message("");
        } else {
            if state.is_undo_session_open() {
                state.close_undo_session();
            }
            let sel = state.selection();
            if sel.kind != SelectionKind::Exclusive {
                state.set_caret(sel.head);
            }
            state.set_caret_shape(CaretShape::Bar);
            state.set_status_message("");
        }
    }

    pub fn toggle_enabled(&mut self, state: &mut EditorState) -> bool {
        let next = !self.enabled;
        self.set_enabled(next, state);
        next
    }

    pub fn note_id(&self) -> NoteId {
        self.note_id
    }

    pub fn set_note_id(&mut self, note_id: NoteId) {
        self.note_id = note_id;
    }

    pub fn engine(&self) -> &VimEngine {
        &self.engine
    }

    pub fn engine_mut(&mut self) -> &mut VimEngine {
        &mut self.engine
    }

    pub fn registry(&self) -> &CommandRegistry {
        &self.registry
    }

    pub fn registry_mut(&mut self) -> &mut CommandRegistry {
        &mut self.registry
    }

    pub fn config_warnings(&self) -> &[String] {
        &self.config_warnings
    }

    pub fn last_config_error(&self) -> Option<&str> {
        self.last_config_error.as_deref()
    }

    pub fn mode(&self) -> Mode {
        self.engine.mode()
    }

    pub fn enter_visual(&mut self, kind: VisualKind, state: &mut EditorState) -> bool {
        if !self.enabled {
            return false;
        }
        let Some(selection) = self.engine.enter_visual(kind, state.selection()) else {
            return false;
        };
        state.set_vim_selection(selection);
        state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
        true
    }

    pub fn leave_visual(&mut self, at: usize, state: &mut EditorState) -> bool {
        if !self.enabled {
            return false;
        }
        let Some(selection) = self.engine.leave_visual(at) else {
            return false;
        };
        state.set_vim_selection(selection);
        state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
        true
    }

    pub fn mode_label(&self) -> &'static str {
        match self.engine.mode() {
            Mode::Normal | Mode::OperatorPending => "NORMAL",
            Mode::Insert => "INSERT",
            Mode::Visual(VisualKind::Char) => "VISUAL",
            Mode::Visual(VisualKind::Line) => "V-LINE",
            Mode::Visual(VisualKind::Block { .. }) => "V-BLOCK",
            Mode::Replace => "REPLACE",
            Mode::Search => "SEARCH",
            Mode::CommandLine => "COMMAND",
        }
    }

    pub fn caret_shape_for_mode(mode: Mode) -> CaretShape {
        match mode {
            Mode::Normal | Mode::Visual(_) | Mode::OperatorPending => CaretShape::Block,
            Mode::Replace => CaretShape::Underline,
            Mode::Insert | Mode::Search | Mode::CommandLine => CaretShape::Bar,
        }
    }

    pub fn pending_display(&self) -> String {
        self.engine
            .pending()
            .iter()
            .map(Key::to_string)
            .collect::<String>()
    }

    pub fn command_line_display(&self) -> Option<String> {
        if self.engine.confirm_active() {
            return Some("replace (y/n/a/q/l)?".to_owned());
        }
        match self.engine.mode() {
            Mode::CommandLine => Some(format!(":{}", self.engine.command_line())),
            Mode::Search => Some(format!("/{}", self.engine.command_line())),
            _ => None,
        }
    }

    pub fn continuations(
        &self,
        state: &EditorState,
        layout: &Layout,
        diagnostics: &[Span],
    ) -> Vec<Continuation> {
        if !self.enabled {
            return Vec::new();
        }
        let adapter = VimLayoutAdapter::new(layout);
        let text = state.content().unwrap_or(&self.empty_fallback);
        let ctx = Context {
            text,
            document: state.document(),
            selection: state.selection(),
            layout: &adapter,
            commands: &self.registry,
            diagnostics,
            note: self.note_id,
            read_only: state.is_read_only(),
        };
        self.engine.continuations(&ctx)
    }

    pub fn notify_edited(&mut self, applied: &[AppliedEdit]) {
        if applied.is_empty() {
            return;
        }
        self.snippets.on_edited(applied);
        self.notify_engine_edited(applied);
    }

    fn notify_engine_edited(&mut self, applied: &[AppliedEdit]) {
        if applied.is_empty() {
            return;
        }
        if let Some(range) = &mut self.insert_session_range {
            let start = map_offset(applied, range.start, Bias::Before);
            let end = map_offset(applied, range.end, Bias::After);
            *range = start..end.max(start);
        }
        let engine = std::mem::take(&mut self.engine);
        self.engine = engine.edited(applied);
    }

    pub fn snippet_session_active(&self) -> bool {
        self.snippets.is_active()
    }

    pub fn mark_insert_session_external_edit(&mut self) {
        if self.enabled && self.engine.mode() == Mode::Insert {
            self.insert_session_used_snippet = true;
        }
    }

    pub fn settle_normal_caret(&self, state: &mut EditorState) {
        if !self.enabled || self.engine.mode() != Mode::Normal {
            return;
        }
        let Some(content) = state.content() else {
            return;
        };
        let head = state.selection().head;
        let caret = clamp_normal_caret(content, head);
        if caret != head || state.selection().anchor != head {
            state.set_caret(caret);
        }
    }

    pub fn reset_to_normal(&mut self, state: &mut EditorState) {
        if state.is_undo_session_open() {
            state.close_undo_session();
        }
        self.snippets.clear();
        self.insert_session_range = None;
        self.insert_session_used_snippet = false;
        if self.enabled {
            if self.engine.mode() != Mode::Normal
                || !self.engine.pending().is_empty()
                || self.engine.confirm_active()
            {
                let config = self.engine.config().clone();
                let registers = self.engine.registers().clone();
                let jumplist = self.engine.jumplist().clone();
                let mut fresh = VimEngine::new(config);
                *fresh.registers_mut() = registers;
                *fresh.jumplist_mut() = jumplist;
                self.engine = fresh;
            }
            state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
            let sel = state.selection();
            if sel.kind != SelectionKind::Exclusive {
                state.set_caret(sel.head);
            }
        }
    }

    fn typed_line_break(&self, input: &Input, state: &EditorState) -> Option<Edit> {
        let Input::Key(key) = input else {
            return None;
        };
        if !self.enabled
            || self.engine.mode() != Mode::Insert
            || key.code() != KeyCode::Enter
            || key.modifiers() != Modifiers::NONE
        {
            return None;
        }
        let content = state.content()?;
        let at = snap_grapheme(content, state.selection().head);
        Some(Edit::new(at..at, content.line_ending().as_str()))
    }

    fn replayed_typing(&self, input: &Input) -> Option<String> {
        let Input::Key(key) = input else {
            return None;
        };
        if !self.enabled
            || self.engine.mode() != Mode::Normal
            || key.code() != KeyCode::Char('.')
            || key.modifiers() != Modifiers::NONE
        {
            return None;
        }
        match self.engine.last_change()? {
            RecordedChange::Insert { text }
            | RecordedChange::ChangeExtent { text, .. }
            | RecordedChange::Visual {
                op: Operator::Change,
                text,
                ..
            }
            | RecordedChange::Replace { text, .. } => Some(text.clone()),
            RecordedChange::OperatorTextObject {
                replacement: Some(text),
                ..
            }
            | RecordedChange::OperatorWord {
                replacement: Some(text),
                ..
            } => Some(text.clone()),
            _ => None,
        }
        .filter(|text| text.contains(['\r', '\n']))
    }

    pub fn step(
        &mut self,
        input: Input,
        state: &mut EditorState,
        layout: &Layout,
        diagnostics: &[Span],
    ) -> VimStepReport {
        let was_insert = self.engine.mode() == Mode::Insert;
        let mut input = input;

        if self.enabled
            && was_insert
            && state.selected_range().is_empty()
            && let Input::Key(key) = &input
            && key.code() == KeyCode::Tab
        {
            if key.modifiers() == Modifiers::NONE {
                match self.snippets.try_tab(state) {
                    SnippetTabOutcome::Expanded { applied, .. } => {
                        self.notify_engine_edited(&applied);
                        self.insert_session_used_snippet = true;
                        state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
                        return VimStepReport {
                            consumed: true,
                            mutated: true,
                            ..VimStepReport::default()
                        };
                    }
                    SnippetTabOutcome::Jumped { .. } => {
                        self.insert_session_used_snippet = true;
                        state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
                        return VimStepReport {
                            consumed: true,
                            ..VimStepReport::default()
                        };
                    }
                    SnippetTabOutcome::NotHandled => {}
                }
            } else if key.modifiers()
                == (Modifiers {
                    ctrl: false,
                    alt: false,
                    shift: true,
                })
                && self.snippets.try_shift_tab(state).is_some()
            {
                state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
                return VimStepReport {
                    consumed: true,
                    ..VimStepReport::default()
                };
            }
        }

        if self.enabled
            && self.engine.mode() == Mode::Normal
            && self.engine.pending().is_empty()
            && let Input::Key(key) = &input
            && key.code() == KeyCode::Char('.')
            && key.modifiers() == Modifiers::NONE
            && let Some(replay) = self.last_snippet_replay.clone()
        {
            if !state.is_read_only() {
                let at = state
                    .content()
                    .map_or(0, |c| snap_grapheme(c, state.selection().head));
                if let Some(applied) = state.replace_range_with_edits(at..at, &replay) {
                    let end = at + replay.len();
                    let final_caret = state
                        .content()
                        .and_then(|c| c.prev_grapheme_boundary(end).ok().flatten())
                        .filter(|&prev| prev >= at)
                        .unwrap_or(at);
                    state.set_caret(final_caret);
                    self.notify_edited(&applied);
                    state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
                    return VimStepReport {
                        consumed: true,
                        mutated: true,
                        ..VimStepReport::default()
                    };
                }
            }
            return VimStepReport {
                consumed: true,
                ..VimStepReport::default()
            };
        }

        if let Some(over) = over_selection(&input, self.engine.mode())
            && self.enabled
            && state.selection().kind == SelectionKind::Exclusive
            && !state.selected_range().is_empty()
        {
            let range = state.selected_range();
            if !state.is_read_only()
                && let Some(content) = state.content()
            {
                self.engine
                    .note_typed_over_selection(content, range.clone());
            }
            let mutated = match state.replace_range_with_edits(range, "") {
                Some(applied) => {
                    self.notify_edited(&applied);
                    true
                }
                None => false,
            };
            match over {
                OverSelection::ThenEngine(next) if mutated => input = next,
                _ => {
                    state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
                    return VimStepReport {
                        consumed: true,
                        mutated,
                        ..VimStepReport::default()
                    };
                }
            }
        }
        let mut line_break = self.typed_line_break(&input, state);
        let mut replayed = self.replayed_typing(&input);
        let mut skip_select = false;
        let adapter = VimLayoutAdapter::new(layout);
        let outcome = {
            let text = state.content().unwrap_or(&self.empty_fallback);
            let ctx = Context {
                text,
                document: state.document(),
                selection: state.selection(),
                layout: &adapter,
                commands: &self.registry,
                diagnostics,
                note: self.note_id,
                read_only: state.is_read_only(),
            };
            let engine = std::mem::take(&mut self.engine);
            engine.step(input, &ctx)
        };
        self.engine = outcome.engine;

        let mut report = VimStepReport {
            consumed: outcome.consumed,
            actions: Vec::new(),
            jump: None,
            open_file: None,
            mutated: false,
            saved: false,
            repeat_completions: Vec::new(),
        };

        for effect in outcome.effects {
            match effect {
                Effect::Buffer(buf_effect) => match buf_effect {
                    BufferEffect::Replace(edits) => {
                        let continued = match edits.as_slice() {
                            [edit] if line_break.as_ref() == Some(edit) => {
                                line_break = None;
                                continue_at_caret(state)
                            }
                            [edit] if replayed.as_deref() == Some(edit.text.as_str()) => {
                                replayed = None;
                                replay_typed(state, edit)
                            }
                            _ => None,
                        };
                        if let Some(applied) = continued {
                            self.notify_edited(&applied);
                            report.mutated = true;
                            skip_select = true;
                        } else if state.is_read_only() {
                            state.set_status_message("Buffer is read-only");
                        } else if let Some(applied) = state.replace_ranges_with_edits(&edits) {
                            self.notify_edited(&applied);
                            report.mutated = true;
                        }
                    }
                    BufferEffect::OpenUndoSession => {
                        state.open_undo_session();
                    }
                    BufferEffect::CloseUndoSession => {
                        state.close_undo_session();
                    }
                    BufferEffect::Undo => {
                        if let Some(applied) = state.undo_with_edits() {
                            self.notify_edited(&applied);
                            report.mutated = true;
                        }
                    }
                    BufferEffect::Redo => {
                        if let Some(applied) = state.redo_with_edits() {
                            self.notify_edited(&applied);
                            report.mutated = true;
                        }
                    }
                },
                Effect::Select(_) if skip_select => {
                    skip_select = false;
                }
                Effect::Select(selection) => {
                    state.set_vim_selection(selection);
                }
                Effect::Scroll { first } => {
                    state.scroll_to_visual_line(layout, first.start);
                }
                Effect::Jump(loc) => {
                    if loc.note == self.note_id {
                        state.set_caret(loc.offset);
                    }
                    report.jump = Some(loc);
                }
                Effect::Run(invocation) => {
                    let result = self.registry.execute(&invocation, state);
                    self.settle_normal_caret(state);
                    if !result.applied.is_empty() {
                        self.notify_edited(&result.applied);
                    }
                    if result.mutated {
                        report.mutated = true;
                    }
                    if result.saved {
                        report.saved = true;
                    }
                    if let Some(action) = result.action {
                        report.actions.push(action);
                    }
                    report.repeat_completions.extend(result.repeat_completions);
                }
                Effect::OpenFile { path, split } => {
                    report.open_file = Some((path, split));
                }
            }
        }

        let now_insert = self.engine.mode() == Mode::Insert;
        if !was_insert && now_insert {
            let at = state.selection().head;
            self.insert_session_range = Some(at..at);
            self.insert_session_used_snippet = false;
        } else if was_insert && !now_insert {
            if self.insert_session_used_snippet {
                self.last_snippet_replay = self
                    .insert_session_range
                    .clone()
                    .and_then(|range| state.content()?.slice(range).ok())
                    .filter(|s| !s.is_empty());
            } else if report.mutated {
                self.last_snippet_replay = None;
            }
            self.insert_session_range = None;
            self.insert_session_used_snippet = false;
            self.snippets.clear();
        } else if now_insert {
            self.snippets.on_cursor_moved(state.selection().head);
        } else if report.mutated {
            self.last_snippet_replay = None;
        }

        state.set_caret_shape(Self::caret_shape_for_mode(self.engine.mode()));
        report
    }

    pub fn translate_keystroke(keystroke: &Keystroke) -> Option<Key> {
        if keystroke.modifiers.platform || keystroke.modifiers.function {
            return None;
        }
        let ctrl = keystroke.modifiers.control;
        let alt = keystroke.modifiers.alt;
        let shift = keystroke.modifiers.shift;

        let named = match keystroke.key.as_str() {
            "escape" => Some(KeyCode::Esc),
            "enter" => Some(KeyCode::Enter),
            "tab" => Some(KeyCode::Tab),
            "backspace" => Some(KeyCode::Backspace),
            "delete" => Some(KeyCode::Delete),
            "up" => Some(KeyCode::Up),
            "down" => Some(KeyCode::Down),
            "left" => Some(KeyCode::Left),
            "right" => Some(KeyCode::Right),
            "home" => Some(KeyCode::Home),
            "end" => Some(KeyCode::End),
            "pageup" => Some(KeyCode::PageUp),
            "pagedown" => Some(KeyCode::PageDown),
            other => other
                .strip_prefix('f')
                .and_then(|num| num.parse::<u8>().ok())
                .filter(|n| (1..=24).contains(n))
                .map(KeyCode::Function),
        };

        if let Some(code) = named {
            return Key::new(code, Modifiers { ctrl, alt, shift }).ok();
        }

        if keystroke.key == "space" {
            return Key::new(
                KeyCode::Char(' '),
                Modifiers {
                    ctrl,
                    alt,
                    shift: false,
                },
            )
            .ok();
        }

        if ctrl {
            let mut chars = keystroke.key.chars();
            if let (Some(ch), None) = (chars.next(), chars.next()) {
                let lowered = ch.to_ascii_lowercase();
                return Key::new(
                    KeyCode::Char(lowered),
                    Modifiers {
                        ctrl: true,
                        alt,
                        shift: false,
                    },
                )
                .ok();
            }
            return None;
        }

        if !alt && let Some(ref key_char) = keystroke.key_char {
            let mut chars = key_char.chars();
            if let (Some(ch), None) = (chars.next(), chars.next())
                && !ch.is_control()
            {
                return Key::new(
                    KeyCode::Char(ch),
                    Modifiers {
                        ctrl: false,
                        alt: false,
                        shift: false,
                    },
                )
                .ok();
            }
        }

        let mut chars = keystroke.key.chars();
        if let (Some(ch), None) = (chars.next(), chars.next())
            && !ch.is_control()
        {
            let folded = if shift { ch.to_ascii_uppercase() } else { ch };
            return Key::new(
                KeyCode::Char(folded),
                Modifiers {
                    ctrl: false,
                    alt,
                    shift: false,
                },
            )
            .ok();
        }

        if alt && let Some(ref key_char) = keystroke.key_char {
            let mut chars = key_char.chars();
            if let (Some(ch), None) = (chars.next(), chars.next())
                && !ch.is_control()
            {
                return Key::new(
                    KeyCode::Char(ch),
                    Modifiers {
                        ctrl: false,
                        alt: true,
                        shift: false,
                    },
                )
                .ok();
            }
        }

        None
    }

    pub fn should_route_to_vim_key_down(&self, keystroke: &Keystroke) -> bool {
        if !self.enabled || keystroke.modifiers.platform || keystroke.modifiers.function {
            return false;
        }
        match self.engine.mode() {
            Mode::Normal | Mode::Visual(_) | Mode::OperatorPending => true,
            Mode::CommandLine if self.engine.confirm_active() => true,
            Mode::Insert | Mode::Replace | Mode::Search | Mode::CommandLine => {
                if keystroke.modifiers.control {
                    return true;
                }
                matches!(
                    keystroke.key.as_str(),
                    "escape" | "enter" | "tab" | "backspace"
                )
            }
        }
    }
}

enum OverSelection {
    Delete,
    ThenEngine(Input),
}

fn over_selection(input: &Input, mode: Mode) -> Option<OverSelection> {
    if !matches!(mode, Mode::Insert | Mode::Replace) {
        return None;
    }
    let typed = match input {
        Input::Text(text) if text.is_empty() => return Some(OverSelection::Delete),
        Input::Text(text) => text.clone(),
        Input::Key(key) if !key.modifiers().ctrl && !key.modifiers().alt => match key.code() {
            KeyCode::Backspace | KeyCode::Delete => return Some(OverSelection::Delete),
            KeyCode::Enter => {
                let enter = Key::new(KeyCode::Enter, Modifiers::NONE)
                    .expect("an unmodified Enter is a valid key");
                return Some(OverSelection::ThenEngine(Input::Key(enter)));
            }
            KeyCode::Tab if mode == Mode::Insert => {
                let tab = Key::new(KeyCode::Tab, Modifiers::NONE)
                    .expect("an unmodified Tab is a valid key");
                return Some(OverSelection::ThenEngine(Input::Key(tab)));
            }
            KeyCode::Tab => "\t".to_owned(),
            KeyCode::Char(c) => c.to_string(),
            _ => return None,
        },
        _ => return None,
    };
    Some(OverSelection::ThenEngine(Input::Text(typed)))
}

fn empty_buffer() -> TextBuffer {
    match TextBuffer::load(Vec::new()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => unreachable!(),
    }
}

fn apply_default_bindings(config: &mut VimConfig) {
    let leader = config.leader;
    let defaults = [
        ("<leader>tt", "task.toggle"),
        ("<leader>tc", "task.cancel"),
        ("<leader>tl", "task.toggle_line"),
        ("<leader>tb", "task.toggle_bullet"),
        ("<leader>tD", "task.date_popover"),
        ("<leader>ll", "link.insert"),
        ("<leader>r", "file.rename"),
        ("<leader>u", "view.source_mode"),
        ("gl", "link.insert"),
    ];
    for mode in [MapMode::Normal, MapMode::Visual] {
        let list = config.maps.entry(mode).or_default();
        for (lhs_str, cmd_str) in defaults {
            if let (Ok(lhs), Ok(cmd)) = (
                parse_key_sequence(lhs_str, leader),
                CommandName::new(cmd_str),
            ) && !list.iter().any(|m| m.lhs == lhs)
            {
                list.push(KeyMapping {
                    lhs,
                    rhs: MapTarget::Command(cmd),
                });
            }
        }
    }
}

pub fn selection_ranges_for_paint(state: &EditorState) -> Vec<std::ops::Range<usize>> {
    let sel = state.selection();
    if let Some(content) = state.content()
        && let Ok(ranges) = sel.ranges(content)
    {
        if sel.kind != SelectionKind::Exclusive {
            return ranges;
        }
        return ranges.into_iter().filter(|r| !r.is_empty()).collect();
    }
    let single = state.selected_range();
    if single.is_empty() {
        Vec::new()
    } else {
        vec![single]
    }
}

pub fn selection_caret_only(offset: usize) -> Selection {
    Selection::caret(offset)
}
