use std::num::NonZeroUsize;
use std::ops::Range;

use anthology_parse::ObjectKind;
use anthology_text::{
    AppliedEdit, Bias, Content, Edit, INDENT, Loaded, Selection, SelectionKind, TextBuffer,
    VisualKind, map_offset,
};

use crate::command::{CommandName, Invocation};
use crate::config::{MapTarget, VimConfig};
use crate::dispatch::{
    BufferEffect, Context, Continuation, Effect, Engine, Input, Location, NoteId, StepOutcome,
};
use crate::jumplist::JumpList;
use crate::key::{Key, KeyCode, Modifiers};
use crate::mode::Mode;
use crate::motions::{
    CharFind, JumpDirection, clamp_normal_caret, diagnostic_jump, esc_land, find_char_on_line,
    line_of, match_bracket, move_file_end, move_file_start, move_first_non_blank, move_left,
    move_line_end, move_line_start, move_logical_vertical, move_right, move_visual_vertical,
    move_word_backward, move_word_end, move_word_forward, scroll_align_caret, scroll_half_page,
    snap_grapheme, structural_jump, viewport_jump,
};
use crate::objects::{ObjectScope, ResolvedObject, resolve_text_object};
use crate::registers::{RegisterContent, RegisterName, RegisterStore};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operator {
    Delete,
    Change,
    Yank,
    Indent,
    Dedent,
    Lowercase,
    Uppercase,
    ToggleCase,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordedChange {
    Insert {
        text: String,
    },
    DeleteLine {
        count: usize,
    },
    DeleteChar {
        count: usize,
        backward: bool,
    },
    ReplaceChar {
        ch: char,
        count: usize,
    },
    DeleteToLineEnd,
    ToggleCase {
        count: usize,
    },
    IndentLine {
        count: usize,
        indent: bool,
    },
    OperatorTextObject {
        op: Operator,
        scope: ObjectScope,
        spec: char,
        replacement: Option<String>,
    },
    OperatorWord {
        op: Operator,
        count: usize,
        big_word: bool,
        replacement: Option<String>,
    },
    Command {
        name: CommandName,
        count: Option<NonZeroUsize>,
    },
    ChangeExtent {
        lines: usize,
        last_clusters: usize,
        text: String,
    },
    Visual {
        op: Operator,
        linewise: bool,
        lines: usize,
        last_clusters: usize,
        text: String,
    },
    Replace {
        text: String,
        count: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ReplaceUnit {
    typed: String,
    overwritten: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfirmState {
    pub pattern: String,
    pub replacement: String,
    pub ignore_case: bool,
    pub remaining: Vec<Range<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PrefixState {
    None,
    G,
    Z,
    CtrlW,
    CloseBracket,
    OpenBracket,
    TextObject(ObjectScope),
    FindChar { forward: bool, till: bool },
    ReplaceChar,
    RegisterSelect,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SearchDir {
    Forward,
    Backward,
}

#[derive(Debug, Clone)]
pub struct VimEngine {
    config: VimConfig,
    mode: Mode,
    pending_keys: Vec<Key>,
    count: Option<usize>,
    operator_count: Option<usize>,
    operator: Option<Operator>,
    prefix: PrefixState,
    user_keymap_pending: bool,
    which_key_open: bool,
    selected_register: Option<RegisterName>,
    registers: RegisterStore,
    jumplist: JumpList,
    last_note: Option<NoteId>,
    sticky_col: Option<usize>,
    sticky_x: Option<f32>,
    last_find: Option<CharFind>,
    search_pattern: Option<String>,
    search_dir: SearchDir,
    search_highlight_active: bool,
    input_buffer: String,
    confirm: Option<ConfirmState>,
    undo_session_open: bool,
    insert_buffer: String,
    insert_mutated: bool,
    insert_count: usize,
    insert_open_line: Option<String>,
    replace_units: Vec<ReplaceUnit>,
    pending_change_template: Option<RecordedChange>,
    last_change: Option<RecordedChange>,
}

impl Default for VimEngine {
    fn default() -> Self {
        Self::new(VimConfig::default())
    }
}

impl VimEngine {
    pub fn new(config: VimConfig) -> Self {
        Self {
            config,
            mode: Mode::Normal,
            pending_keys: Vec::new(),
            count: None,
            operator_count: None,
            operator: None,
            prefix: PrefixState::None,
            user_keymap_pending: false,
            which_key_open: false,
            selected_register: None,
            registers: RegisterStore::default(),
            jumplist: JumpList::default(),
            last_note: None,
            sticky_col: None,
            sticky_x: None,
            last_find: None,
            search_pattern: None,
            search_dir: SearchDir::Forward,
            search_highlight_active: false,
            input_buffer: String::new(),
            confirm: None,
            undo_session_open: false,
            insert_buffer: String::new(),
            insert_mutated: false,
            insert_count: 1,
            insert_open_line: None,
            replace_units: Vec::new(),
            pending_change_template: None,
            last_change: None,
        }
    }

    pub fn config(&self) -> &VimConfig {
        &self.config
    }

    pub fn set_config(&mut self, config: VimConfig) {
        self.config = config;
    }

    pub fn registers(&self) -> &RegisterStore {
        &self.registers
    }

    pub fn registers_mut(&mut self) -> &mut RegisterStore {
        &mut self.registers
    }

    pub fn jumplist(&self) -> &JumpList {
        &self.jumplist
    }

    pub fn jumplist_mut(&mut self) -> &mut JumpList {
        &mut self.jumplist
    }

    pub fn search_highlight_active(&self) -> bool {
        self.search_highlight_active
    }

    pub fn set_search_highlight_active(&mut self, active: bool) {
        self.search_highlight_active = active;
    }

    pub fn search_pattern(&self) -> Option<&str> {
        self.search_pattern.as_deref()
    }

    pub fn search_matches(&self, text: &str) -> Vec<Range<usize>> {
        if !self.search_highlight_active {
            return Vec::new();
        }
        let Some(pat) = self.search_pattern.as_deref() else {
            return Vec::new();
        };
        if pat.is_empty() {
            return Vec::new();
        }
        let case_insensitive = self.config.ignorecase
            && (!self.config.smartcase || !pat.chars().any(char::is_uppercase));
        find_all_matches(text, pat, case_insensitive)
    }

    pub fn search_match_status(&self, text: &str, caret: usize) -> Option<(usize, usize)> {
        if !self.search_highlight_active {
            return None;
        }
        let pat = self.search_pattern.as_deref()?;
        if pat.is_empty() {
            return None;
        }
        let matches = self.search_matches(text);
        let total = matches.len();
        if total == 0 {
            return Some((0, 0));
        }
        let idx = matches
            .iter()
            .position(|r| caret >= r.start && caret < r.end)
            .or_else(|| matches.iter().position(|r| r.start >= caret))
            .unwrap_or(0);
        Some((idx + 1, total))
    }

    pub fn command_line(&self) -> &str {
        &self.input_buffer
    }

    pub fn confirm_active(&self) -> bool {
        self.confirm.is_some()
    }

    pub fn undo_session_open(&self) -> bool {
        self.undo_session_open
    }

    pub fn last_change(&self) -> Option<&RecordedChange> {
        self.last_change.as_ref()
    }

    pub fn set_confirm_state(&mut self, confirm: Option<ConfirmState>) {
        self.confirm = confirm;
    }

    pub fn enter_visual(&mut self, kind: VisualKind, selection: Selection) -> Option<Selection> {
        if self.confirm.is_some()
            || !matches!(
                self.mode,
                Mode::Normal | Mode::Visual(_) | Mode::OperatorPending
            )
        {
            return None;
        }
        self.clear_pending();
        self.sticky_col = None;
        self.sticky_x = None;
        self.mode = Mode::Visual(kind);
        Some(Selection {
            anchor: selection.anchor,
            head: selection.head,
            kind: SelectionKind::Visual(kind),
        })
    }

    pub fn note_typed_over_selection(&mut self, text: &Content, range: Range<usize>) {
        if !matches!(self.mode, Mode::Insert | Mode::Replace) {
            return;
        }
        let Some((lines, last_clusters)) = record_extent(text, range) else {
            return;
        };
        self.mode = Mode::Insert;
        self.insert_buffer.clear();
        self.replace_units.clear();
        self.insert_mutated = true;
        self.insert_count = 1;
        self.insert_open_line = None;
        self.pending_change_template = Some(RecordedChange::ChangeExtent {
            lines,
            last_clusters,
            text: String::new(),
        });
    }

    pub fn leave_visual(&mut self, at: usize) -> Option<Selection> {
        if self.confirm.is_some() || !matches!(self.mode, Mode::Visual(_)) {
            return None;
        }
        self.clear_pending();
        self.sticky_col = None;
        self.sticky_x = None;
        self.mode = Mode::Normal;
        Some(Selection::caret(at))
    }

    fn is_pending_active(&self) -> bool {
        !self.pending_keys.is_empty()
            || self.count.is_some()
            || self.operator.is_some()
            || self.prefix != PrefixState::None
            || self.which_key_open
            || self.selected_register.is_some()
    }

    fn clear_pending(&mut self) {
        self.pending_keys.clear();
        self.count = None;
        self.operator_count = None;
        self.operator = None;
        self.prefix = PrefixState::None;
        self.user_keymap_pending = false;
        self.which_key_open = false;
        self.selected_register = None;
    }

    fn effective_count(&self) -> usize {
        let a = self.operator_count.unwrap_or(1);
        let b = self.count.unwrap_or(1);
        a.saturating_mul(b).max(1)
    }

    fn has_explicit_count(&self) -> Option<usize> {
        match (self.operator_count, self.count) {
            (None, None) => None,
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (Some(a), Some(b)) => Some(a.saturating_mul(b)),
        }
    }

    fn is_esc_key(key: Key) -> bool {
        if key.code() == KeyCode::Esc && key.modifiers() == Modifiers::NONE {
            return true;
        }
        key.modifiers() == Modifiers::CTRL
            && matches!(key.code(), KeyCode::Char('[') | KeyCode::Char('c'))
    }

    fn handle_esc(&mut self, context: &Context<'_>) -> (Vec<Effect>, bool) {
        if self.confirm.is_some() {
            self.confirm = None;
            self.clear_pending();
            self.mode = Mode::Normal;
            let mut effects = Vec::new();
            if self.undo_session_open {
                self.undo_session_open = false;
                effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
            }
            return (effects, true);
        }

        if self.is_pending_active() {
            self.clear_pending();
            if self.mode == Mode::OperatorPending {
                self.mode = Mode::Normal;
            }
            return (Vec::new(), true);
        }

        if self.mode != Mode::Normal {
            let prev_mode = self.mode;
            self.mode = Mode::Normal;
            self.input_buffer.clear();
            let mut effects = Vec::new();
            if matches!(prev_mode, Mode::Insert | Mode::Replace) {
                let session_count = self.insert_count.max(1);
                let copies = session_count.saturating_sub(1);
                let open_line_nl = self.insert_open_line.take();
                self.insert_count = 1;
                self.replace_units.clear();
                let typed = std::mem::take(&mut self.insert_buffer);
                let repeat_unit = if let Some(nl) = open_line_nl {
                    format!("{nl}{typed}")
                } else {
                    typed.clone()
                };
                let mut after_content: Option<TextBuffer> = None;
                let mut target = context.selection.head;
                if !context.read_only && copies > 0 && !repeat_unit.is_empty() {
                    let at = snap_grapheme(context.text, context.selection.head);
                    let repeated = repeat_unit.repeat(copies);
                    let replace_end = if prev_mode == Mode::Replace {
                        advance_clusters_on_line(
                            context.text,
                            at,
                            copies.saturating_mul(grapheme_count(&repeat_unit)),
                        )
                    } else {
                        at
                    };
                    let edit = Edit::new(at..replace_end, repeated.clone());
                    if let Loaded::Editable(mut next_buf) =
                        TextBuffer::load(context.text.text().into_bytes())
                        && next_buf.apply(std::slice::from_ref(&edit)).is_ok()
                    {
                        after_content = Some(next_buf);
                    }
                    effects.push(Effect::Buffer(BufferEffect::Replace(vec![edit])));
                    target = at + repeated.len();
                    self.insert_mutated = true;
                }
                if self.undo_session_open {
                    self.undo_session_open = false;
                    effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                }
                if let Some(mut tpl) = self.pending_change_template.take() {
                    let full_text = if copies > 0 && !repeat_unit.is_empty() {
                        format!("{typed}{}", repeat_unit.repeat(copies))
                    } else {
                        typed
                    };
                    match &mut tpl {
                        RecordedChange::OperatorTextObject { replacement, .. }
                        | RecordedChange::OperatorWord { replacement, .. } => {
                            *replacement = Some(full_text);
                        }
                        RecordedChange::ChangeExtent { text: recorded, .. }
                        | RecordedChange::Visual { text: recorded, .. } => {
                            recorded.push_str(&full_text);
                        }
                        _ => {}
                    }
                    self.last_change = Some(tpl);
                } else if prev_mode == Mode::Replace {
                    if !context.read_only && !typed.is_empty() {
                        self.last_change = Some(RecordedChange::Replace {
                            text: typed,
                            count: session_count,
                        });
                    }
                } else if self.insert_mutated {
                    let full_text = if copies > 0 && !repeat_unit.is_empty() {
                        format!("{typed}{}", repeat_unit.repeat(copies))
                    } else {
                        typed
                    };
                    self.last_change = Some(RecordedChange::Insert { text: full_text });
                }
                self.insert_mutated = false;
                let land_buf: &Content = after_content.as_deref().unwrap_or(context.text);
                let caret = esc_land(land_buf, target);
                if caret != context.selection.head
                    || context.selection.anchor != caret
                    || after_content.is_some()
                {
                    effects.push(Effect::Select(Selection::caret(caret)));
                }
            } else {
                if self.undo_session_open {
                    self.undo_session_open = false;
                    effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                }
                if matches!(prev_mode, Mode::Visual(_)) {
                    let caret = clamp_normal_caret(context.text, context.selection.head);
                    effects.push(Effect::Select(Selection::caret(caret)));
                }
            }
            return (effects, true);
        }

        if self.config.clear_search_on_esc && self.search_highlight_active {
            self.search_highlight_active = false;
            return (Vec::new(), true);
        }

        (Vec::new(), false)
    }

    fn replay_keys(&mut self, keys: &[Key], context: &Context<'_>) -> Vec<Effect> {
        let mut effects = Vec::new();
        let mut idx = 0;
        while idx < keys.len() {
            if self.mode == Mode::Insert {
                let mut text = String::new();
                while idx < keys.len() {
                    if let (KeyCode::Char(c), Modifiers::NONE) =
                        (keys[idx].code(), keys[idx].modifiers())
                    {
                        text.push(c);
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if !text.is_empty() {
                    effects.extend(self.step_insert_text(&text, context));
                    continue;
                }
            }
            let k = keys[idx];
            idx += 1;
            if Self::is_esc_key(k) {
                let (effs, _) = self.handle_esc(context);
                effects.extend(effs);
            } else {
                effects.extend(self.dispatch_builtin_key(k, context));
            }
        }
        effects
    }

    fn try_user_keymap(&mut self, key: Key, context: &Context<'_>) -> Option<Vec<Effect>> {
        let map_mode = self.mode.map_mode()?;
        let mappings = self.config.maps.get(&map_mode)?.clone();
        let mut candidate = self.pending_keys.clone();
        candidate.push(key);

        let exact = mappings.iter().find(|m| m.lhs == candidate).cloned();
        let has_longer = mappings
            .iter()
            .any(|m| m.lhs.len() > candidate.len() && m.lhs.starts_with(&candidate));

        if has_longer {
            self.pending_keys = candidate;
            self.user_keymap_pending = true;
            self.which_key_open = true;
            return Some(Vec::new());
        }
        if let Some(mapping) = exact {
            let count = self.has_explicit_count();
            self.pending_keys.clear();
            self.user_keymap_pending = false;
            self.which_key_open = false;
            return Some(self.execute_map_target(&mapping.rhs, count, context));
        }
        if self.user_keymap_pending && !self.pending_keys.is_empty() {
            let mut replay = std::mem::take(&mut self.pending_keys);
            self.user_keymap_pending = false;
            self.which_key_open = false;
            if let Some(prev_exact) = mappings.iter().find(|m| m.lhs == replay).cloned() {
                let count = self.has_explicit_count();
                let mut effects = self.execute_map_target(&prev_exact.rhs, count, context);
                effects.extend(self.replay_keys(&[key], context));
                return Some(effects);
            }
            replay.push(key);
            return Some(self.replay_keys(&replay, context));
        }
        None
    }

    fn execute_map_target(
        &mut self,
        target: &MapTarget,
        count: Option<usize>,
        context: &Context<'_>,
    ) -> Vec<Effect> {
        match target {
            MapTarget::Command(name) => {
                if context.commands.label(name).is_some() {
                    let nz = count.and_then(NonZeroUsize::new);
                    if self.mode == Mode::Normal && !context.read_only {
                        self.last_change = Some(RecordedChange::Command {
                            name: name.clone(),
                            count: nz,
                        });
                    }
                    if matches!(self.mode, Mode::Visual(_)) {
                        self.mode = Mode::Normal;
                    }
                    vec![Effect::Run(Invocation {
                        name: name.clone(),
                        count: nz,
                    })]
                } else {
                    Vec::new()
                }
            }
            MapTarget::Keys(keys) => self.replay_keys(keys, context),
        }
    }

    fn dispatch_confirm_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        let Some(mut conf) = self.confirm.take() else {
            return Vec::new();
        };
        if context.read_only {
            self.mode = Mode::Normal;
            return Vec::new();
        }
        let KeyCode::Char(c) = key.code() else {
            self.confirm = Some(conf);
            return Vec::new();
        };
        let mut effects = Vec::new();
        match c {
            'q' => {
                self.mode = Mode::Normal;
                if self.undo_session_open {
                    self.undo_session_open = false;
                    effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                }
            }
            'y' | 'l' => {
                if let Some(range) = conf.remaining.first().cloned() {
                    conf.remaining.remove(0);
                    effects.push(Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                        range,
                        conf.replacement.clone(),
                    )])));
                }
                if c == 'l' || conf.remaining.is_empty() {
                    self.mode = Mode::Normal;
                    if self.undo_session_open {
                        self.undo_session_open = false;
                        effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                    }
                } else {
                    self.confirm = Some(conf);
                }
            }
            'n' => {
                if !conf.remaining.is_empty() {
                    conf.remaining.remove(0);
                }
                if conf.remaining.is_empty() {
                    self.mode = Mode::Normal;
                    if self.undo_session_open {
                        self.undo_session_open = false;
                        effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                    }
                } else {
                    self.confirm = Some(conf);
                }
            }
            'a' => {
                let edits: Vec<Edit> = conf
                    .remaining
                    .into_iter()
                    .map(|r| Edit::new(r, conf.replacement.clone()))
                    .collect();
                if !edits.is_empty() {
                    effects.push(Effect::Buffer(BufferEffect::Replace(edits)));
                }
                self.mode = Mode::Normal;
                if self.undo_session_open {
                    self.undo_session_open = false;
                    effects.push(Effect::Buffer(BufferEffect::CloseUndoSession));
                }
            }
            _ => {
                self.confirm = Some(conf);
            }
        }
        effects
    }

    fn dispatch_builtin_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        if self.confirm.is_some() {
            return self.dispatch_confirm_key(key, context);
        }
        match self.mode {
            Mode::Insert => self.step_insert_key(key, context),
            Mode::Replace => self.step_replace_key(key, context),
            Mode::Search => self.step_search_key(key, context),
            Mode::CommandLine => self.step_command_line_key(key, context),
            Mode::Normal | Mode::OperatorPending | Mode::Visual(_) => {
                self.step_normal_like_key(key, context)
            }
        }
    }

    fn enter_insert(&mut self, context: &Context<'_>, at: usize) -> Vec<Effect> {
        self.enter_insert_with_count(context, at, 1)
    }

    fn enter_insert_with_count(
        &mut self,
        context: &Context<'_>,
        at: usize,
        count: usize,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        self.clear_pending();
        self.sticky_col = None;
        self.sticky_x = None;
        self.mode = Mode::Insert;
        self.insert_buffer.clear();
        self.insert_mutated = false;
        self.insert_count = count.max(1);
        self.insert_open_line = None;
        let mut effects = Vec::new();
        if !self.undo_session_open {
            self.undo_session_open = true;
            effects.push(Effect::Buffer(BufferEffect::OpenUndoSession));
        }
        let caret = snap_grapheme(context.text, at);
        effects.push(Effect::Select(Selection::caret(caret)));
        effects
    }

    fn enter_replace_with_count(&mut self, context: &Context<'_>, count: usize) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        self.clear_pending();
        self.sticky_col = None;
        self.sticky_x = None;
        self.mode = Mode::Replace;
        self.insert_buffer.clear();
        self.replace_units.clear();
        self.insert_mutated = false;
        self.insert_count = count.max(1);
        self.insert_open_line = None;
        let mut effects = Vec::new();
        if !self.undo_session_open {
            self.undo_session_open = true;
            effects.push(Effect::Buffer(BufferEffect::OpenUndoSession));
        }
        effects
    }

    fn step_insert_text(&mut self, text: &str, context: &Context<'_>) -> Vec<Effect> {
        if context.read_only || text.is_empty() {
            return Vec::new();
        }
        let at = snap_grapheme(context.text, context.selection.head);
        self.insert_buffer.push_str(text);
        self.insert_mutated = true;
        vec![
            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                at..at,
                text.to_owned(),
            )])),
            Effect::Select(Selection::caret(at + text.len())),
        ]
    }

    fn step_replace_text(&mut self, text: &str, context: &Context<'_>) -> Vec<Effect> {
        if context.read_only || text.is_empty() {
            return Vec::new();
        }
        let at = snap_grapheme(context.text, context.selection.head);
        let line = line_of(context.text, at);
        let cr_end = context
            .text
            .line_content_range(line)
            .map(|r| r.end)
            .unwrap_or(at);
        let mut cursor = at;
        for cluster in split_graphemes(text) {
            let overwritten = if cursor < cr_end {
                let next = context
                    .text
                    .next_grapheme_boundary(cursor)
                    .ok()
                    .flatten()
                    .unwrap_or(cr_end)
                    .min(cr_end);
                let orig = context.text.slice(cursor..next).ok();
                cursor = next;
                orig
            } else {
                None
            };
            self.replace_units.push(ReplaceUnit {
                typed: cluster.to_owned(),
                overwritten,
            });
        }
        self.insert_buffer.push_str(text);
        self.insert_mutated = true;
        vec![
            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                at..cursor,
                text.to_owned(),
            )])),
            Effect::Select(Selection::caret(at + text.len())),
        ]
    }

    fn step_insert_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        match (key.code(), key.modifiers()) {
            (KeyCode::Enter, Modifiers::NONE) => {
                let nl = context.text.line_ending().as_str().to_owned();
                self.step_insert_text(&nl, context)
            }
            (KeyCode::Tab, Modifiers::NONE) => self.step_insert_text(INDENT, context),
            (KeyCode::Backspace, Modifiers::NONE) => {
                let at = snap_grapheme(context.text, context.selection.head);
                let Some(prev) = context.text.prev_grapheme_boundary(at).ok().flatten() else {
                    return Vec::new();
                };
                pop_last_grapheme(&mut self.insert_buffer);
                self.insert_mutated = true;
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(prev..at, "")])),
                    Effect::Select(Selection::caret(prev)),
                ]
            }
            (KeyCode::Char('w'), m) if m == Modifiers::CTRL => {
                let at = snap_grapheme(context.text, context.selection.head);
                let prev = move_word_backward(context.text, at, 1, false);
                if prev < at {
                    self.insert_mutated = true;
                    vec![
                        Effect::Buffer(BufferEffect::Replace(vec![Edit::new(prev..at, "")])),
                        Effect::Select(Selection::caret(prev)),
                    ]
                } else {
                    Vec::new()
                }
            }
            (KeyCode::Char(c), Modifiers::NONE) => {
                let mut buf = [0u8; 4];
                let s = c.encode_utf8(&mut buf);
                self.step_insert_text(s, context)
            }
            _ => Vec::new(),
        }
    }

    fn step_replace_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        match (key.code(), key.modifiers()) {
            (KeyCode::Char(c), Modifiers::NONE) => {
                let mut buf = [0u8; 4];
                let s = c.encode_utf8(&mut buf);
                self.step_replace_text(s, context)
            }
            (KeyCode::Backspace, Modifiers::NONE) => {
                let Some(unit) = self.replace_units.pop() else {
                    return Vec::new();
                };
                let at = snap_grapheme(context.text, context.selection.head);
                let start = at.saturating_sub(unit.typed.len());
                let new_len = self.insert_buffer.len().saturating_sub(unit.typed.len());
                self.insert_buffer.truncate(new_len);
                let restored = unit.overwritten.unwrap_or_default();
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(start..at, restored)])),
                    Effect::Select(Selection::caret(start)),
                ]
            }
            _ => Vec::new(),
        }
    }

    fn step_search_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        match (key.code(), key.modifiers()) {
            (KeyCode::Enter, Modifiers::NONE) => {
                let pat = std::mem::take(&mut self.input_buffer);
                self.mode = Mode::Normal;
                if pat.is_empty() {
                    return Vec::new();
                }
                self.search_pattern = Some(pat);
                self.search_highlight_active = true;
                self.execute_search(context, self.search_dir, true)
            }
            (KeyCode::Backspace, Modifiers::NONE) => {
                if self.input_buffer.pop().is_none() {
                    self.mode = Mode::Normal;
                }
                Vec::new()
            }
            (KeyCode::Char(c), Modifiers::NONE) => {
                self.input_buffer.push(c);
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    fn execute_search(
        &mut self,
        context: &Context<'_>,
        dir: SearchDir,
        record_jump: bool,
    ) -> Vec<Effect> {
        let Some(pat) = self.search_pattern.clone() else {
            return Vec::new();
        };
        let cur = snap_grapheme(context.text, context.selection.head);
        let text = context.text.text();
        let case_insensitive = self.config.ignorecase
            && (!self.config.smartcase || !pat.chars().any(char::is_uppercase));
        let matches = find_all_matches(&text, &pat, case_insensitive);
        if matches.is_empty() {
            return Vec::new();
        }
        let target = match dir {
            SearchDir::Forward => matches
                .iter()
                .find(|r| r.start > cur)
                .or_else(|| matches.first())
                .map(|r| r.start),
            SearchDir::Backward => matches
                .iter()
                .rev()
                .find(|r| r.start < cur)
                .or_else(|| matches.last())
                .map(|r| r.start),
        };
        let Some(offset) = target else {
            return Vec::new();
        };
        if record_jump {
            self.jumplist.push(Location {
                note: context.note,
                offset: cur,
            });
        }
        let landed = clamp_normal_caret(context.text, offset);
        vec![Effect::Select(Selection::caret(landed))]
    }

    fn step_command_line_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        match (key.code(), key.modifiers()) {
            (KeyCode::Enter, Modifiers::NONE) => {
                let cmd = std::mem::take(&mut self.input_buffer);
                self.mode = Mode::Normal;
                self.execute_ex_command(cmd.trim(), context)
            }
            (KeyCode::Backspace, Modifiers::NONE) => {
                if self.input_buffer.pop().is_none() {
                    self.mode = Mode::Normal;
                }
                Vec::new()
            }
            (KeyCode::Char(c), Modifiers::NONE) => {
                self.input_buffer.push(c);
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    fn execute_ex_command(&mut self, cmd: &str, context: &Context<'_>) -> Vec<Effect> {
        if cmd == "noh" || cmd == "nohlsearch" {
            self.search_highlight_active = false;
            return Vec::new();
        }
        if matches!(cmd, "w" | "write") {
            return Self::run_command_if_known("file.save", context);
        }
        if matches!(cmd, "q" | "quit") {
            return Self::run_command_if_known("file.close", context);
        }
        if matches!(cmd, "q!" | "quit!") {
            return Self::run_command_if_known("file.force_close", context);
        }
        if cmd == "wq" {
            return Self::run_command_if_known("file.save_and_close", context);
        }
        if cmd == "Versions" {
            return Self::run_command_if_known("versions.toggle", context);
        }
        if cmd == "Agenda" {
            return Self::run_command_if_known("agenda.toggle", context);
        }
        if cmd == "Backlinks" {
            return Self::run_command_if_known("backlinks.toggle", context);
        }
        if cmd == "Source" {
            return Self::run_command_if_known("view.source_mode", context);
        }
        if cmd == "ImportVimConfig" {
            return Self::run_command_if_known("vim.import_config", context);
        }
        if matches!(cmd, "sp" | "split" | "vsp" | "vsplit") {
            return Self::run_command_if_known("workspace.split_right", context);
        }
        if let Some(arg) = cmd
            .strip_prefix("sp ")
            .or_else(|| cmd.strip_prefix("split "))
            .or_else(|| cmd.strip_prefix("vsp "))
            .or_else(|| cmd.strip_prefix("vsplit "))
        {
            let path = arg.trim();
            if !path.is_empty() {
                return vec![Effect::OpenFile {
                    path: path.to_owned(),
                    split: true,
                }];
            }
            return Self::run_command_if_known("workspace.split_right", context);
        }
        if let Some(arg) = cmd.strip_prefix("e ").or_else(|| cmd.strip_prefix("edit ")) {
            let path = arg.trim();
            if !path.is_empty() {
                return vec![Effect::OpenFile {
                    path: path.to_owned(),
                    split: false,
                }];
            }
            return Vec::new();
        }
        if let Some(opt) = cmd.strip_prefix("set ") {
            match opt.trim() {
                "number" => self.config.number = true,
                "nonumber" => self.config.number = false,
                "relativenumber" => self.config.relativenumber = true,
                "norelativenumber" => self.config.relativenumber = false,
                "ignorecase" => self.config.ignorecase = true,
                "noignorecase" => self.config.ignorecase = false,
                "smartcase" => self.config.smartcase = true,
                "nosmartcase" => self.config.smartcase = false,
                _ => {}
            }
            return Vec::new();
        }
        if let Some(sub) = cmd.strip_prefix("%s/").or_else(|| cmd.strip_prefix("s/")) {
            let whole_file = cmd.starts_with("%s/");
            return self.execute_substitute(sub, whole_file, context);
        }
        Vec::new()
    }

    fn run_command_if_known(name: &str, context: &Context<'_>) -> Vec<Effect> {
        if let Ok(cmd) = CommandName::new(name)
            && context.commands.label(&cmd).is_some()
        {
            vec![Effect::Run(Invocation {
                name: cmd,
                count: None,
            })]
        } else {
            Vec::new()
        }
    }

    fn execute_substitute(
        &mut self,
        rest: &str,
        whole_file: bool,
        context: &Context<'_>,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        let parts: Vec<&str> = rest.split('/').collect();
        if parts.len() < 2 || parts[0].is_empty() {
            return Vec::new();
        }
        let pat = parts[0];
        let rep = parts[1];
        let flags = parts.get(2).copied().unwrap_or("");
        let global = flags.contains('g');
        let confirm = flags.contains('c');
        let ignore_case = flags.contains('i')
            || (self.config.ignorecase
                && (!self.config.smartcase || !pat.chars().any(char::is_uppercase)));

        let text = context.text.text();
        let search_range = if whole_file {
            0..text.len()
        } else {
            let line = line_of(context.text, context.selection.head);
            context
                .text
                .line_content_range(line)
                .unwrap_or(0..text.len())
        };

        let mut matches: Vec<Range<usize>> =
            find_all_matches(&text[search_range.clone()], pat, ignore_case)
                .into_iter()
                .map(|r| (search_range.start + r.start)..(search_range.start + r.end))
                .collect();
        if !global && matches.len() > 1 {
            matches.truncate(1);
        }
        if matches.is_empty() {
            return Vec::new();
        }
        if confirm {
            self.confirm = Some(ConfirmState {
                pattern: pat.to_owned(),
                replacement: rep.to_owned(),
                ignore_case,
                remaining: matches,
            });
            self.mode = Mode::CommandLine;
            let mut effects = Vec::new();
            if !self.undo_session_open {
                self.undo_session_open = true;
                effects.push(Effect::Buffer(BufferEffect::OpenUndoSession));
            }
            return effects;
        }
        let edits: Vec<Edit> = matches
            .into_iter()
            .map(|r| Edit::new(r, rep.to_owned()))
            .collect();
        vec![Effect::Buffer(BufferEffect::Replace(edits))]
    }

    fn step_normal_like_key(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        let cur = snap_grapheme(context.text, context.selection.head);

        match self.prefix.clone() {
            PrefixState::RegisterSelect => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                if let KeyCode::Char(c) = key.code() {
                    self.selected_register = match c {
                        '"' => Some(RegisterName::Unnamed),
                        '+' | '*' => Some(RegisterName::SystemClipboard),
                        '_' => Some(RegisterName::BlackHole),
                        _ => None,
                    };
                }
                return Vec::new();
            }
            PrefixState::ReplaceChar => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                if context.read_only {
                    self.clear_pending();
                    return Vec::new();
                }
                if let (KeyCode::Char(c), Modifiers::NONE) = (key.code(), key.modifiers()) {
                    let count = self.effective_count();
                    self.clear_pending();
                    return self.execute_replace_char(context, cur, c, count);
                }
                self.clear_pending();
                return Vec::new();
            }
            PrefixState::FindChar { forward, till } => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                let KeyCode::Char(ch) = key.code() else {
                    self.clear_pending();
                    return Vec::new();
                };
                let find = CharFind { ch, forward, till };
                self.last_find = Some(find);
                let count = self.effective_count();
                if let Some(target) = find_char_on_line(context.text, cur, find, count) {
                    return self.apply_motion_target(context, cur, target, true, false);
                }
                self.clear_pending();
                return Vec::new();
            }
            PrefixState::TextObject(scope) => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                let KeyCode::Char(spec) = key.code() else {
                    self.clear_pending();
                    if self.mode == Mode::OperatorPending {
                        self.mode = Mode::Normal;
                    }
                    return Vec::new();
                };
                let resolved =
                    resolve_text_object(context.text, context.document, scope, spec, cur);
                return self.apply_text_object(context, scope, spec, resolved);
            }
            PrefixState::G => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                return self.handle_g_prefix(key, context, cur);
            }
            PrefixState::Z => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                if let (KeyCode::Char(c @ ('z' | 't' | 'b')), Modifiers::NONE) =
                    (key.code(), key.modifiers())
                {
                    let first = scroll_align_caret(context.layout, cur, c);
                    self.clear_pending();
                    return vec![Effect::Scroll { first }];
                }
                self.clear_pending();
                return Vec::new();
            }
            PrefixState::CtrlW => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                return self.handle_ctrl_w_prefix(key, context);
            }
            PrefixState::CloseBracket => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                return self.handle_bracket_jump(key, context, cur, JumpDirection::Next);
            }
            PrefixState::OpenBracket => {
                self.prefix = PrefixState::None;
                self.pending_keys.clear();
                self.which_key_open = false;
                return self.handle_bracket_jump(key, context, cur, JumpDirection::Prev);
            }
            PrefixState::None => {}
        }

        if let (KeyCode::Char(c), Modifiers::NONE) = (key.code(), key.modifiers())
            && ((c.is_ascii_digit() && c != '0') || (c == '0' && self.count.is_some()))
        {
            let digit = (c as u8 - b'0') as usize;
            let next = self
                .count
                .unwrap_or(0)
                .saturating_mul(10)
                .saturating_add(digit);
            self.count = Some(next);
            self.pending_keys.push(key);
            return Vec::new();
        }

        if key.modifiers() == Modifiers::CTRL {
            return match key.code() {
                KeyCode::Char('r') if self.mode == Mode::Normal => {
                    self.clear_pending();
                    if context.read_only {
                        Vec::new()
                    } else {
                        vec![Effect::Buffer(BufferEffect::Redo)]
                    }
                }
                KeyCode::Char('v') => {
                    self.clear_pending();
                    if matches!(self.mode, Mode::Visual(VisualKind::Block { .. })) {
                        self.mode = Mode::Normal;
                        vec![Effect::Select(Selection::caret(cur))]
                    } else {
                        self.mode = Mode::Visual(VisualKind::Block { to_line_end: false });
                        vec![Effect::Select(Selection {
                            anchor: cur,
                            head: cur,
                            kind: SelectionKind::Visual(VisualKind::Block { to_line_end: false }),
                        })]
                    }
                }
                KeyCode::Char('d') | KeyCode::Char('u') => {
                    let down = key.code() == KeyCode::Char('d');
                    let count = self.has_explicit_count();
                    self.clear_pending();
                    let (caret, first) =
                        scroll_half_page(context.text, context.layout, cur, down, count);
                    vec![
                        Effect::Select(self.selection_for_caret(context, caret)),
                        Effect::Scroll { first },
                    ]
                }
                KeyCode::Char('o') if self.mode == Mode::Normal => {
                    self.clear_pending();
                    if let Some(loc) = self.jumplist.backward(Location {
                        note: context.note,
                        offset: cur,
                    }) {
                        vec![Effect::Jump(loc)]
                    } else {
                        Vec::new()
                    }
                }
                KeyCode::Char('i') if self.mode == Mode::Normal => {
                    self.clear_pending();
                    if let Some(loc) = self.jumplist.forward() {
                        vec![Effect::Jump(loc)]
                    } else {
                        Vec::new()
                    }
                }
                KeyCode::Char('w') => {
                    self.prefix = PrefixState::CtrlW;
                    self.pending_keys.push(key);
                    Vec::new()
                }
                _ => {
                    self.clear_pending();
                    Vec::new()
                }
            };
        }

        let (KeyCode::Char(c), Modifiers::NONE) = (key.code(), key.modifiers()) else {
            return Vec::new();
        };

        if self.mode == Mode::OperatorPending {
            match (self.operator, c) {
                (Some(Operator::Delete), 'd') => {
                    let count = self.effective_count();
                    return self.execute_linewise_operator(context, Operator::Delete, count);
                }
                (Some(Operator::Change), 'c') => {
                    let count = self.effective_count();
                    return self.execute_linewise_operator(context, Operator::Change, count);
                }
                (Some(Operator::Yank), 'y') => {
                    let count = self.effective_count();
                    return self.execute_linewise_operator(context, Operator::Yank, count);
                }
                (Some(Operator::Indent), '>') => {
                    let count = self.effective_count();
                    return self.execute_linewise_operator(context, Operator::Indent, count);
                }
                (Some(Operator::Dedent), '<') => {
                    let count = self.effective_count();
                    return self.execute_linewise_operator(context, Operator::Dedent, count);
                }
                (_, 'i') => {
                    self.prefix = PrefixState::TextObject(ObjectScope::Inner);
                    self.pending_keys.push(key);
                    self.which_key_open = true;
                    return Vec::new();
                }
                (_, 'a') => {
                    self.prefix = PrefixState::TextObject(ObjectScope::Around);
                    self.pending_keys.push(key);
                    self.which_key_open = true;
                    return Vec::new();
                }
                _ => {}
            }
        }

        if matches!(self.mode, Mode::Visual(_)) {
            match c {
                'i' => {
                    self.prefix = PrefixState::TextObject(ObjectScope::Inner);
                    self.pending_keys.push(key);
                    self.which_key_open = true;
                    return Vec::new();
                }
                'a' => {
                    self.prefix = PrefixState::TextObject(ObjectScope::Around);
                    self.pending_keys.push(key);
                    self.which_key_open = true;
                    return Vec::new();
                }
                'd' | 'x' => return self.execute_visual_operator(context, Operator::Delete),
                'c' | 's' => return self.execute_visual_operator(context, Operator::Change),
                'y' => return self.execute_visual_operator(context, Operator::Yank),
                '>' => return self.execute_visual_operator(context, Operator::Indent),
                '<' => return self.execute_visual_operator(context, Operator::Dedent),
                '~' => return self.execute_visual_operator(context, Operator::ToggleCase),
                'v' => {
                    self.clear_pending();
                    if self.mode == Mode::Visual(VisualKind::Char) {
                        self.mode = Mode::Normal;
                        return vec![Effect::Select(Selection::caret(cur))];
                    }
                    self.mode = Mode::Visual(VisualKind::Char);
                    return vec![Effect::Select(Selection {
                        anchor: context.selection.anchor,
                        head: cur,
                        kind: SelectionKind::Visual(VisualKind::Char),
                    })];
                }
                'V' => {
                    self.clear_pending();
                    if self.mode == Mode::Visual(VisualKind::Line) {
                        self.mode = Mode::Normal;
                        return vec![Effect::Select(Selection::caret(cur))];
                    }
                    self.mode = Mode::Visual(VisualKind::Line);
                    return vec![Effect::Select(Selection {
                        anchor: context.selection.anchor,
                        head: cur,
                        kind: SelectionKind::Visual(VisualKind::Line),
                    })];
                }
                _ => {}
            }
        }

        match c {
            'g' => {
                self.prefix = PrefixState::G;
                self.pending_keys.push(key);
                self.which_key_open = true;
                Vec::new()
            }
            'z' => {
                self.prefix = PrefixState::Z;
                self.pending_keys.push(key);
                self.which_key_open = true;
                Vec::new()
            }
            ']' => {
                self.prefix = PrefixState::CloseBracket;
                self.pending_keys.push(key);
                self.which_key_open = true;
                Vec::new()
            }
            '[' => {
                self.prefix = PrefixState::OpenBracket;
                self.pending_keys.push(key);
                self.which_key_open = true;
                Vec::new()
            }
            '"' => {
                self.prefix = PrefixState::RegisterSelect;
                self.pending_keys.push(key);
                Vec::new()
            }
            'f' => {
                self.prefix = PrefixState::FindChar {
                    forward: true,
                    till: false,
                };
                self.pending_keys.push(key);
                Vec::new()
            }
            'F' => {
                self.prefix = PrefixState::FindChar {
                    forward: false,
                    till: false,
                };
                self.pending_keys.push(key);
                Vec::new()
            }
            't' => {
                self.prefix = PrefixState::FindChar {
                    forward: true,
                    till: true,
                };
                self.pending_keys.push(key);
                Vec::new()
            }
            'T' => {
                self.prefix = PrefixState::FindChar {
                    forward: false,
                    till: true,
                };
                self.pending_keys.push(key);
                Vec::new()
            }
            ';' | ',' => {
                if let Some(mut find) = self.last_find {
                    if c == ',' {
                        find.forward = !find.forward;
                    }
                    let count = self.effective_count();
                    if let Some(target) = find_char_on_line(context.text, cur, find, count) {
                        return self.apply_motion_target(context, cur, target, true, false);
                    }
                }
                self.clear_pending();
                Vec::new()
            }

            'h' => {
                let count = self.effective_count();
                let target = move_left(context.text, cur, count, false);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            'l' => {
                let count = self.effective_count();
                let allow_end = self.mode == Mode::OperatorPending;
                let target = move_right(context.text, cur, count, allow_end);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            'j' | 'k' => {
                let down = c == 'j';
                let count = self.effective_count();
                let (target, col) =
                    move_logical_vertical(context.text, cur, down, count, self.sticky_col, false);
                self.sticky_col = Some(col);
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, true)
            }
            '0' => {
                let target = move_line_start(context.text, cur);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            '^' => {
                let target = move_first_non_blank(context.text, cur);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            '$' => {
                let count = self.effective_count();
                let op_pending = self.mode == Mode::OperatorPending;
                let target = move_line_end(context.text, cur, count, op_pending);
                self.sticky_col = None;
                self.sticky_x = None;
                if matches!(self.mode, Mode::Visual(VisualKind::Block { .. })) {
                    self.mode = Mode::Visual(VisualKind::Block { to_line_end: true });
                }
                self.apply_motion_target(context, cur, target, !op_pending, false)
            }
            'w' | 'W' => {
                let big = c == 'W';
                let count = self.effective_count();
                let target = move_word_forward(context.text, cur, count, big);
                self.sticky_col = None;
                self.sticky_x = None;
                if let Some(op) = self.operator
                    && op != Operator::Yank
                    && !context.read_only
                {
                    self.pending_change_template = Some(RecordedChange::OperatorWord {
                        op,
                        count,
                        big_word: big,
                        replacement: None,
                    });
                }
                self.apply_motion_target(context, cur, target, false, false)
            }
            'b' | 'B' => {
                let big = c == 'B';
                let count = self.effective_count();
                let target = move_word_backward(context.text, cur, count, big);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            'e' | 'E' => {
                let big = c == 'E';
                let count = self.effective_count();
                let target = move_word_end(context.text, cur, count, big);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, true, false)
            }
            '%' => {
                if let Some(target) = match_bracket(context.text, cur) {
                    self.sticky_col = None;
                    self.sticky_x = None;
                    self.apply_motion_target(context, cur, target, true, false)
                } else {
                    self.clear_pending();
                    Vec::new()
                }
            }
            'G' => {
                let count = self.has_explicit_count();
                let target = move_file_end(context.text, count);
                self.sticky_col = None;
                self.sticky_x = None;
                self.jumplist.push(Location {
                    note: context.note,
                    offset: cur,
                });
                self.apply_motion_target(context, cur, target, false, true)
            }
            'H' | 'M' | 'L' => {
                let count = self.effective_count();
                let target = viewport_jump(context.text, context.layout, c, count);
                self.sticky_col = None;
                self.sticky_x = None;
                self.apply_motion_target(context, cur, target, false, true)
            }

            'v' if self.mode == Mode::Normal => {
                self.clear_pending();
                self.mode = Mode::Visual(VisualKind::Char);
                vec![Effect::Select(Selection {
                    anchor: cur,
                    head: cur,
                    kind: SelectionKind::Visual(VisualKind::Char),
                })]
            }
            'V' if self.mode == Mode::Normal => {
                self.clear_pending();
                self.mode = Mode::Visual(VisualKind::Line);
                vec![Effect::Select(Selection {
                    anchor: cur,
                    head: cur,
                    kind: SelectionKind::Visual(VisualKind::Line),
                })]
            }

            'd' | 'c' | 'y' | '>' | '<' if self.mode == Mode::Normal => {
                let op = match c {
                    'd' => Operator::Delete,
                    'c' => Operator::Change,
                    'y' => Operator::Yank,
                    '>' => Operator::Indent,
                    _ => Operator::Dedent,
                };
                self.operator = Some(op);
                self.operator_count = self.count.take();
                self.mode = Mode::OperatorPending;
                self.pending_keys.push(key);
                self.which_key_open = true;
                Vec::new()
            }

            'i' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                self.enter_insert_with_count(context, cur, count)
            }
            'I' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                let at = move_first_non_blank(context.text, cur);
                self.enter_insert_with_count(context, at, count)
            }
            'a' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                let line = line_of(context.text, cur);
                let cr_end = context
                    .text
                    .line_content_range(line)
                    .map(|r| r.end)
                    .unwrap_or(cur);
                let at = if cur < cr_end {
                    context
                        .text
                        .next_grapheme_boundary(cur)
                        .ok()
                        .flatten()
                        .unwrap_or(cr_end)
                        .min(cr_end)
                } else {
                    cr_end
                };
                self.enter_insert_with_count(context, at, count)
            }
            'A' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                let line = line_of(context.text, cur);
                let cr_end = context
                    .text
                    .line_content_range(line)
                    .map(|r| r.end)
                    .unwrap_or(cur);
                self.enter_insert_with_count(context, cr_end, count)
            }
            'o' | 'O' if self.mode == Mode::Normal => {
                if context.read_only {
                    self.clear_pending();
                    return Vec::new();
                }
                let count = self.effective_count();
                let line = line_of(context.text, cur);
                let nl = context.text.line_ending().as_str().to_owned();
                let (insert_at, caret_after) = if c == 'o' {
                    let end = context
                        .text
                        .line_content_range(line)
                        .map(|r| r.end)
                        .unwrap_or(cur);
                    (end, end + nl.len())
                } else {
                    let start = context
                        .text
                        .line_range(line)
                        .map(|r| r.start)
                        .unwrap_or(cur);
                    (start, start)
                };
                let mut effects = self.enter_insert_with_count(context, insert_at, count);
                let _ = effects.pop();
                effects.push(Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                    insert_at..insert_at,
                    nl.clone(),
                )])));
                effects.push(Effect::Select(Selection::caret(caret_after)));
                self.insert_open_line = Some(nl);
                self.insert_mutated = true;
                effects
            }
            'r' if self.mode == Mode::Normal => {
                self.prefix = PrefixState::ReplaceChar;
                self.pending_keys.push(key);
                Vec::new()
            }
            'R' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                self.enter_replace_with_count(context, count)
            }

            'x' | 'X' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                let reg = self.selected_register;
                self.clear_pending();
                self.execute_delete_char(context, cur, count, c == 'X', reg)
            }
            'D' if self.mode == Mode::Normal => {
                let reg = self.selected_register;
                self.clear_pending();
                if context.read_only {
                    return Vec::new();
                }
                let line = line_of(context.text, cur);
                let Ok(cr) = context.text.line_content_range(line) else {
                    return Vec::new();
                };
                if cur >= cr.end {
                    return Vec::new();
                }
                let deleted = context.text.slice(cur..cr.end).unwrap_or_default();
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: deleted,
                        linewise: false,
                    },
                    self.config.clipboard,
                );
                self.last_change = Some(RecordedChange::DeleteToLineEnd);
                let caret = if cur > cr.start {
                    context
                        .text
                        .prev_grapheme_boundary(cur)
                        .ok()
                        .flatten()
                        .unwrap_or(cr.start)
                } else {
                    cr.start
                };
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(cur..cr.end, "")])),
                    Effect::Select(Selection::caret(caret)),
                ]
            }
            'C' if self.mode == Mode::Normal => {
                let reg = self.selected_register;
                self.clear_pending();
                if context.read_only {
                    return Vec::new();
                }
                let line = line_of(context.text, cur);
                let Ok(cr) = context.text.line_content_range(line) else {
                    return Vec::new();
                };
                let mut effects = self.enter_insert(context, cur);
                if cur < cr.end {
                    let deleted = context.text.slice(cur..cr.end).unwrap_or_default();
                    self.registers.write(
                        reg,
                        RegisterContent {
                            text: deleted,
                            linewise: false,
                        },
                        self.config.clipboard,
                    );
                    let sel = effects.pop();
                    effects.push(Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                        cur..cr.end,
                        "",
                    )])));
                    if let Some(s) = sel {
                        effects.push(s);
                    }
                    self.insert_mutated = true;
                }
                effects
            }
            'Y' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                self.execute_linewise_operator(context, Operator::Yank, count)
            }
            '~' if self.mode == Mode::Normal => {
                let count = self.effective_count();
                self.clear_pending();
                self.execute_toggle_case(context, cur, count)
            }
            'p' | 'P' if self.mode == Mode::Normal => {
                let reg = self.selected_register;
                self.clear_pending();
                if context.read_only {
                    return Vec::new();
                }
                let Some(content) = self.registers.read(reg, self.config.clipboard).cloned() else {
                    return Vec::new();
                };
                self.execute_paste(context, cur, &content, c == 'p')
            }
            'u' if self.mode == Mode::Normal => {
                self.clear_pending();
                if context.read_only {
                    Vec::new()
                } else {
                    vec![Effect::Buffer(BufferEffect::Undo)]
                }
            }
            '.' if self.mode == Mode::Normal => {
                let dot_count = self.has_explicit_count();
                self.clear_pending();
                self.execute_dot_repeat(context, cur, dot_count)
            }

            '/' | '?' if self.mode == Mode::Normal => {
                self.clear_pending();
                self.mode = Mode::Search;
                self.search_dir = if c == '/' {
                    SearchDir::Forward
                } else {
                    SearchDir::Backward
                };
                self.input_buffer.clear();
                Vec::new()
            }
            'n' | 'N' if self.mode == Mode::Normal => {
                self.clear_pending();
                let dir = match (self.search_dir, c == 'n') {
                    (SearchDir::Forward, true) | (SearchDir::Backward, false) => SearchDir::Forward,
                    (SearchDir::Forward, false) | (SearchDir::Backward, true) => {
                        SearchDir::Backward
                    }
                };
                self.execute_search(context, dir, false)
            }
            '*' | '#' if self.mode == Mode::Normal => {
                self.clear_pending();
                if let Some(obj) = crate::objects::resolve_word_object(
                    context.text,
                    ObjectScope::Inner,
                    false,
                    cur,
                ) && let Ok(word) = context.text.slice(obj.range)
                    && !word.trim().is_empty()
                {
                    self.search_pattern = Some(word);
                    self.search_dir = if c == '*' {
                        SearchDir::Forward
                    } else {
                        SearchDir::Backward
                    };
                    self.search_highlight_active = true;
                    return self.execute_search(context, self.search_dir, true);
                }
                Vec::new()
            }
            ':' if self.mode == Mode::Normal => {
                self.clear_pending();
                self.mode = Mode::CommandLine;
                self.input_buffer.clear();
                Vec::new()
            }
            _ => {
                self.clear_pending();
                if self.mode == Mode::OperatorPending {
                    self.mode = Mode::Normal;
                }
                Vec::new()
            }
        }
    }

    fn handle_g_prefix(&mut self, key: Key, context: &Context<'_>, cur: usize) -> Vec<Effect> {
        let (KeyCode::Char(c), Modifiers::NONE) = (key.code(), key.modifiers()) else {
            self.clear_pending();
            return Vec::new();
        };
        match c {
            'g' => {
                let count = self.has_explicit_count();
                let target = move_file_start(context.text, count);
                self.sticky_col = None;
                self.sticky_x = None;
                self.jumplist.push(Location {
                    note: context.note,
                    offset: cur,
                });
                self.apply_motion_target(context, cur, target, false, true)
            }
            'j' | 'k' => {
                let down = c == 'j';
                let count = self.effective_count();
                let (target, gx) = move_visual_vertical(
                    context.text,
                    context.layout,
                    cur,
                    down,
                    count,
                    self.sticky_x,
                    false,
                );
                self.sticky_x = Some(gx);
                self.sticky_col = None;
                self.apply_motion_target(context, cur, target, false, false)
            }
            'u' | 'U' | '~' if self.mode == Mode::Normal => {
                let op = match c {
                    'u' => Operator::Lowercase,
                    'U' => Operator::Uppercase,
                    _ => Operator::ToggleCase,
                };
                self.operator = Some(op);
                self.operator_count = self.count.take();
                self.mode = Mode::OperatorPending;
                self.pending_keys.push(key);
                Vec::new()
            }
            'f' if self.mode == Mode::Normal => {
                self.clear_pending();
                Self::run_command_if_known("link.follow", context)
            }
            'F' if self.mode == Mode::Normal => {
                self.clear_pending();
                Self::run_command_if_known("link.follow_file", context)
            }
            'x' if self.mode == Mode::Normal => {
                self.clear_pending();
                Self::run_command_if_known("link.open_external", context)
            }
            _ => {
                self.clear_pending();
                Vec::new()
            }
        }
    }

    fn handle_ctrl_w_prefix(&mut self, key: Key, context: &Context<'_>) -> Vec<Effect> {
        let ch = match (key.code(), key.modifiers()) {
            (KeyCode::Char(c), Modifiers::NONE) => c,
            (KeyCode::Char(c), m) if m == Modifiers::CTRL => c,
            _ => {
                self.clear_pending();
                return Vec::new();
            }
        };
        self.clear_pending();
        let cmd = match ch {
            'h' => "window.focus_left",
            'j' => "window.focus_down",
            'k' => "window.focus_up",
            'l' => "window.focus_right",
            'w' => "window.focus_next",
            'q' | 'c' => "file.close",
            'v' | 's' => "workspace.split_right",
            'f' => "link.follow_split",
            _ => return Vec::new(),
        };
        Self::run_command_if_known(cmd, context)
    }

    fn handle_bracket_jump(
        &mut self,
        key: Key,
        context: &Context<'_>,
        cur: usize,
        dir: JumpDirection,
    ) -> Vec<Effect> {
        let (KeyCode::Char(c), Modifiers::NONE) = (key.code(), key.modifiers()) else {
            self.clear_pending();
            return Vec::new();
        };
        let count = self.effective_count();
        let target = match (dir, c) {
            (JumpDirection::Next, ']') | (JumpDirection::Prev, '[') => {
                structural_jump(context.document, ObjectKind::Section, dir, cur, count)
            }
            (_, '$') => structural_jump(context.document, ObjectKind::Math, dir, cur, count),
            (_, 'k') => structural_jump(context.document, ObjectKind::Link, dir, cur, count),
            (_, '-') => structural_jump(context.document, ObjectKind::OpenTask, dir, cur, count),
            (_, 'd') => diagnostic_jump(context.diagnostics, dir, cur, count),
            _ => None,
        };
        if let Some(t) = target {
            self.sticky_col = None;
            self.sticky_x = None;
            self.jumplist.push(Location {
                note: context.note,
                offset: cur,
            });
            self.apply_motion_target(context, cur, t, false, false)
        } else {
            self.clear_pending();
            if self.mode == Mode::OperatorPending {
                self.mode = Mode::Normal;
            }
            Vec::new()
        }
    }

    fn selection_for_caret(&self, context: &Context<'_>, target: usize) -> Selection {
        match self.mode {
            Mode::Visual(kind) => Selection {
                anchor: context.selection.anchor,
                head: target,
                kind: SelectionKind::Visual(kind),
            },
            _ => Selection::caret(target),
        }
    }

    fn apply_motion_target(
        &mut self,
        context: &Context<'_>,
        origin: usize,
        target: usize,
        inclusive: bool,
        linewise: bool,
    ) -> Vec<Effect> {
        if self.mode == Mode::OperatorPending
            && let Some(op) = self.operator
        {
            let range = if linewise {
                let l1 = line_of(context.text, origin.min(target));
                let l2 = line_of(context.text, origin.max(target));
                let s = context.text.line_range(l1).map(|r| r.start).unwrap_or(0);
                let e = context
                    .text
                    .line_range(l2)
                    .map(|r| r.end)
                    .unwrap_or(context.text.len_bytes());
                s..e
            } else {
                let low = origin.min(target);
                let high = origin.max(target);
                let end = if inclusive && high < context.text.len_bytes() {
                    context
                        .text
                        .next_grapheme_boundary(high)
                        .ok()
                        .flatten()
                        .unwrap_or(high)
                } else {
                    high
                };
                low..end
            };
            let reg = self.selected_register;
            self.clear_pending();
            self.mode = Mode::Normal;
            return self.apply_operator_on_range(context, op, range, linewise, reg);
        }
        self.clear_pending();
        let landed = if self.mode == Mode::Normal {
            clamp_normal_caret(context.text, target)
        } else {
            target
        };
        vec![Effect::Select(self.selection_for_caret(context, landed))]
    }

    fn apply_text_object(
        &mut self,
        context: &Context<'_>,
        scope: ObjectScope,
        spec: char,
        resolved: Option<ResolvedObject>,
    ) -> Vec<Effect> {
        let Some(obj) = resolved else {
            self.clear_pending();
            if self.mode == Mode::OperatorPending {
                self.mode = Mode::Normal;
            }
            return Vec::new();
        };
        if self.mode == Mode::OperatorPending
            && let Some(op) = self.operator
        {
            let reg = self.selected_register;
            self.clear_pending();
            self.mode = Mode::Normal;
            if op != Operator::Yank && !context.read_only {
                let rec = RecordedChange::OperatorTextObject {
                    op,
                    scope,
                    spec,
                    replacement: None,
                };
                if op == Operator::Change {
                    self.pending_change_template = Some(rec);
                } else {
                    self.last_change = Some(rec);
                }
            }
            return self.apply_operator_on_range(context, op, obj.range, obj.linewise, reg);
        }
        if matches!(self.mode, Mode::Visual(_)) {
            self.clear_pending();
            if obj.range.is_empty() {
                return Vec::new();
            }
            let head = context
                .text
                .prev_grapheme_boundary(obj.range.end)
                .ok()
                .flatten()
                .unwrap_or(obj.range.start);
            let kind = if obj.linewise {
                VisualKind::Line
            } else {
                VisualKind::Char
            };
            self.mode = Mode::Visual(kind);
            return vec![Effect::Select(Selection {
                anchor: obj.range.start,
                head,
                kind: SelectionKind::Visual(kind),
            })];
        }
        self.clear_pending();
        Vec::new()
    }

    fn execute_linewise_operator(
        &mut self,
        context: &Context<'_>,
        op: Operator,
        count: usize,
    ) -> Vec<Effect> {
        let cur = snap_grapheme(context.text, context.selection.head);
        let start_line = line_of(context.text, cur);
        let end_line =
            (start_line + count.saturating_sub(1)).min(context.text.line_count().saturating_sub(1));
        let start = context
            .text
            .line_range(start_line)
            .map(|r| r.start)
            .unwrap_or(0);
        let end = context
            .text
            .line_range(end_line)
            .map(|r| r.end)
            .unwrap_or(context.text.len_bytes());
        let reg = self.selected_register;
        self.clear_pending();
        self.mode = Mode::Normal;

        if !context.read_only {
            match op {
                Operator::Delete => {
                    self.last_change = Some(RecordedChange::DeleteLine { count });
                }
                Operator::Indent => {
                    self.last_change = Some(RecordedChange::IndentLine {
                        count,
                        indent: true,
                    });
                }
                Operator::Dedent => {
                    self.last_change = Some(RecordedChange::IndentLine {
                        count,
                        indent: false,
                    });
                }
                _ => {}
            }
        }
        self.apply_operator_on_range(context, op, start..end, true, reg)
    }

    fn execute_visual_operator(&mut self, context: &Context<'_>, op: Operator) -> Vec<Effect> {
        let reg = self.selected_register;
        let visual_kind = match self.mode {
            Mode::Visual(kind) => Some(kind),
            _ => None,
        };
        let linewise = matches!(visual_kind, Some(VisualKind::Line));
        let ranges = context.selection.ranges(context.text).unwrap_or_default();
        self.clear_pending();
        self.mode = Mode::Normal;

        if ranges.is_empty() {
            return vec![Effect::Select(Selection::caret(clamp_normal_caret(
                context.text,
                context.selection.head,
            )))];
        }
        if ranges.len() == 1 {
            if !context.read_only
                && matches!(
                    op,
                    Operator::Delete
                        | Operator::Change
                        | Operator::Indent
                        | Operator::Dedent
                        | Operator::ToggleCase
                )
            {
                let recorded = match visual_kind {
                    Some(VisualKind::Char) => record_extent(context.text, ranges[0].clone()).map(
                        |(lines, last_clusters)| RecordedChange::Visual {
                            op,
                            linewise: false,
                            lines,
                            last_clusters,
                            text: String::new(),
                        },
                    ),
                    Some(VisualKind::Line) => {
                        let lo = context.selection.anchor.min(context.selection.head);
                        let hi = context.selection.anchor.max(context.selection.head);
                        let lines =
                            line_of(context.text, hi).saturating_sub(line_of(context.text, lo));
                        Some(RecordedChange::Visual {
                            op,
                            linewise: true,
                            lines,
                            last_clusters: 0,
                            text: String::new(),
                        })
                    }
                    _ => None,
                };
                if recorded.is_some() {
                    self.pending_change_template = recorded;
                }
            }
            return self.apply_operator_on_range(context, op, ranges[0].clone(), linewise, reg);
        }

        let joined: String = ranges
            .iter()
            .filter_map(|r| context.text.slice(r.clone()).ok())
            .collect::<Vec<_>>()
            .join("\n");
        match op {
            Operator::Yank => {
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: joined,
                        linewise: false,
                    },
                    self.config.clipboard,
                );
                vec![Effect::Select(Selection::caret(ranges[0].start))]
            }
            Operator::Delete => {
                if context.read_only {
                    return vec![Effect::Select(Selection::caret(ranges[0].start))];
                }
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: joined,
                        linewise: false,
                    },
                    self.config.clipboard,
                );
                let edits: Vec<Edit> = ranges.iter().map(|r| Edit::new(r.clone(), "")).collect();
                vec![
                    Effect::Buffer(BufferEffect::Replace(edits)),
                    Effect::Select(Selection::caret(ranges[0].start)),
                ]
            }
            _ => vec![Effect::Select(Selection::caret(ranges[0].start))],
        }
    }

    fn apply_operator_on_range(
        &mut self,
        context: &Context<'_>,
        op: Operator,
        range: Range<usize>,
        linewise: bool,
        reg: Option<RegisterName>,
    ) -> Vec<Effect> {
        let slice = context.text.slice(range.clone()).unwrap_or_default();
        match op {
            Operator::Yank => {
                self.pending_change_template = None;
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: slice,
                        linewise,
                    },
                    self.config.clipboard,
                );

                vec![Effect::Select(Selection::caret(clamp_normal_caret(
                    context.text,
                    range.start,
                )))]
            }
            Operator::Delete => {
                if context.read_only {
                    self.pending_change_template = None;
                    return Vec::new();
                }
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: slice,
                        linewise,
                    },
                    self.config.clipboard,
                );
                if range.is_empty() {
                    self.pending_change_template = None;
                    return Vec::new();
                }
                if let Some(tpl) = self.pending_change_template.take() {
                    self.last_change = Some(tpl);
                }
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(range.clone(), "")])),
                    Effect::Select(Selection::caret(range.start)),
                ]
            }
            Operator::Change => {
                if context.read_only {
                    self.pending_change_template = None;
                    return Vec::new();
                }
                self.registers.write(
                    reg,
                    RegisterContent {
                        text: slice,
                        linewise,
                    },
                    self.config.clipboard,
                );

                let del_range = if linewise && range.end > range.start {
                    let last_line =
                        line_of(context.text, range.end.saturating_sub(1).max(range.start));
                    let content_end = context
                        .text
                        .line_content_range(last_line)
                        .map(|r| r.end)
                        .unwrap_or(range.end);
                    range.start..content_end
                } else {
                    range
                };
                let mut effects = self.enter_insert(context, del_range.start);
                if !del_range.is_empty() {
                    let sel = effects.pop();
                    effects.push(Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                        del_range, "",
                    )])));
                    if let Some(s) = sel {
                        effects.push(s);
                    }
                    self.insert_mutated = true;
                }
                effects
            }
            Operator::Indent | Operator::Dedent => {
                if context.read_only || range.is_empty() {
                    self.pending_change_template = None;
                    return Vec::new();
                }
                if let Some(tpl) = self.pending_change_template.take() {
                    self.last_change = Some(tpl);
                }
                let first_line = line_of(context.text, range.start);
                let last_line = line_of(context.text, range.end.saturating_sub(1).max(range.start));
                let mut edits = Vec::new();
                for line in first_line..=last_line {
                    let Ok(cr) = context.text.line_content_range(line) else {
                        continue;
                    };
                    if op == Operator::Indent {
                        edits.push(Edit::new(cr.start..cr.start, "  "));
                    } else if let Ok(text) = context.text.slice(cr.clone()) {
                        let strip = if text.starts_with("  ") {
                            2
                        } else if text.starts_with(' ') || text.starts_with('\t') {
                            1
                        } else {
                            0
                        };
                        if strip > 0 {
                            edits.push(Edit::new(cr.start..(cr.start + strip), ""));
                        }
                    }
                }
                let mut effects = Vec::new();
                if !edits.is_empty() {
                    effects.push(Effect::Buffer(BufferEffect::Replace(edits)));
                }
                if context.selection.kind != SelectionKind::Exclusive {
                    let line_start = context
                        .text
                        .line_range(first_line)
                        .map(|r| r.start)
                        .unwrap_or(0);
                    effects.push(Effect::Select(Selection::caret(line_start)));
                }
                effects
            }
            Operator::Lowercase | Operator::Uppercase | Operator::ToggleCase => {
                if context.read_only || range.is_empty() {
                    self.pending_change_template = None;
                    return Vec::new();
                }
                if let Some(tpl) = self.pending_change_template.take() {
                    self.last_change = Some(tpl);
                }
                let transformed: String = match op {
                    Operator::Lowercase => slice.to_lowercase(),
                    Operator::Uppercase => slice.to_uppercase(),
                    Operator::ToggleCase => toggle_case_str(&slice),
                    _ => slice,
                };
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                        range.clone(),
                        transformed,
                    )])),
                    Effect::Select(Selection::caret(range.start)),
                ]
            }
        }
    }

    fn execute_replace_char(
        &mut self,
        context: &Context<'_>,
        cur: usize,
        ch: char,
        count: usize,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        let line = line_of(context.text, cur);
        let Ok(cr) = context.text.line_content_range(line) else {
            return Vec::new();
        };
        let mut end = cur;
        let mut actual = 0usize;
        for _ in 0..count {
            if end >= cr.end {
                break;
            }
            if let Ok(Some(next)) = context.text.next_grapheme_boundary(end) {
                end = next.min(cr.end);
                actual += 1;
            } else {
                break;
            }
        }
        if actual == count && cur < end {
            let rep: String = std::iter::repeat_n(ch, count).collect();
            let landed = cur + rep.len() - ch.len_utf8();
            self.last_change = Some(RecordedChange::ReplaceChar { ch, count });
            vec![
                Effect::Buffer(BufferEffect::Replace(vec![Edit::new(cur..end, rep)])),
                Effect::Select(Selection::caret(landed)),
            ]
        } else {
            Vec::new()
        }
    }

    fn execute_delete_char(
        &mut self,
        context: &Context<'_>,
        cur: usize,
        count: usize,
        backward: bool,
        reg: Option<RegisterName>,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        let line = line_of(context.text, cur);
        let Ok(cr) = context.text.line_content_range(line) else {
            return Vec::new();
        };
        let range = if backward {
            let mut start = cur;
            for _ in 0..count {
                if start <= cr.start {
                    break;
                }
                if let Ok(Some(prev)) = context.text.prev_grapheme_boundary(start) {
                    start = prev.max(cr.start);
                } else {
                    break;
                }
            }
            start..cur
        } else {
            let mut end = cur;
            for _ in 0..count {
                if end >= cr.end {
                    break;
                }
                if let Ok(Some(next)) = context.text.next_grapheme_boundary(end) {
                    end = next.min(cr.end);
                } else {
                    break;
                }
            }
            cur..end
        };
        if range.is_empty() {
            return Vec::new();
        }
        let deleted = context.text.slice(range.clone()).unwrap_or_default();
        self.registers.write(
            reg,
            RegisterContent {
                text: deleted,
                linewise: false,
            },
            self.config.clipboard,
        );
        self.last_change = Some(RecordedChange::DeleteChar { count, backward });
        vec![
            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(range.clone(), "")])),
            Effect::Select(Selection::caret(range.start)),
        ]
    }

    fn execute_toggle_case(
        &mut self,
        context: &Context<'_>,
        cur: usize,
        count: usize,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        let line = line_of(context.text, cur);
        let Ok(cr) = context.text.line_content_range(line) else {
            return Vec::new();
        };
        let mut end = cur;
        let mut toggled = String::new();
        let mut last_cluster_start = cur;
        for _ in 0..count {
            if end >= cr.end {
                break;
            }
            if let Ok(Some(next)) = context.text.next_grapheme_boundary(end) {
                let cluster_end = next.min(cr.end);
                let chunk = context.text.slice(end..cluster_end).unwrap_or_default();
                last_cluster_start = cur + toggled.len();
                toggled.push_str(&toggle_case_str(&chunk));
                end = cluster_end;
            } else {
                break;
            }
        }
        if cur >= end {
            return Vec::new();
        }
        self.last_change = Some(RecordedChange::ToggleCase { count });
        let next_caret = if end < cr.end {
            cur + toggled.len()
        } else {
            last_cluster_start
        };
        vec![
            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(cur..end, toggled)])),
            Effect::Select(Selection::caret(next_caret)),
        ]
    }

    fn execute_paste(
        &mut self,
        context: &Context<'_>,
        cur: usize,
        content: &RegisterContent,
        after: bool,
    ) -> Vec<Effect> {
        let line = line_of(context.text, cur);
        let insert_at = if content.linewise {
            if after {
                context
                    .text
                    .line_range(line)
                    .map(|r| r.end)
                    .unwrap_or(context.text.len_bytes())
            } else {
                context.text.line_range(line).map(|r| r.start).unwrap_or(0)
            }
        } else if after {
            let cr_end = context
                .text
                .line_content_range(line)
                .map(|r| r.end)
                .unwrap_or(cur);
            if cur < cr_end {
                context
                    .text
                    .next_grapheme_boundary(cur)
                    .ok()
                    .flatten()
                    .unwrap_or(cr_end)
                    .min(cr_end)
            } else {
                cr_end
            }
        } else {
            cur
        };
        vec![
            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                insert_at..insert_at,
                content.text.clone(),
            )])),
            Effect::Select(Selection::caret(insert_at)),
        ]
    }

    fn execute_dot_repeat(
        &mut self,
        context: &Context<'_>,
        cur: usize,
        dot_count: Option<usize>,
    ) -> Vec<Effect> {
        if context.read_only {
            return Vec::new();
        }
        let Some(mut change) = self.last_change.clone() else {
            return Vec::new();
        };
        let effects = match &change {
            RecordedChange::Insert { text } => {
                if text.is_empty() {
                    Vec::new()
                } else {
                    vec![
                        Effect::Buffer(BufferEffect::OpenUndoSession),
                        Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                            cur..cur,
                            text.clone(),
                        )])),
                        Effect::Buffer(BufferEffect::CloseUndoSession),
                        Effect::Select(Selection::caret(cur + text.len())),
                    ]
                }
            }
            RecordedChange::DeleteLine { count } => {
                self.execute_linewise_operator(context, Operator::Delete, *count)
            }
            RecordedChange::DeleteChar { count, backward } => {
                self.execute_delete_char(context, cur, *count, *backward, None)
            }
            RecordedChange::ReplaceChar { ch, count } => {
                self.execute_replace_char(context, cur, *ch, *count)
            }
            RecordedChange::DeleteToLineEnd => {
                let line = line_of(context.text, cur);
                if let Ok(cr) = context.text.line_content_range(line)
                    && cur < cr.end
                {
                    vec![
                        Effect::Buffer(BufferEffect::Replace(vec![Edit::new(cur..cr.end, "")])),
                        Effect::Select(Selection::caret(cur)),
                    ]
                } else {
                    Vec::new()
                }
            }
            RecordedChange::ToggleCase { count } => self.execute_toggle_case(context, cur, *count),
            RecordedChange::IndentLine { count, indent } => {
                let op = if *indent {
                    Operator::Indent
                } else {
                    Operator::Dedent
                };
                self.execute_linewise_operator(context, op, *count)
            }
            RecordedChange::OperatorTextObject {
                op,
                scope,
                spec,
                replacement,
            } => {
                if let Some(obj) =
                    resolve_text_object(context.text, context.document, *scope, *spec, cur)
                {
                    if *op == Operator::Change {
                        let rep = replacement.clone().unwrap_or_default();
                        let end_caret = obj.range.start + rep.len();
                        vec![
                            Effect::Buffer(BufferEffect::Replace(vec![Edit::new(obj.range, rep)])),
                            Effect::Select(Selection::caret(end_caret)),
                        ]
                    } else {
                        self.apply_operator_on_range(context, *op, obj.range, obj.linewise, None)
                    }
                } else {
                    Vec::new()
                }
            }
            RecordedChange::OperatorWord {
                op,
                count,
                big_word,
                replacement,
            } => {
                let target = move_word_forward(context.text, cur, *count, *big_word);
                if *op == Operator::Change {
                    let rep = replacement.clone().unwrap_or_default();
                    let end_caret = cur + rep.len();
                    vec![
                        Effect::Buffer(BufferEffect::Replace(vec![Edit::new(cur..target, rep)])),
                        Effect::Select(Selection::caret(end_caret)),
                    ]
                } else {
                    self.apply_operator_on_range(context, *op, cur..target, false, None)
                }
            }
            RecordedChange::ChangeExtent {
                lines,
                last_clusters,
                text,
            } => {
                let end = extent_end(context.text, cur, *lines, *last_clusters);
                let caret = cur + text.len();
                vec![
                    Effect::Buffer(BufferEffect::OpenUndoSession),
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                        cur..end,
                        text.clone(),
                    )])),
                    Effect::Buffer(BufferEffect::CloseUndoSession),
                    Effect::Select(Selection::caret(caret)),
                ]
            }
            RecordedChange::Visual {
                op,
                linewise,
                lines,
                last_clusters,
                text,
            } => {
                let range = if *linewise {
                    let first = line_of(context.text, cur);
                    let last = (first + *lines).min(context.text.line_count().saturating_sub(1));
                    let start = context.text.line_range(first).map(|r| r.start).unwrap_or(0);
                    let end = context
                        .text
                        .line_range(last)
                        .map(|r| r.end)
                        .unwrap_or(context.text.len_bytes());
                    start..end
                } else {
                    cur..extent_end(context.text, cur, *lines, *last_clusters)
                };
                if *op == Operator::Change {
                    let del_range = if *linewise && range.end > range.start {
                        let last_line =
                            line_of(context.text, range.end.saturating_sub(1).max(range.start));
                        let content_end = context
                            .text
                            .line_content_range(last_line)
                            .map(|r| r.end)
                            .unwrap_or(range.end);
                        range.start..content_end
                    } else {
                        range
                    };
                    let caret = del_range.start + text.len();
                    vec![
                        Effect::Buffer(BufferEffect::OpenUndoSession),
                        Effect::Buffer(BufferEffect::Replace(vec![Edit::new(
                            del_range,
                            text.clone(),
                        )])),
                        Effect::Buffer(BufferEffect::CloseUndoSession),
                        Effect::Select(Selection::caret(caret)),
                    ]
                } else {
                    self.apply_operator_on_range(context, *op, range, *linewise, None)
                }
            }
            RecordedChange::Replace { text, count } => {
                let used_count = dot_count.unwrap_or(*count).max(1);
                if text.is_empty() {
                    Vec::new()
                } else {
                    let repeated = text.repeat(used_count);
                    let clusters = used_count.saturating_mul(grapheme_count(text));
                    let end = advance_clusters_on_line(context.text, cur, clusters);
                    let edit = Edit::new(cur..end, repeated.clone());
                    let mut after_content: Option<TextBuffer> = None;
                    if let Loaded::Editable(mut next_buf) =
                        TextBuffer::load(context.text.text().into_bytes())
                        && next_buf.apply(std::slice::from_ref(&edit)).is_ok()
                    {
                        after_content = Some(next_buf);
                    }
                    let land_buf: &Content = after_content.as_deref().unwrap_or(context.text);
                    let caret = esc_land(land_buf, cur + repeated.len());
                    let updated = RecordedChange::Replace {
                        text: text.clone(),
                        count: used_count,
                    };
                    change = updated;
                    vec![
                        Effect::Buffer(BufferEffect::OpenUndoSession),
                        Effect::Buffer(BufferEffect::Replace(vec![edit])),
                        Effect::Buffer(BufferEffect::CloseUndoSession),
                        Effect::Select(Selection::caret(caret)),
                    ]
                }
            }
            RecordedChange::Command { name, count } => {
                if context.commands.label(name).is_some() {
                    vec![Effect::Run(Invocation {
                        name: name.clone(),
                        count: *count,
                    })]
                } else {
                    Vec::new()
                }
            }
        };

        self.last_change = Some(change);
        effects
    }
}

impl Engine for VimEngine {
    fn step(mut self, input: Input, context: &Context<'_>) -> StepOutcome<Self> {
        self.last_note = Some(context.note);
        match input {
            Input::Timeout => {
                let mut effects = Vec::new();
                if self.user_keymap_pending && !self.pending_keys.is_empty() {
                    let exact = self
                        .mode
                        .map_mode()
                        .and_then(|mm| self.config.maps.get(&mm))
                        .and_then(|ms| ms.iter().find(|m| m.lhs == self.pending_keys).cloned());
                    if let Some(mapping) = exact {
                        let count = self.has_explicit_count();
                        self.pending_keys.clear();
                        self.user_keymap_pending = false;
                        self.which_key_open = false;
                        effects = self.execute_map_target(&mapping.rhs, count, context);
                    } else {
                        let replay = std::mem::take(&mut self.pending_keys);
                        self.user_keymap_pending = false;
                        self.which_key_open = false;
                        effects = self.replay_keys(&replay, context);
                    }
                } else {
                    self.clear_pending();
                    if self.mode == Mode::OperatorPending {
                        self.mode = Mode::Normal;
                    }
                }
                StepOutcome {
                    engine: self,
                    effects,
                    consumed: true,
                }
            }
            Input::Text(text) => {
                let effects = match self.mode {
                    Mode::Insert => self.step_insert_text(&text, context),
                    Mode::Replace => self.step_replace_text(&text, context),
                    Mode::Search | Mode::CommandLine => {
                        self.input_buffer.push_str(&text);
                        Vec::new()
                    }
                    _ => Vec::new(),
                };
                StepOutcome {
                    engine: self,
                    effects,
                    consumed: true,
                }
            }
            Input::Key(key) => {
                if Self::is_esc_key(key) {
                    let (effects, consumed) = self.handle_esc(context);
                    return StepOutcome {
                        engine: self,
                        effects,
                        consumed,
                    };
                }
                if self.confirm.is_none()
                    && self.prefix == PrefixState::None
                    && let Some(effects) = self.try_user_keymap(key, context)
                {
                    return StepOutcome {
                        engine: self,
                        effects,
                        consumed: true,
                    };
                }
                let effects = self.dispatch_builtin_key(key, context);
                StepOutcome {
                    engine: self,
                    effects,
                    consumed: true,
                }
            }
        }
    }

    fn edited(mut self, applied: &[AppliedEdit]) -> Self {
        if let Some(note) = self.last_note {
            self.jumplist.edited(note, applied);
        }
        if let Some(conf) = &mut self.confirm {
            for r in &mut conf.remaining {
                r.start = map_offset(applied, r.start, Bias::Before);
                r.end = map_offset(applied, r.end, Bias::After);
            }
        }
        self
    }

    fn mode(&self) -> Mode {
        self.mode
    }

    fn pending(&self) -> &[Key] {
        &self.pending_keys
    }

    fn continuations(&self, context: &Context<'_>) -> Vec<Continuation> {
        if self.pending_keys.is_empty() && self.prefix == PrefixState::None {
            return Vec::new();
        }
        let mut out = Vec::new();

        if !self.pending_keys.is_empty()
            && let Some(map_mode) = self.mode.map_mode()
            && let Some(mappings) = self.config.maps.get(&map_mode)
        {
            for m in mappings {
                if m.lhs.len() > self.pending_keys.len() && m.lhs.starts_with(&self.pending_keys) {
                    let next_key = m.lhs[self.pending_keys.len()];
                    let label = if m.lhs.len() == self.pending_keys.len() + 1 {
                        match &m.rhs {
                            MapTarget::Command(name) => {
                                let Some(lbl) = context.commands.label(name) else {
                                    continue;
                                };
                                lbl
                            }
                            MapTarget::Keys(ks) => ks.iter().map(Key::to_string).collect(),
                        }
                    } else {
                        "+prefix".to_owned()
                    };
                    if !out.iter().any(|c: &Continuation| c.key == next_key) {
                        out.push(Continuation {
                            key: next_key,
                            label,
                        });
                    }
                }
            }
        }

        let builtins: &[(&str, char)] = match self.prefix {
            PrefixState::G => &[
                ("first line", 'g'),
                ("visual down", 'j'),
                ("visual up", 'k'),
                ("follow link", 'f'),
                ("follow link", 'F'),
                ("open url", 'x'),
                ("lowercase", 'u'),
                ("uppercase", 'U'),
                ("toggle case", '~'),
            ],
            PrefixState::Z => &[
                ("center line", 'z'),
                ("top line", 't'),
                ("bottom line", 'b'),
            ],
            PrefixState::CtrlW => &[
                ("focus left", 'h'),
                ("focus down", 'j'),
                ("focus up", 'k'),
                ("focus right", 'l'),
                ("cycle pane", 'w'),
                ("split right", 'v'),
                ("close pane", 'q'),
                ("follow in split", 'f'),
            ],
            PrefixState::CloseBracket => &[
                ("next heading", ']'),
                ("next math", '$'),
                ("next link", 'k'),
                ("next open task", '-'),
                ("next diagnostic", 'd'),
            ],
            PrefixState::OpenBracket => &[
                ("prev heading", '['),
                ("prev math", '$'),
                ("prev link", 'k'),
                ("prev open task", '-'),
                ("prev diagnostic", 'd'),
            ],
            PrefixState::TextObject(_) => &[
                ("heading section", 'h'),
                ("math", '$'),
                ("link", 'l'),
                ("fenced code", 'c'),
                ("word", 'w'),
            ],
            _ => &[],
        };
        for &(label, ch) in builtins {
            if let Ok(k) = Key::char(ch)
                && !out.iter().any(|c| c.key == k)
            {
                out.push(Continuation {
                    key: k,
                    label: label.to_owned(),
                });
            }
        }
        out
    }
}

fn record_extent(text: &Content, range: Range<usize>) -> Option<(usize, usize)> {
    let start_col = text.grapheme_column(range.start).ok()?;
    let end_col = text.grapheme_column(range.end).ok()?;
    let lines = line_of(text, range.end) - line_of(text, range.start);
    let last_clusters = if lines == 0 {
        end_col - start_col
    } else {
        end_col
    };
    Some((lines, last_clusters))
}

fn advance_on_line(text: &Content, line: usize, column: usize) -> usize {
    text.offset_at_grapheme_column(line, column)
        .expect("a line index below the line count is in range")
}

fn extent_end(text: &Content, caret: usize, lines: usize, last_clusters: usize) -> usize {
    let line = line_of(text, caret);
    let column = text
        .grapheme_column(caret)
        .expect("the dot-repeat caret is snapped to a grapheme boundary");
    if lines == 0 {
        advance_on_line(text, line, column + last_clusters)
    } else if line + lines < text.line_count() {
        advance_on_line(text, line + lines, last_clusters)
    } else {
        text.len_bytes()
    }
}

fn toggle_case_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_uppercase() {
            for lc in c.to_lowercase() {
                out.push(lc);
            }
        } else if c.is_lowercase() {
            for uc in c.to_uppercase() {
                out.push(uc);
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn find_all_matches(haystack: &str, needle: &str, case_insensitive: bool) -> Vec<Range<usize>> {
    if needle.is_empty() {
        return Vec::new();
    }
    if !case_insensitive {
        let mut out = Vec::new();
        let mut start = 0;
        while let Some(pos) = haystack[start..].find(needle) {
            let abs = start + pos;
            out.push(abs..(abs + needle.len()));
            start = abs + needle.len();
        }
        return out;
    }
    let needle_lower: Vec<char> = needle.chars().flat_map(char::to_lowercase).collect();
    if needle_lower.is_empty() {
        return Vec::new();
    }
    let chars: Vec<(usize, char)> = haystack.char_indices().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let mut ni = 0;
        let mut j = i;
        while j < chars.len() && ni < needle_lower.len() {
            let lowered: Vec<char> = chars[j].1.to_lowercase().collect();
            if needle_lower[ni..].starts_with(&lowered) {
                ni += lowered.len();
                j += 1;
            } else {
                break;
            }
        }
        if ni == needle_lower.len() {
            let start_byte = chars[i].0;
            let end_byte = if j < chars.len() {
                chars[j].0
            } else {
                haystack.len()
            };
            out.push(start_byte..end_byte);
            i = j;
        } else {
            i += 1;
        }
    }
    out
}

fn split_graphemes(s: &str) -> Vec<&str> {
    let Loaded::Editable(buf) = TextBuffer::load(s.as_bytes().to_vec()) else {
        return s
            .char_indices()
            .map(|(i, c)| &s[i..i + c.len_utf8()])
            .collect();
    };
    let mut out = Vec::new();
    let mut off = 0;
    while let Ok(Some(next)) = buf.next_grapheme_boundary(off) {
        out.push(&s[off..next]);
        off = next;
    }
    out
}

fn grapheme_count(s: &str) -> usize {
    let Loaded::Editable(buf) = TextBuffer::load(s.as_bytes().to_vec()) else {
        return s.chars().count();
    };
    let mut count = 0;
    let mut off = 0;
    while let Ok(Some(next)) = buf.next_grapheme_boundary(off) {
        count += 1;
        off = next;
    }
    count
}

fn pop_last_grapheme(s: &mut String) {
    if s.is_empty() {
        return;
    }
    let Loaded::Editable(buf) = TextBuffer::load(s.as_bytes().to_vec()) else {
        let _ = s.pop();
        return;
    };
    if let Ok(Some(prev)) = buf.prev_grapheme_boundary(buf.len_bytes()) {
        s.truncate(prev);
    } else {
        s.clear();
    }
}

fn advance_clusters_on_line(content: &Content, start: usize, clusters: usize) -> usize {
    let line = line_of(content, start);
    let cr_end = content
        .line_content_range(line)
        .map(|r| r.end)
        .unwrap_or(start);
    let mut end = start;
    for _ in 0..clusters {
        if end >= cr_end {
            break;
        }
        if let Ok(Some(next)) = content.next_grapheme_boundary(end) {
            end = next.min(cr_end);
        } else {
            break;
        }
    }
    end
}
