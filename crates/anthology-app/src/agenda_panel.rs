use std::fs;
use std::path::Path;
use std::sync::{Arc, Mutex};

use anthology_vault::agenda::{Priority, SectionKind};
use anthology_vault::agenda_index::{Action as AgendaAction, TaskDate, VaultPath};
use anthology_vault::dates::MONTHS;
use anthology_vault::disk_guard::read_guarded;
use anthology_vault::vault_index::VaultIndex;
use anthology_vault::writeback::{
    Request as WriteBackRequest, Verdict, apply_to_disk, body_of, run as run_writeback, stored_at,
};
use gpui::prelude::FluentBuilder;
use gpui::{
    App, Context, FocusHandle, FontWeight, InteractiveElement, IntoElement, KeyDownEvent,
    MouseButton, ParentElement, ScrollHandle, SharedString, StatefulInteractiveElement, Styled,
    Window, div, px,
};
use jiff::civil::Date;

use crate::a11y::{
    LABEL_AGENDA_CHECKBOX, LABEL_AGENDA_REPEAT, a11y_tooltip, agenda_ignored_token_label,
    agenda_section_flagged_label,
};
use crate::agenda_view::{AgendaNavItem, AgendaState, section_title};
use crate::icons::Icon;
use crate::pill::{PillState, date_label};
use crate::ui_chrome::render_keybind_footer;
use crate::vault::VaultSource;
use crate::workspace_view::{WorkspaceView, vault_relative_path};

pub const AGENDA_MAX_W: f32 = 860.0;
pub const AGENDA_ROW_H: f32 = 34.0;
pub const AGENDA_SECTION_H: f32 = 30.0;
pub const AGENDA_CHECKBOX_SIZE: f32 = 14.0;

pub struct AgendaPanel {
    open: bool,
    focus: FocusHandle,
    scroll: ScrollHandle,
    state: Option<AgendaState>,
}

impl AgendaPanel {
    pub fn new(focus: FocusHandle) -> Self {
        Self {
            open: false,
            focus,
            scroll: ScrollHandle::new(),
            state: None,
        }
    }

    pub fn is_open(&self) -> bool {
        self.open
    }

    pub fn set_open(&mut self, open: bool) {
        self.open = open;
    }

    pub fn focus_handle(&self) -> &FocusHandle {
        &self.focus
    }

    pub fn focus(&self, window: &mut Window) {
        window.focus(&self.focus);
    }

    pub fn is_focused(&self, window: &Window) -> bool {
        self.focus.is_focused(window)
    }

    pub fn state(&self) -> Option<&AgendaState> {
        self.state.as_ref()
    }

    pub fn state_mut(&mut self) -> Option<&mut AgendaState> {
        self.state.as_mut()
    }

    pub fn has_state(&self) -> bool {
        self.state.is_some()
    }

    pub fn ensure_state(&mut self, vault: Option<&dyn VaultSource>, today: Date) {
        if let Some(agenda) = self.state.as_mut() {
            if agenda.today() != today {
                agenda.set_today(today);
            }
            return;
        }
        let state = match vault {
            Some(vault) => AgendaState::build_for_vault(vault, today),
            None => AgendaState::empty(today),
        };
        self.state = Some(state);
    }

    pub fn ensure_state_from_shared(
        &mut self,
        vault_index: Option<Arc<Mutex<VaultIndex>>>,
        today: Date,
    ) {
        if let Some(agenda) = self.state.as_mut() {
            if agenda.today() != today {
                agenda.set_today(today);
            }
            return;
        }
        let state = match vault_index {
            Some(shared) => AgendaState::from_shared(shared, today),
            None => AgendaState::empty(today),
        };
        self.state = Some(state);
    }

    pub fn reload_from_shared(&mut self) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.reload_from_shared();
        }
    }

    pub fn sync_file_from_shared(&mut self, rel_path: &Path) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.sync_file_from_shared(rel_path);
        }
    }

    pub fn rebuild_if_loaded(&mut self, vault: &dyn VaultSource, today: Date) {
        if self.state.is_some() {
            self.state = Some(AgendaState::build_for_vault(vault, today));
        }
    }

    pub fn set_today(&mut self, today: Date) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.set_today(today);
        }
    }

    pub fn refresh_file_from_disk(&mut self, vault_root: &Path, rel_path: &Path) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.refresh_file_from_disk(vault_root, rel_path);
        }
    }

    pub fn refresh_file_from_text(&mut self, rel_path: &Path, text: &str) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.refresh_file_from_text(rel_path, text);
        }
    }

    pub fn refresh_file_from_bytes(&mut self, rel_path: &Path, bytes: Vec<u8>, text: &str) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.refresh_file_from_bytes(rel_path, bytes, text);
        }
    }

    pub fn remove_file(&mut self, rel_path: &Path) {
        if let Some(agenda) = self.state.as_mut() {
            agenda.remove_file(rel_path);
        }
    }

    pub fn indexed_bytes(&self, rel_path: &Path) -> Option<Vec<u8>> {
        self.state
            .as_ref()
            .and_then(|agenda| agenda.indexed_bytes(rel_path))
    }

    pub(crate) fn sync_open_tabs(view: &mut WorkspaceView, cx: &App) {
        let Some(vault_root) = view.vault().map(|v| v.root().to_path_buf()) else {
            return;
        };
        let Some(agenda) = view.agenda.state.as_mut() else {
            return;
        };
        for pane in view.workspace.panes() {
            for tab in pane.tabs() {
                let editor = tab.editor.read(cx);
                let text = editor.note().text();
                let Some(file_path) = text.file_path() else {
                    continue;
                };
                if let Some(rel) = vault_relative_path(&vault_root, file_path) {
                    let body = text.text();
                    agenda.refresh_file_from_text(&rel, &body);
                }
            }
        }
    }

    pub(crate) fn toggle(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if view.agenda.open {
            view.agenda.open = false;
            if view.is_backlinks_panel_visible() {
                view.refresh_backlinks_for_active(cx);
            }
            if view.is_versions_panel_visible() {
                view.refresh_versions_panel(cx);
            }
            view.focus_current(window, cx);
            cx.notify();
            return;
        }
        view.clear_modal();
        let today = view.current_today();
        let shared = view.ensure_vault_index();
        view.agenda.ensure_state_from_shared(shared, today);
        Self::sync_open_tabs(view, cx);
        if let Some(agenda) = view.agenda.state.as_mut() {
            agenda.select_first_task_or_header();
        }
        view.agenda.open = true;
        view.agenda.focus(window);
        cx.notify();
    }

    pub(crate) fn apply_action(
        view: &mut WorkspaceView,
        rel_path: &Path,
        byte_offset: usize,
        action: AgendaAction,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(vault_root) = view.vault().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let full_path = vault_root.join(rel_path);
        let canonical = fs::canonicalize(&full_path).unwrap_or(full_path.clone());
        let today = view.current_today();
        view.registry.set_today(today);
        let Ok(task_date) = TaskDate::new(today) else {
            return false;
        };
        let vault_path = VaultPath::new(rel_path);

        let mut agenda_refreshed = false;
        let updated_text = if let Some((pane, index)) = view.find_tab_by_path(&canonical, cx) {
            let editor = view.workspace.panes()[pane].tabs()[index].editor.clone();
            match action {
                AgendaAction::Done => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.toggle_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                AgendaAction::Cancel => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.cancel_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                other => {
                    let current_text = editor.read(cx).note().text().text();
                    let bytes = current_text.as_bytes();
                    let stored = stored_at(bytes, byte_offset);
                    let request = WriteBackRequest::Act {
                        stored,
                        today: task_date,
                        action: other,
                    };
                    let outcome = run_writeback(&vault_path, bytes, &request);
                    match outcome.verdict {
                        Verdict::Written(_) => {
                            let Ok(next_text) = std::str::from_utf8(body_of(&outcome.file)) else {
                                return false;
                            };
                            let replaced = editor.update(cx, |editor, cx| {
                                editor.replace_buffer_text_preserving_save(next_text, cx)
                            });
                            if !replaced {
                                return false;
                            }
                            Some(next_text.to_owned())
                        }
                        Verdict::Refused(_) | Verdict::Aborted(_) => None,
                    }
                }
            }
        } else {
            let indexed_bytes = match view.agenda.indexed_bytes(rel_path) {
                Some(bytes) => bytes,
                None => match read_guarded(&canonical) {
                    Ok(guarded) => guarded.bytes,
                    Err(err) => {
                        view.set_immediate_error_toast(err.to_string(), cx);
                        return false;
                    }
                },
            };
            let stored = stored_at(&indexed_bytes, byte_offset);
            let request = WriteBackRequest::Act {
                stored,
                today: task_date,
                action,
            };
            let disk = match apply_to_disk(&canonical, &vault_path, &request) {
                Ok(disk) => disk,
                Err(err) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(err.to_string(), cx);
                    return false;
                }
            };
            match disk.outcome.verdict {
                Verdict::Written(_) => {
                    let body = std::str::from_utf8(body_of(&disk.outcome.file))
                        .ok()
                        .map(str::to_owned);
                    if let (Some(agenda), Some(text)) =
                        (view.agenda.state.as_mut(), body.as_deref())
                    {
                        agenda.refresh_file_from_bytes(rel_path, disk.outcome.file.clone(), text);
                        agenda_refreshed = true;
                    }
                    body
                }
                Verdict::Refused(refusal) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(refusal.to_string(), cx);
                    None
                }
                Verdict::Aborted(abort) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(abort.to_string(), cx);
                    None
                }
            }
        };

        if let Some(body) = updated_text {
            view.update_indexes_after_text_write(rel_path, &body, agenda_refreshed, cx);
            cx.notify();
            true
        } else {
            false
        }
    }

    pub(crate) fn handle_key_down(
        view: &mut WorkspaceView,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if !view.agenda.open || view.has_modal() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if view.panel_ctrl_w_pending {
            view.panel_ctrl_w_pending = false;
            if matches!(key, "q" | "c") && !mods.alt && !mods.platform {
                view.toggle_agenda(window, cx);
                cx.stop_propagation();
            }
            return;
        }

        if mods.control && !mods.alt && !mods.platform && key.eq_ignore_ascii_case("w") {
            view.panel_ctrl_w_pending = true;
            cx.stop_propagation();
            return;
        }

        if key == "escape" {
            view.toggle_agenda(window, cx);
            cx.stop_propagation();
            return;
        }

        if mods.platform {
            if key == "enter"
                && let Some(task) = view
                    .agenda
                    .state
                    .as_ref()
                    .and_then(AgendaState::selected_task)
            {
                let rel_path = task.rel_path;
                let offset = task.byte_offset;
                view.agenda.open = false;
                view.open_note_path(&rel_path, true, Some(offset), window, cx);
                cx.stop_propagation();
            }
            return;
        }

        if key == "up" || (!mods.control && !mods.alt && key == "k") {
            if let Some(agenda) = view.agenda.state.as_mut() {
                agenda.move_up();
                view.agenda.scroll.scroll_to_item(agenda.selected_index());
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && key == "j") {
            if let Some(agenda) = view.agenda.state.as_mut() {
                agenda.move_down();
                view.agenda.scroll.scroll_to_item(agenda.selected_index());
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if !mods.control && !mods.alt && key.eq_ignore_ascii_case("g") {
            if let Some(agenda) = view.agenda.state.as_mut() {
                if mods.shift {
                    agenda.select_last();
                } else {
                    agenda.select_first();
                }
                view.agenda.scroll.scroll_to_item(agenda.selected_index());
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "left" || (!mods.control && !mods.alt && key == "h") {
            if let Some(agenda) = view.agenda.state.as_mut() {
                agenda.collapse_selected();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "right" || (!mods.control && !mods.alt && key == "l") {
            if let Some(agenda) = view.agenda.state.as_mut() {
                agenda.expand_selected();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "enter" {
            let selected = view
                .agenda
                .state
                .as_ref()
                .and_then(AgendaState::selected_item);
            match selected {
                Some(AgendaNavItem::Task(task)) => {
                    let origin = view.current_jump_origin(cx);
                    view.agenda.open = false;
                    if view.open_note_path(
                        &task.rel_path,
                        false,
                        Some(task.byte_offset),
                        window,
                        cx,
                    ) && let Some((loc, list)) = origin
                    {
                        view.push_jump_into_focused(loc, list, cx);
                    }
                }
                Some(AgendaNavItem::Section { kind, .. }) => {
                    if let Some(agenda) = view.agenda.state.as_mut() {
                        agenda.toggle_section(kind);
                    }
                    cx.notify();
                }
                None => {}
            }
            cx.stop_propagation();
            return;
        }

        if key == "space"
            && !mods.control
            && !mods.alt
            && !mods.shift
            && let Some(task) = view
                .agenda
                .state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            view.toggle_agenda_task(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && !mods.shift
            && key == "x"
            && let Some(task) = view
                .agenda
                .state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            view.cancel_agenda_task(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && (key == "D" || (mods.shift && key.eq_ignore_ascii_case("d")))
            && let Some(task) = view
                .agenda
                .state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            view.defer_agenda_task_one_day(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && !mods.shift
            && key == "d"
            && let Some(task) = view
                .agenda
                .state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            let rel_path = task.rel_path;
            let offset = task.byte_offset;
            view.agenda.open = false;
            if view.open_note_path(&rel_path, false, Some(offset), window, cx)
                && let Some(editor) = view.focused_editor().cloned()
            {
                editor.update(cx, |ed, cx| ed.open_date_popover(cx));
            }
            cx.stop_propagation();
        }
    }

    pub(crate) fn render(
        view: &WorkspaceView,
        cx: &mut Context<WorkspaceView>,
    ) -> impl IntoElement {
        let theme = view.theme();
        let today = view.current_today();
        let month = MONTHS[usize::from(today.month().unsigned_abs()) - 1];
        let date_str = format!("{month} {}, {}", today.day(), today.year());

        let (open_tasks, note_count, items, selected_index) = match view.agenda.state.as_ref() {
            Some(agenda) => (
                agenda.total_open_tasks(),
                agenda.open_task_note_count(),
                agenda.visible_items(),
                agenda.selected_index(),
            ),
            None => (0, 0, Vec::new(), 0),
        };
        let summary = format!(
            "{open_tasks} open {} in {note_count} {}",
            if open_tasks == 1 { "task" } else { "tasks" },
            if note_count == 1 { "note" } else { "notes" }
        );

        let tag_look = theme.pill_look(PillState::Tag);
        let mut list = div()
            .id("agenda-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .w_full()
            .max_w(px(AGENDA_MAX_W))
            .px(px(28.0))
            .py(px(12.0))
            .gap(px(2.0))
            .overflow_y_scroll()
            .track_scroll(&view.agenda.scroll);

        if let Some(progress) = view.indexing_progress() {
            list =
                list.child(view.render_indexing_progress(
                    progress,
                    "Scanning vault notes to build the Agenda.",
                ));
        } else if items.is_empty() {
            list = list.child(
                div()
                    .py(px(24.0))
                    .text_size(px(14.0))
                    .text_color(theme.text_muted)
                    .child("No open tasks in this vault."),
            );
        } else {
            let mut last_upcoming_date: Option<Date> = None;
            let hover_bg = theme.hover;
            for (idx, item) in items.into_iter().enumerate() {
                let is_selected = idx == selected_index;
                match item {
                    AgendaNavItem::Section {
                        kind,
                        count,
                        flagged,
                        collapsed,
                    } => {
                        if kind != SectionKind::Upcoming {
                            last_upcoming_date = None;
                        }
                        let is_overdue = kind == SectionKind::Overdue;
                        let chevron_icon = if collapsed {
                            Icon::ChevronRight
                        } else {
                            Icon::ChevronDown
                        };
                        let header_color = if is_overdue {
                            theme.danger
                        } else {
                            theme.text_secondary
                        };
                        let rule_color = if is_overdue {
                            theme.danger_line
                        } else {
                            theme.border
                        };
                        list = list.child(
                            div()
                                .id(("agenda-section", idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(AGENDA_SECTION_H))
                                .mt(px(if idx == 0 { 0.0 } else { 10.0 }))
                                .px(px(8.0))
                                .rounded(px(5.0))
                                .border_b_1()
                                .border_color(rule_color)
                                .cursor_pointer()
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(6.0))
                                        .text_size(px(12.5))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(header_color)
                                        .child(chevron_icon.render(12.0, header_color))
                                        .child(section_title(kind))
                                        .child(
                                            div()
                                                .text_color(if is_overdue {
                                                    theme.danger
                                                } else {
                                                    theme.text_muted
                                                })
                                                .font_weight(FontWeight::NORMAL)
                                                .child(SharedString::from(count.to_string())),
                                        )
                                        .when(flagged > 0, |el| {
                                            el.child(
                                                div()
                                                    .id(("agenda-section-flagged", idx))
                                                    .flex()
                                                    .flex_row()
                                                    .items_center()
                                                    .gap(px(4.0))
                                                    .text_color(theme.danger)
                                                    .tooltip(a11y_tooltip(
                                                        agenda_section_flagged_label(flagged),
                                                        theme.clone(),
                                                    ))
                                                    .child("\u{00B7}")
                                                    .child(
                                                        Icon::AlertTriangle
                                                            .render(12.0, theme.danger),
                                                    )
                                                    .child(SharedString::from(flagged.to_string())),
                                            )
                                        }),
                                )
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    cx.stop_propagation();
                                    if let Some(agenda) = this.agenda.state.as_mut() {
                                        agenda.select(idx);
                                        agenda.toggle_section(kind);
                                    }
                                    cx.notify();
                                })),
                        );
                    }
                    AgendaNavItem::Task(task) => {
                        if task.section == SectionKind::Upcoming
                            && let Some(placed) = task.dates.placement()
                            && last_upcoming_date != Some(placed)
                        {
                            let is_first_group = last_upcoming_date.is_none();
                            last_upcoming_date = Some(placed);
                            let label = date_label(placed, today);
                            let days_ahead = today
                                .until(placed)
                                .ok()
                                .map(|span| span.get_days())
                                .unwrap_or(0);
                            let rel_suffix = if days_ahead > 1 && placed.year() == today.year() {
                                Some(format!("in {days_ahead} days"))
                            } else {
                                None
                            };
                            list = list.child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(8.0))
                                    .px(px(10.0))
                                    .pt(px(if is_first_group { 6.0 } else { 10.0 }))
                                    .pb(px(2.0))
                                    .child(
                                        div()
                                            .text_size(px(12.0))
                                            .font_weight(FontWeight::MEDIUM)
                                            .text_color(theme.text_secondary)
                                            .child(SharedString::from(label)),
                                    )
                                    .when_some(rel_suffix, |el, suffix| {
                                        el.child(
                                            div()
                                                .text_size(px(11.5))
                                                .text_color(theme.text_muted)
                                                .child(SharedString::from(suffix)),
                                        )
                                    }),
                            );
                        }

                        let jump_path = task.rel_path.clone();
                        let jump_offset = task.byte_offset;
                        let toggle_path = task.rel_path.clone();
                        let toggle_offset = task.byte_offset;
                        let is_overdue = task.section == SectionKind::Overdue;

                        let priority_badge = match task.priority {
                            Some(Priority::High) => Some(("!", theme.warning)),
                            Some(Priority::Med) => Some(("\u{00B7}", theme.text_secondary)),
                            Some(Priority::Low) => Some(("\u{2193}", theme.text_muted)),
                            None => None,
                        };

                        let mut left = div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(8.0))
                            .min_w_0()
                            .flex_1();

                        left = left.child(
                            div()
                                .w(px(14.0))
                                .flex()
                                .flex_none()
                                .items_center()
                                .justify_center()
                                .when_some(priority_badge, |slot, (mark, color)| {
                                    slot.text_size(px(12.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(color)
                                        .child(mark)
                                }),
                        );

                        let checkbox_hover_border = theme.accent;
                        left = left.child(
                            div()
                                .id(("agenda-checkbox", idx))
                                .flex()
                                .items_center()
                                .justify_center()
                                .w(px(AGENDA_CHECKBOX_SIZE))
                                .h(px(AGENDA_CHECKBOX_SIZE))
                                .flex_none()
                                .rounded(px(3.5))
                                .border_1()
                                .border_color(theme.border_strong)
                                .bg(theme.surface)
                                .cursor_pointer()
                                .hover(move |s| s.border_color(checkbox_hover_border))
                                .tooltip(a11y_tooltip(LABEL_AGENDA_CHECKBOX, theme.clone()))
                                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    cx.stop_propagation();
                                    this.toggle_agenda_task(&toggle_path, toggle_offset, cx);
                                })),
                        );

                        left = left.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .text_size(px(13.5))
                                .text_color(theme.text)
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(task.title)),
                        );

                        if task.repeat.is_some() {
                            left = left.child(
                                div()
                                    .id(("agenda-repeat", idx))
                                    .flex_none()
                                    .tooltip(a11y_tooltip(LABEL_AGENDA_REPEAT, theme.clone()))
                                    .child(Icon::Repeat.render(12.0, theme.text_muted)),
                            );
                        }

                        if task.flagged {
                            left = left.child(
                                div()
                                    .id(("agenda-flagged", idx))
                                    .flex_none()
                                    .tooltip(a11y_tooltip(
                                        agenda_ignored_token_label(None),
                                        theme.clone(),
                                    ))
                                    .child(Icon::AlertTriangle.render(12.0, theme.danger)),
                            );
                        }

                        for tag in task.inline_tags {
                            left = left.child(
                                div()
                                    .flex_none()
                                    .px(px(6.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .bg(tag_look.fill)
                                    .text_size(px(11.0))
                                    .text_color(tag_look.text)
                                    .child(SharedString::from(tag)),
                            );
                        }

                        let mut right = div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(8.0))
                            .flex_none()
                            .pl(px(12.0));

                        if task.section != SectionKind::Upcoming
                            && let Some(when_label) = task.when_label
                        {
                            right = right.child(
                                div()
                                    .text_size(px(11.5))
                                    .when(is_overdue, |el| {
                                        el.font_weight(FontWeight::MEDIUM).text_color(theme.danger)
                                    })
                                    .when(!is_overdue, |el| el.text_color(theme.text_muted))
                                    .child(SharedString::from(when_label)),
                            );
                        }

                        if let Some(due_badge) = task.due_badge {
                            right = right.child(
                                div()
                                    .px(px(6.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .border_1()
                                    .border_color(theme.pill_border)
                                    .text_size(px(11.0))
                                    .text_color(theme.pill_text)
                                    .child(SharedString::from(due_badge)),
                            );
                        }

                        right = right.child(
                            div()
                                .text_size(px(12.0))
                                .text_color(theme.text_muted)
                                .child(SharedString::from(task.note_name)),
                        );

                        list = list.child(
                            div()
                                .id(("agenda-task", idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(AGENDA_ROW_H))
                                .px(px(10.0))
                                .rounded(px(6.0))
                                .cursor_pointer()
                                .when(is_selected, |row| row.bg(theme.accent_soft))
                                .when(!is_selected, |row| row.hover(move |s| s.bg(hover_bg)))
                                .child(left)
                                .child(right)
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    cx.stop_propagation();
                                    this.agenda.open = false;
                                    this.open_note_path(
                                        &jump_path,
                                        false,
                                        Some(jump_offset),
                                        window,
                                        cx,
                                    );
                                })),
                        );
                    }
                }
            }
        }

        div()
            .id("agenda-view")
            .flex()
            .flex_col()
            .items_center()
            .flex_1()
            .min_h_0()
            .w_full()
            .bg(theme.bg)
            .font_family(theme.ui_font_family)
            .track_focus(&view.agenda.focus)
            .on_key_down(cx.listener(Self::handle_key_down))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_end()
                    .justify_between()
                    .w_full()
                    .max_w(px(AGENDA_MAX_W))
                    .px(px(28.0))
                    .pt(px(20.0))
                    .pb(px(10.0))
                    .border_b_1()
                    .border_color(theme.border)
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_end()
                            .gap(px(10.0))
                            .child(
                                div()
                                    .text_size(px(22.0))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child("Agenda"),
                            )
                            .child(
                                div()
                                    .pb(px(3.0))
                                    .text_size(px(13.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(date_str)),
                            ),
                    )
                    .child(
                        div()
                            .pb(px(3.0))
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(summary)),
                    ),
            )
            .child(list)
            .child(if view.indexing_progress().is_some() {
                render_keybind_footer(&[("\u{2318}J", "back to editor")], None, theme)
            } else {
                render_keybind_footer(
                    &[
                        ("\u{2191}\u{2193}", "move"),
                        ("\u{2190}\u{2192}", "fold"),
                        ("\u{2423}", "done"),
                        ("\u{21A9}", "open"),
                        ("\u{2318}J", "close"),
                    ],
                    None,
                    theme,
                )
            })
    }
}
