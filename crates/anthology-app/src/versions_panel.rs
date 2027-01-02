use std::sync::Arc;
use std::time::{Duration, Instant};

use anthology_git::VersionSource;
use gpui::prelude::FluentBuilder;
use gpui::{
    AppContext, Context, Entity, FocusHandle, Focusable, FontWeight, InteractiveElement,
    IntoElement, KeyDownEvent, MouseButton, ParentElement, ScrollHandle, SharedString,
    StatefulInteractiveElement, Styled, Subscription, Task, Window, div, px,
};

mod preview_banner;

use crate::command_registry::CommandAction;
use crate::editor_state::EditorState;
use crate::editor_view::{EditorEvent, EditorView};
use crate::icons::Icon;
use crate::note_views::NoteView;
use crate::version_worker::{lock_if_free, lock_until};
use crate::versions::{
    Listed, VERSION_ROW_H, VersionListItem, VersionsPanelState, format_byte_size,
    format_version_timestamp, now_epoch_secs,
};
use crate::workspace_view::{Restore, SIDE_PANEL_W, WorkspaceView};

const BUSY_RETRY: Duration = Duration::from_millis(50);
const INDEXING_NOTICE_AFTER: Duration = Duration::from_millis(200);
const LONGEST_PREVIEW_WAIT: Duration = Duration::from_millis(100);
const PREVIEW_BUSY: &str = "The version history is busy. Try again in a moment";

pub(crate) struct VersionPreview {
    pub(crate) rel_path: String,
    pub(crate) target_editor: Entity<EditorView>,
    pub(crate) preview_editor: Entity<EditorView>,
    pub(crate) _subscription: Subscription,
    pub(crate) entry: VersionListItem,
    text: Option<String>,
}

pub struct VersionsPanel {
    open: bool,
    state: VersionsPanelState,
    focus: FocusHandle,
    scroll: ScrollHandle,
    preview: Option<VersionPreview>,
    load: Option<Task<()>>,
    indexing_notice: Option<Task<()>>,
}

impl VersionsPanel {
    pub fn new(focus: FocusHandle) -> Self {
        Self {
            open: false,
            state: VersionsPanelState::new(),
            focus,
            scroll: ScrollHandle::new(),
            preview: None,
            load: None,
            indexing_notice: None,
        }
    }

    pub fn is_open(&self) -> bool {
        self.open
    }

    pub fn set_open(&mut self, open: bool) {
        self.open = open;
    }

    pub fn state(&self) -> &VersionsPanelState {
        &self.state
    }

    pub fn state_mut(&mut self) -> &mut VersionsPanelState {
        &mut self.state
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

    pub fn is_previewing(&self) -> bool {
        self.preview.is_some()
    }

    pub(crate) fn preview(&self) -> Option<&VersionPreview> {
        self.preview.as_ref()
    }

    pub fn preview_editor(&self) -> Option<&Entity<EditorView>> {
        self.preview.as_ref().map(|preview| &preview.preview_editor)
    }

    pub fn previewed_version(&self) -> Option<&VersionListItem> {
        self.preview.as_ref().map(|preview| &preview.entry)
    }

    pub fn clear_preview(&mut self) -> bool {
        self.preview.take().is_some()
    }

    pub fn clear_preview_if_target(&mut self, editor: &Entity<EditorView>) -> bool {
        if self
            .preview
            .as_ref()
            .is_some_and(|preview| preview.target_editor == *editor)
        {
            self.preview = None;
            true
        } else {
            false
        }
    }

    fn is_loading(&self) -> bool {
        self.indexing_notice.is_some()
    }

    pub fn scroll_child_index(&self, selected: usize) -> usize {
        let snap_count = self.state.snapshots().len();
        if snap_count > 0 {
            if selected < snap_count {
                1 + selected
            } else {
                2 + selected
            }
        } else {
            1 + selected
        }
    }

    pub fn scroll_selected_into_view(&self) {
        if self.state.total_items() == 0 {
            return;
        }
        let child_ix = self.scroll_child_index(self.state.selected_index());
        self.scroll.scroll_to_item(child_ix);
    }

    pub(crate) fn refresh(view: &mut WorkspaceView, cx: &mut Context<WorkspaceView>) {
        let rel_path = view.focused_rel_path(cx);
        let (Some(rel_path), Some(service)) = (rel_path.clone(), view.version_service(cx)) else {
            view.versions.show(rel_path, Listed::default());
            view.versions.load = None;
            return;
        };
        if view.versions.state.rel_path() != Some(rel_path.as_str()) {
            view.versions
                .show(Some(rel_path.clone()), Listed::default());
            view.versions.indexing_notice = Some(cx.spawn(async move |this, cx| {
                cx.background_executor().timer(INDEXING_NOTICE_AFTER).await;
                let _ = this.update(cx, |view, cx| {
                    view.versions.state.set_indexing(true);
                    cx.notify();
                });
            }));
        }
        view.versions.load = Some(cx.spawn(async move |this, cx| {
            let listed = loop {
                let service = Arc::clone(&service);
                let rel_path = rel_path.clone();
                let listed = cx
                    .background_executor()
                    .spawn(async move { lock_if_free(&service).map(|mut s| s.list(&rel_path)) })
                    .await;
                if let Some(listed) = listed {
                    break listed;
                }
                cx.background_executor().timer(BUSY_RETRY).await;
            };
            let _ = this.update(cx, |view, cx| {
                view.versions.show(Some(rel_path), listed);
                cx.notify();
            });
        }));
    }

    fn show(&mut self, rel_path: Option<String>, listed: Listed) {
        self.indexing_notice = None;
        self.state.set_indexing(false);
        self.state.set_entries(
            rel_path,
            listed.snapshots,
            listed.git_commits,
            listed.large_files,
        );
    }

    pub(crate) fn toggle(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if !view.right_panel_context_available() {
            return;
        }
        view.versions.open = !view.versions.open;
        if view.versions.open {
            view.backlinks_open = false;
            view.refresh_versions_panel(cx);
            if !view.has_modal() {
                view.versions.focus(window);
            }
        } else {
            view.focus_current(window, cx);
        }
        cx.notify();
    }

    pub(crate) fn preview_selected(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(entry) = view.versions.state.selected_item().cloned() else {
            return false;
        };
        Self::open_preview(view, entry, window, cx)
    }

    pub(crate) fn open_preview(
        view: &mut WorkspaceView,
        entry: VersionListItem,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(target_editor) = view.workspace.focused_tab().map(|tab| tab.editor.clone()) else {
            return false;
        };
        let Some(service) = view.version_service(cx) else {
            return false;
        };
        let Some(service) = lock_until(&service, Instant::now() + LONGEST_PREVIEW_WAIT) else {
            view.show_error_toast(PREVIEW_BUSY, window, cx);
            return false;
        };
        let Ok(bytes) = service.read_version_bytes(&entry.blob_oid) else {
            return false;
        };
        drop(service);
        let vim_enabled = target_editor.read(cx).vim().is_enabled();
        let text = String::from_utf8(bytes.clone()).ok();
        let mut state = EditorState::from_bytes(bytes);
        state.set_read_only(true);
        state.set_status_message("Read-only preview");
        let preview_theme = view.theme().clone();
        let preview_editor = cx.new(|cx| {
            let mut view = EditorView::new(NoteView::open(state), cx);
            view.set_theme(preview_theme, cx);
            view.set_vim_enabled(vim_enabled, cx);
            view
        });
        let subscription = cx.subscribe_in(
            &preview_editor,
            window,
            |this, _, event: &EditorEvent, window, cx| match event {
                EditorEvent::EscapeUnhandled => {
                    this.exit_version_preview(window, cx);
                }
                EditorEvent::Action(CommandAction::ToggleVersions) => {
                    this.toggle_versions_panel(window, cx);
                }
                _ => {}
            },
        );
        let rel_path = entry.path.clone();
        view.versions.preview = Some(VersionPreview {
            rel_path,
            target_editor,
            preview_editor: preview_editor.clone(),
            _subscription: subscription,
            entry,
            text,
        });
        window.focus(&preview_editor.focus_handle(cx));
        cx.notify();
        true
    }

    pub(crate) fn exit_preview(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if view.versions.clear_preview() {
            view.focus_current(window, cx);
            cx.notify();
        }
    }

    pub(crate) fn restore_previewed(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(preview) = view.versions.preview.take() else {
            return false;
        };
        window.focus(&preview.target_editor.focus_handle(cx));
        cx.notify();
        let Some(text) = preview.text else {
            return false;
        };
        let restore = Restore {
            editor: preview.target_editor,
            rel_path: preview.rel_path,
            text,
        };
        view.restore_version(restore, window, cx)
    }

    pub(crate) fn handle_key_down(
        view: &mut WorkspaceView,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if !view.versions.open {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if mods.platform {
            return;
        }

        if key == "escape" {
            view.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "enter" {
            view.preview_selected_version(window, cx);
            cx.stop_propagation();
            return;
        }

        if key == "down" || (!mods.shift && !mods.control && !mods.alt && key == "j") {
            view.versions.state.move_down();
            view.versions.scroll_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "up" || (!mods.shift && !mods.control && !mods.alt && key == "k") {
            view.versions.state.move_up();
            view.versions.scroll_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "home" || (!mods.shift && !mods.control && !mods.alt && key == "g") {
            view.versions.state.select_first();
            view.versions.scroll_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "end" || (mods.shift && !mods.control && !mods.alt && key == "g") {
            view.versions.state.select_last();
            view.versions.scroll_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "left" || (!mods.shift && !mods.control && !mods.alt && key == "h") {
            view.versions.state.collapse_large_files();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "right" || (!mods.shift && !mods.control && !mods.alt && key == "l") {
            view.versions.state.expand_large_files();
            cx.stop_propagation();
            cx.notify();
        }
    }

    pub(crate) fn render(
        view: &WorkspaceView,
        cx: &mut Context<WorkspaceView>,
    ) -> impl IntoElement {
        let theme = view.theme();
        let hover_bg = theme.hover;
        let now_secs = now_epoch_secs();
        let panel = &view.versions.state;
        let selected = panel.selected_index();

        let header = view.render_right_panel_header(true, cx);

        let mut body = div()
            .id("versions-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .track_scroll(&view.versions.scroll)
            .py(px(6.0));

        if panel.is_indexing() {
            body = body.child(
                div()
                    .px(px(12.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("Indexing history\u{2026}"),
            );
        } else if panel.total_items() == 0 && !view.versions.is_loading() {
            body = body.child(
                div()
                    .px(px(12.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("No previous versions yet"),
            );
        } else {
            let mut global_idx = 0usize;
            if !panel.snapshots().is_empty() {
                body = body.child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .px(px(12.0))
                        .py(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child("Auto-snapshots")
                        .child(
                            div()
                                .font_weight(FontWeight::NORMAL)
                                .text_color(theme.text_muted)
                                .child(SharedString::from(panel.snapshots().len().to_string())),
                        ),
                );
                for item in panel.snapshots() {
                    let row_idx = global_idx;
                    global_idx += 1;
                    body = body.child(Self::render_version_row(
                        view,
                        row_idx,
                        item,
                        row_idx == selected,
                        now_secs,
                        cx,
                    ));
                }
            }
            if !panel.git_commits().is_empty() {
                body = body.child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .px(px(12.0))
                        .pt(px(10.0))
                        .pb(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child("Git commits")
                        .child(
                            div()
                                .font_weight(FontWeight::NORMAL)
                                .text_color(theme.text_muted)
                                .child(SharedString::from(panel.git_commits().len().to_string())),
                        ),
                );
                for item in panel.git_commits() {
                    let row_idx = global_idx;
                    global_idx += 1;
                    body = body.child(Self::render_version_row(
                        view,
                        row_idx,
                        item,
                        row_idx == selected,
                        now_secs,
                        cx,
                    ));
                }
            }
        }

        let mut large_files_section: Option<gpui::Div> = None;

        if !panel.large_files().is_empty() {
            let count = panel.large_files().len();
            let chevron_icon = if panel.large_files_expanded() {
                Icon::ChevronDown
            } else {
                Icon::ChevronRight
            };
            let notice = if count == 1 {
                "1 large file isn't kept in history".to_owned()
            } else {
                format!("{count} large files aren't kept in history")
            };
            let mut section = div()
                .flex()
                .flex_col()
                .border_t_1()
                .border_color(theme.border)
                .px(px(12.0))
                .py(px(6.0))
                .gap(px(4.0))
                .child(
                    div()
                        .id("versions-large-files-toggle")
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(4.0))
                        .rounded(px(4.0))
                        .text_size(px(11.0))
                        .text_color(theme.text_muted)
                        .cursor_pointer()
                        .hover(move |s| s.bg(hover_bg))
                        .child(chevron_icon.render(11.0, theme.text_muted))
                        .child(SharedString::from(notice))
                        .on_click(cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.versions.state.toggle_large_files();
                            cx.notify();
                        })),
                );
            if panel.large_files_expanded() {
                for skipped in panel.large_files() {
                    let size_label = skipped
                        .size
                        .map(format_byte_size)
                        .unwrap_or_else(|| ">10 MiB".to_owned());
                    section = section.child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(8.0))
                            .pl(px(14.0))
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .child(SharedString::from(skipped.path.clone())),
                            )
                            .child(div().flex_none().child(SharedString::from(size_label))),
                    );
                }
            }
            large_files_section = Some(section);
        }

        div()
            .id("previous-versions-panel")
            .flex()
            .flex_col()
            .w(px(SIDE_PANEL_W))
            .h_full()
            .flex_none()
            .bg(theme.surface_2)
            .border_l_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .track_focus(&view.versions.focus)
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, window, cx| {
                    this.versions.focus(window);
                    cx.notify();
                }),
            )
            .on_key_down(cx.listener(Self::handle_key_down))
            .child(header)
            .child(body)
            .children(large_files_section)
    }

    fn render_version_row(
        view: &WorkspaceView,
        index: usize,
        item: &VersionListItem,
        selected: bool,
        now_secs: i64,
        cx: &mut Context<WorkspaceView>,
    ) -> impl IntoElement {
        let theme = view.theme();
        let hover_bg = theme.hover;
        let timestamp_label = format_version_timestamp(item.timestamp, now_secs);
        let (icon, subtitle) = match item.source {
            VersionSource::Snapshot => (Icon::History, "Auto-snapshot".to_owned()),
            VersionSource::GitCommit => (
                Icon::GitCommit,
                format!("{} \u{00B7} {}", item.short_oid(), item.summary),
            ),
        };
        let stats_el = item.stats.map(|stats| {
            div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(4.0))
                .flex_none()
                .font_family(theme.mono_font_family)
                .text_size(px(11.0))
                .child(
                    div()
                        .text_color(theme.diff_add_text)
                        .child(SharedString::from(format!("+{}", stats.added))),
                )
                .child(
                    div()
                        .text_color(theme.diff_del_text)
                        .child(SharedString::from(format!("\u{2212}{}", stats.removed))),
                )
        });
        let entry = item.clone();
        div()
            .id(("version-row", index))
            .flex()
            .flex_row()
            .items_center()
            .gap(px(8.0))
            .h(px(VERSION_ROW_H))
            .px(px(10.0))
            .mx(px(6.0))
            .rounded(px(6.0))
            .cursor_pointer()
            .when(selected, |row| row.bg(theme.accent_soft))
            .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
            .child(icon.render(
                14.0,
                if selected {
                    theme.accent
                } else {
                    theme.text_muted
                },
            ))
            .child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .justify_center()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(6.0))
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .text_size(px(12.5))
                                    .font_weight(FontWeight::MEDIUM)
                                    .text_color(theme.text)
                                    .child(SharedString::from(timestamp_label)),
                            )
                            .children(stats_el),
                    )
                    .child(
                        div()
                            .text_size(px(11.5))
                            .text_color(theme.text_muted)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .text_ellipsis()
                            .child(SharedString::from(subtitle)),
                    ),
            )
            .on_click(cx.listener(move |this, _, window, cx| {
                cx.stop_propagation();
                this.versions.state.select(index);
                this.open_version_preview(entry.clone(), window, cx);
            }))
    }
}
