use std::path::Path;

use gpui::{
    App, Context, Entity, FocusHandle, Focusable, FontWeight, IntoElement, KeyBinding, MouseButton,
    SharedString, Subscription, Window, actions, div, prelude::*, px,
};

use crate::editor_state::EditorState;
use crate::editor_view::{EditorEvent, EditorView, Quit};
use crate::note_views::NoteView;
use crate::theme::EditorTheme;
use crate::vault::VaultSource;
use crate::workspace::{Closing, TabState, Workspace};

actions!(anthology_workspace, [SplitRight, CloseActiveTab]);

pub const TITLEBAR_H: f32 = 40.0;
pub const PANE_TAB_H: f32 = 24.0;
pub const STATUSBAR_H: f32 = 26.0;
pub const TRAFFIC_LIGHTS_W: f32 = 78.0;
pub const INACTIVE_PANE_OPACITY: f32 = 0.92;
pub const NO_SNAPSHOTS: &str = "No snapshots yet";
pub const LIVE_PREVIEW: &str = "Live preview";
pub const UNSAVED_DOT: &str = "\u{25CF}";
pub const CLOSE_CROSS: &str = "\u{00D7}";
pub const UNSAVED_CLOSE_VIM: &str = "Unsaved changes (use :w to save or :q! to discard)";
pub const UNSAVED_CLOSE: &str = "Unsaved changes. Save with \u{2318}S";
pub const CONFLICTED_CLOSE: &str = "Cannot close: unresolved conflict banner";

pub fn bind_workspace_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new("cmd-\\", SplitRight, None),
        KeyBinding::new("cmd-w", CloseActiveTab, None),
    ]);
}

pub fn bind_quit(cx: &mut App) {
    cx.on_action(|_: &Quit, cx| {
        cx.defer(|cx| {
            if allows_quit(cx) {
                cx.quit();
            }
        });
    });
}

pub fn allows_quit(cx: &mut App) -> bool {
    let active = cx.active_window();
    let mut windows = cx.windows();
    windows.sort_by_key(|window| Some(*window) != active);
    for window in windows {
        let Some(workspace) = window.downcast::<WorkspaceView>() else {
            continue;
        };
        let allowed = workspace
            .update(cx, |view, window, cx| {
                let allowed = view.allows_window_close(window, cx);
                if !allowed {
                    window.activate_window();
                }
                allowed
            })
            .expect("a listed window is open and not mid-update outside its own handlers");
        if !allowed {
            return false;
        }
    }
    true
}

pub fn tab_title(file: Option<&Path>) -> String {
    match file.and_then(Path::file_name) {
        Some(name) => {
            let name = name.to_string_lossy();
            name.strip_suffix(".md").unwrap_or(&name).to_owned()
        }
        None => "Scratch".to_owned(),
    }
}

pub fn status_fields(
    vault_name: Option<&str>,
    line: usize,
    column: usize,
    message: &str,
) -> Vec<String> {
    let mut fields: Vec<String> = vault_name.map(str::to_owned).into_iter().collect();
    fields.push(NO_SNAPSHOTS.to_owned());
    fields.push(format!("Ln {line}, Col {column}"));
    fields.push(LIVE_PREVIEW.to_owned());
    if !message.is_empty() {
        fields.push(message.to_owned());
    }
    fields
}

pub fn empty_status_fields(vault_name: Option<&str>, notice: Option<&str>) -> Vec<String> {
    vault_name
        .into_iter()
        .chain([NO_SNAPSHOTS])
        .chain(notice)
        .map(str::to_owned)
        .collect()
}

pub fn refused_close_message(closing: Closing, vim_enabled: bool) -> Option<&'static str> {
    match closing {
        Closing::KeepUnsaved { .. } if vim_enabled => Some(UNSAVED_CLOSE_VIM),
        Closing::KeepUnsaved { .. } => Some(UNSAVED_CLOSE),
        Closing::KeepConflicted { .. } => Some(CONFLICTED_CLOSE),
        Closing::Tab { .. } | Closing::Window => None,
    }
}

pub fn tab_marker(dirty: bool) -> &'static str {
    if dirty { UNSAVED_DOT } else { CLOSE_CROSS }
}

struct Tab {
    editor: Entity<EditorView>,
    _subscriptions: [Subscription; 2],
}

impl Tab {
    fn state(&self, cx: &App) -> TabState {
        self.editor.read(cx).note().text().close_state()
    }

    fn shows_same_note(&self, other: &Tab, cx: &App) -> bool {
        self.editor
            .read(cx)
            .note()
            .shows_same_note(other.editor.read(cx).note())
    }
}

pub struct WorkspaceView {
    vault: Option<Box<dyn VaultSource>>,
    workspace: Workspace<Tab>,
    notice: Option<String>,
    theme: EditorTheme,
    focus_handle: FocusHandle,
}

impl WorkspaceView {
    pub fn new(
        vault: Option<Box<dyn VaultSource>>,
        initial: Option<EditorState>,
        notice: Option<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let this = cx.weak_entity();
        window.on_window_should_close(cx, move |window, cx| {
            this.update(cx, |view, cx| view.allows_window_close(window, cx))
                .unwrap_or(true)
        });
        let mut view = Self {
            vault,
            workspace: Workspace::new(),
            notice,
            theme: EditorTheme::default(),
            focus_handle: cx.focus_handle(),
        };
        if let Some(state) = initial {
            let tab = view.make_tab(NoteView::open(state), window, cx);
            view.workspace.open_tab(tab);
        }
        view
    }

    pub fn vault(&self) -> Option<&dyn VaultSource> {
        self.vault.as_deref()
    }

    pub fn focused_editor(&self) -> Option<&Entity<EditorView>> {
        self.workspace.focused_tab().map(|tab| &tab.editor)
    }

    pub fn allows_window_close(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let closing = self.workspace.closing_window(|tab| tab.state(cx));
        let (Closing::KeepUnsaved { pane, index } | Closing::KeepConflicted { pane, index }) =
            closing
        else {
            return true;
        };
        self.workspace.activate_tab(pane, index);
        self.focus_current(window, cx);
        self.refuse(pane, index, closing, cx);
        false
    }

    pub fn focus_current(&self, window: &mut Window, cx: &mut App) {
        match self.workspace.focused_tab() {
            Some(tab) => window.focus(&tab.editor.focus_handle(cx)),
            None => window.focus(&self.focus_handle),
        }
    }

    fn make_tab(&mut self, note: NoteView, window: &mut Window, cx: &mut Context<Self>) -> Tab {
        let editor = cx.new(|cx| EditorView::new(note, cx));
        let closing = cx.subscribe_in(&editor, window, Self::on_editor_event);
        let focus = editor.focus_handle(cx);
        let watched = editor.clone();
        let focusing = cx.on_focus_in(&focus, window, move |this, _, cx| {
            if let Some((pane, _)) = this.workspace.position_of(|tab| tab.editor == watched) {
                this.workspace.focus_pane(pane);
                cx.notify();
            }
        });
        Tab {
            editor,
            _subscriptions: [closing, focusing],
        }
    }

    fn on_editor_event(
        &mut self,
        editor: &Entity<EditorView>,
        event: &EditorEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match event {
            EditorEvent::CloseRequested { force } => {
                let Some((pane, index)) = self.workspace.position_of(|tab| tab.editor == *editor)
                else {
                    return;
                };
                if *force {
                    self.close_tab(pane, index, window, cx);
                } else if let Some(closing) = self.closing_tab(pane, index, cx) {
                    self.close(closing, window, cx);
                }
            }
        }
    }

    fn closing_tab(&self, pane: usize, index: usize, cx: &App) -> Option<Closing> {
        self.workspace.closing_tab(
            pane,
            index,
            |tab| tab.state(cx),
            |a, b| a.shows_same_note(b, cx),
        )
    }

    fn on_close_active_tab(
        &mut self,
        _: &CloseActiveTab,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let closing = self
            .workspace
            .closing_focused(|tab| tab.state(cx), |a, b| a.shows_same_note(b, cx));
        self.close(closing, window, cx);
    }

    fn close(&mut self, closing: Closing, window: &mut Window, cx: &mut Context<Self>) {
        match closing {
            Closing::Tab { pane, index } => self.close_tab(pane, index, window, cx),
            Closing::KeepUnsaved { pane, index } | Closing::KeepConflicted { pane, index } => {
                self.refuse(pane, index, closing, cx)
            }
            Closing::Window => window.remove_window(),
        }
    }

    fn refuse(&mut self, pane: usize, index: usize, closing: Closing, cx: &mut Context<Self>) {
        let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
        editor.update(cx, |editor, cx| {
            if let Some(message) = refused_close_message(closing, editor.vim().is_enabled()) {
                editor.state().set_status_message(message);
            }
            cx.notify();
        });
        cx.notify();
    }

    fn close_tab(
        &mut self,
        pane: usize,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.workspace.close_tab(pane, index).is_some() {
            self.focus_current(window, cx);
            cx.notify();
        }
    }

    fn on_split_right(&mut self, _: &SplitRight, window: &mut Window, cx: &mut Context<Self>) {
        let Some(note) = self
            .workspace
            .focused_tab()
            .map(|tab| tab.editor.read(cx).note().another_view())
        else {
            return;
        };
        let tab = self.make_tab(note, window, cx);
        if self.workspace.split_right(move |_| tab) {
            self.focus_current(window, cx);
            cx.notify();
        }
    }

    fn render_tab_strip(&self, pane: usize, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let mut strip = div()
            .id(("tab-strip", pane))
            .flex()
            .flex_row()
            .items_center()
            .gap(px(2.0))
            .h(px(TITLEBAR_H))
            .flex_none()
            .px(px(8.0))
            .bg(theme.chrome)
            .border_b_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .on_click(|event, window, _| {
                if event.click_count() == 2 {
                    window.titlebar_double_click();
                }
            });
        if pane == 0 {
            strip = strip.pl(px(TRAFFIC_LIGHTS_W));
        }
        let pane_ref = &self.workspace.panes()[pane];
        let active = pane_ref.active_index();
        for (index, tab) in pane_ref.tabs().iter().enumerate() {
            let editor = tab.editor.read(cx);
            let (title, dirty) = {
                let text = editor.note().text();
                (tab_title(text.file_path()), text.is_dirty())
            };
            let is_active = active == Some(index);
            let target = tab.editor.clone();
            let close_target = tab.editor.clone();
            let marker = if dirty {
                div()
                    .id(("tab-dirty", index))
                    .text_color(theme.text_muted)
                    .child(tab_marker(dirty))
            } else {
                div()
                    .id(("tab-close", index))
                    .text_color(theme.text_muted)
                    .child(tab_marker(dirty))
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == close_target)
                        {
                            this.close_tab(pane, index, window, cx);
                        }
                    }))
            };
            strip = strip.child(
                div()
                    .id(("tab", index))
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .h(px(PANE_TAB_H))
                    .px(px(10.0))
                    .rounded(px(6.0))
                    .text_size(px(12.5))
                    .font_weight(FontWeight::MEDIUM)
                    .when(is_active, |tab| tab.bg(theme.bg).text_color(theme.text))
                    .when(!is_active, |tab| tab.text_color(theme.text_muted))
                    .child(SharedString::from(title))
                    .child(marker)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == target)
                        {
                            this.workspace.activate_tab(pane, index);
                            this.focus_current(window, cx);
                            cx.notify();
                        }
                    })),
            );
        }
        strip
    }

    fn render_status_bar(&self, cx: &mut App) -> impl IntoElement {
        let theme = &self.theme;
        let mut bar = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(12.0))
            .w_full()
            .h(px(STATUSBAR_H))
            .flex_none()
            .px(px(16.0))
            .bg(theme.chrome)
            .border_t_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .text_color(theme.text_muted)
            .text_size(px(11.5))
            .overflow_hidden()
            .whitespace_nowrap();
        let vault_name = self.vault.as_ref().map(|vault| vault.name());
        let Some(tab) = self.workspace.focused_tab() else {
            let fields = empty_status_fields(vault_name, self.notice.as_deref());
            return bar.child(fields.join(" \u{00B7} "));
        };
        let status = tab.editor.update(cx, |editor, _| editor.status());
        if let Some(mode) = status.vim_mode {
            bar = bar.child(
                div()
                    .px(px(6.0))
                    .rounded(px(4.0))
                    .bg(theme.accent_soft)
                    .text_color(theme.accent)
                    .child(mode),
            );
        }
        if let Some(command_line) = status.vim_command_line {
            bar = bar.child(div().text_color(theme.text).child(command_line));
        }
        if !status.vim_pending.is_empty() {
            bar = bar.child(div().text_color(theme.accent).child(status.vim_pending));
        }
        let fields = status_fields(vault_name, status.line, status.column, &status.message);
        bar.child(fields.join(" \u{00B7} "))
    }
}

impl Focusable for WorkspaceView {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus_handle.clone()
    }
}

impl Render for WorkspaceView {
    fn render(&mut self, _window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = self.theme.clone();
        let focused = self.workspace.focused_pane();
        let mut panes = div().flex().flex_row().flex_1().w_full().min_h_0();
        for pane in 0..self.workspace.panes().len() {
            let strip = self.render_tab_strip(pane, cx);
            let content = div()
                .flex_1()
                .min_h_0()
                .w_full()
                .bg(theme.bg)
                .when(pane != focused, |content| {
                    content.opacity(INACTIVE_PANE_OPACITY)
                })
                .when_some(self.workspace.panes()[pane].active_tab(), |content, tab| {
                    content.child(tab.editor.clone())
                });
            panes = panes.child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .when(pane > 0, |column| {
                        column.border_l_1().border_color(theme.border)
                    })
                    .child(strip)
                    .child(content),
            );
        }
        div()
            .flex()
            .flex_col()
            .size_full()
            .bg(theme.bg)
            .text_color(theme.text)
            .key_context("AnthologyWorkspace")
            .track_focus(&self.focus_handle)
            .on_action(cx.listener(Self::on_split_right))
            .on_action(cx.listener(Self::on_close_active_tab))
            .child(panes)
            .child(self.render_status_bar(cx))
    }
}
