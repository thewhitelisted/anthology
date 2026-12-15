use std::path::Path;

use gpui::{
    App, Context, Entity, FocusHandle, Focusable, FontWeight, IntoElement, KeyBinding, MouseButton,
    SharedString, Subscription, Window, actions, div, prelude::*, px,
};

use crate::editor_state::EditorState;
use crate::editor_view::{EditorEvent, EditorView};
use crate::note_views::NoteView;
use crate::theme::EditorTheme;
use crate::vault::VaultSource;
use crate::workspace::Workspace;

actions!(anthology_workspace, [SplitRight]);

pub const TITLEBAR_H: f32 = 40.0;
pub const PANE_TAB_H: f32 = 24.0;
pub const STATUSBAR_H: f32 = 26.0;
pub const TRAFFIC_LIGHTS_W: f32 = 78.0;
pub const INACTIVE_PANE_OPACITY: f32 = 0.92;
pub const NO_SNAPSHOTS: &str = "No snapshots yet";
pub const LIVE_PREVIEW: &str = "Live preview";

pub fn bind_workspace_keys(cx: &mut App) {
    cx.bind_keys([KeyBinding::new("cmd-\\", SplitRight, None)]);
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

struct Tab {
    editor: Entity<EditorView>,
    _subscriptions: [Subscription; 2],
}

pub struct WorkspaceView {
    vault: Option<Box<dyn VaultSource>>,
    workspace: Workspace<Tab>,
    theme: EditorTheme,
    focus_handle: FocusHandle,
}

impl WorkspaceView {
    pub fn new(
        vault: Option<Box<dyn VaultSource>>,
        initial: Option<EditorState>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let mut view = Self {
            vault,
            workspace: Workspace::new(),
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
            EditorEvent::CloseRequested { .. } => {
                if let Some((pane, index)) = self.workspace.position_of(|tab| tab.editor == *editor)
                {
                    self.close_tab(pane, index, window, cx);
                }
            }
        }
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
                    .child("\u{25CF}")
            } else {
                div()
                    .id(("tab-close", index))
                    .text_color(theme.text_muted)
                    .child("\u{00D7}")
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
            let fields: Vec<String> = vault_name
                .map(str::to_owned)
                .into_iter()
                .chain([NO_SNAPSHOTS.to_owned()])
                .collect();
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
            .child(panes)
            .child(self.render_status_bar(cx))
    }
}
