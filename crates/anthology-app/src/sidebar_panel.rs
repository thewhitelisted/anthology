use std::path::{Path, PathBuf};
use std::time::Duration;

use gpui::prelude::FluentBuilder;
use gpui::{
    AppContext, ClipboardItem, Context, Entity, FocusHandle, FontWeight, InteractiveElement,
    IntoElement, KeyDownEvent, MouseButton, ParentElement, Render, ScrollHandle, SharedString,
    StatefulInteractiveElement, Styled, Subscription, Task, Window, div, px,
};

use crate::a11y::a11y_tooltip;
use crate::file_tree::{
    FileTreeRow, FileTreeState, SIDEBAR_W_DEFAULT, TREE_HOVER_EXPAND_MS, TREE_ICON, TREE_INDENT,
    TREE_ROW_H, clamp_sidebar_width,
};
use crate::icons::Icon;
use crate::line_input::LineEditOutcome;
use crate::links_ui::RenameError;
use crate::theme::EditorTheme;
use crate::vault::VaultSource;
use crate::workspace_view::{
    ContextMenuAction, ContextMenuItem, WorkspaceView, printable_input, render_line_input_text,
};

#[derive(Debug, Clone)]
struct DraggedNote {
    rel_path: PathBuf,
    label: String,
    is_folder: bool,
    is_markdown: bool,
}

struct DraggedNoteGhost {
    label: String,
    is_folder: bool,
    target_folder: Option<String>,
    theme: EditorTheme,
}

impl Render for DraggedNoteGhost {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        let subtitle = match self.target_folder.as_deref() {
            Some(folder) if !folder.is_empty() => format!("Move to {folder}"),
            _ if self.is_folder => "Move folder".to_owned(),
            _ => "Move file".to_owned(),
        };
        div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(6.0))
            .px(px(10.0))
            .py(px(5.0))
            .rounded(px(7.0))
            .bg(self.theme.surface)
            .shadow(self.theme.popover_shadows())
            .font_family(self.theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                (if self.is_folder {
                    Icon::Folder
                } else {
                    Icon::FileText
                })
                .render(13.0, self.theme.accent),
            )
            .child(
                div()
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(self.theme.text)
                    .child(SharedString::from(self.label.clone())),
            )
            .child(
                div()
                    .pl(px(4.0))
                    .text_size(px(11.5))
                    .text_color(self.theme.text_muted)
                    .child(SharedString::from(subtitle)),
            )
    }
}

pub struct SidebarPanel {
    open: bool,
    width: f32,
    resizing: bool,
    resize_offset: f32,
    file_tree: FileTreeState,
    focus: FocusHandle,
    scroll: ScrollHandle,
    drag_source: Option<PathBuf>,
    drag_ghost: Option<Entity<DraggedNoteGhost>>,
    hover_expand_folder: Option<PathBuf>,
    hover_expand_task: Option<Task<()>>,
    _blur_sub: Option<Subscription>,
}

impl SidebarPanel {
    pub fn new(focus: FocusHandle) -> Self {
        Self {
            open: false,
            width: SIDEBAR_W_DEFAULT,
            resizing: false,
            resize_offset: 0.0,
            file_tree: FileTreeState::new(),
            focus,
            scroll: ScrollHandle::new(),
            drag_source: None,
            drag_ghost: None,
            hover_expand_folder: None,
            hover_expand_task: None,
            _blur_sub: None,
        }
    }

    pub fn set_blur_subscription(&mut self, sub: Subscription) {
        self._blur_sub = Some(sub);
    }

    pub fn is_open(&self) -> bool {
        self.open
    }

    pub fn set_open(&mut self, open: bool) {
        self.open = open;
    }

    pub fn width(&self) -> f32 {
        self.width
    }

    pub fn set_width(&mut self, width: f32) {
        self.width = clamp_sidebar_width(width);
    }

    pub fn start_resize(&mut self, pointer_x: f32) {
        self.resizing = true;
        self.resize_offset = pointer_x - self.width;
    }

    pub fn update_resize(&mut self, pointer_x: f32) -> bool {
        if self.resizing {
            self.width = clamp_sidebar_width(pointer_x - self.resize_offset);
            true
        } else {
            false
        }
    }

    pub fn finish_resize(&mut self) -> bool {
        if self.resizing {
            self.resizing = false;
            true
        } else {
            false
        }
    }

    pub fn file_tree(&self) -> &FileTreeState {
        &self.file_tree
    }

    pub fn file_tree_mut(&mut self) -> &mut FileTreeState {
        &mut self.file_tree
    }

    pub fn focus_handle(&self) -> &FocusHandle {
        &self.focus
    }

    pub fn focus(&self, window: &mut Window) {
        window.focus(&self.focus);
    }

    pub fn focus_if_open(&self, window: &mut Window) {
        if self.open {
            window.focus(&self.focus);
        }
    }

    pub fn is_focused(&self, window: &Window) -> bool {
        self.focus.is_focused(window)
    }

    pub fn is_open_and_focused(&self, window: &Window) -> bool {
        self.open && self.focus.is_focused(window)
    }

    pub fn clear_stale_drag(&mut self, has_active_drag: bool) {
        if self.drag_source.is_some() && !has_active_drag {
            self.drag_source = None;
            self.drag_ghost = None;
        }
    }

    pub fn clear_drag_state(&mut self) {
        self.drag_source = None;
        self.drag_ghost = None;
        self.hover_expand_folder = None;
        self.hover_expand_task = None;
    }

    pub fn refresh_if_open(&mut self, vault: Option<&dyn VaultSource>) {
        if self.open {
            self.file_tree.refresh(vault);
        }
    }

    pub fn refresh_and_reveal_if_open(&mut self, rel: &Path, vault: Option<&dyn VaultSource>) {
        if self.open {
            self.file_tree.refresh(vault);
            self.file_tree.reveal_path(rel, vault);
        }
    }

    pub fn refresh_and_expand_ancestors_if_open(
        &mut self,
        rel: Option<&Path>,
        vault: Option<&dyn VaultSource>,
    ) {
        if self.open {
            self.file_tree.refresh(vault);
            if let Some(rel) = rel {
                self.file_tree.expand_ancestors(rel, vault);
            }
        }
    }

    pub(crate) fn toggle(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        view.sidebar.open = !view.sidebar.open;
        if view.sidebar.open {
            view.sidebar.file_tree.refresh(view.vault.as_deref());
            if let Some(rel) = view.active_note_rel_path(cx) {
                view.sidebar
                    .file_tree
                    .expand_ancestors(&rel, view.vault.as_deref());
            }
        } else if view.sidebar.is_focused(window) {
            view.focus_current(window, cx);
        }
        view.save_session(cx);
        cx.notify();
    }

    pub(crate) fn reveal_current_note(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(rel) = view.active_note_rel_path(cx) else {
            return false;
        };
        if !view.sidebar.open {
            view.sidebar.open = true;
        }
        view.sidebar.file_tree.refresh(view.vault.as_deref());
        let found = view
            .sidebar
            .file_tree
            .reveal_path(&rel, view.vault.as_deref());
        view.sidebar.focus(window);
        view.save_session(cx);
        cx.notify();
        found
    }

    pub(crate) fn schedule_hover_expand(
        view: &mut WorkspaceView,
        folder: PathBuf,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if view.sidebar.file_tree.is_expanded(&folder) {
            return;
        }
        if view.sidebar.hover_expand_folder.as_ref() == Some(&folder) {
            return;
        }
        view.sidebar.hover_expand_folder = Some(folder.clone());
        view.sidebar.hover_expand_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(TREE_HOVER_EXPAND_MS))
                .await;
            let _ = this.update(cx, |view, cx| {
                if view.sidebar.hover_expand_folder.as_ref() == Some(&folder) {
                    view.sidebar
                        .file_tree
                        .expand_folder(&folder, view.vault.as_deref());
                    view.sidebar.hover_expand_folder = None;
                    view.sidebar.hover_expand_task = None;
                    cx.notify();
                }
            });
        }));
    }

    pub(crate) fn commit_inline_rename(
        view: &mut WorkspaceView,
        cancel_if_empty: bool,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let Some(rename) = view.sidebar.file_tree.take_inline_rename() else {
            return;
        };
        if cancel_if_empty && rename.text.trim().is_empty() {
            return;
        }
        match view.rename_entry_inline(
            &rename.rel_path,
            rename.is_folder,
            rename.is_markdown,
            &rename.text,
            window,
            cx,
        ) {
            Ok(_) | Err(RenameError::Unchanged) => {}
            Err(err) => {
                view.show_error_toast(err.to_string(), window, cx);
            }
        }
    }

    pub(crate) fn handle_blur(
        view: &mut WorkspaceView,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if view.sidebar.file_tree.inline_rename().is_some() {
            Self::commit_inline_rename(view, true, window, cx);
            cx.notify();
        }
    }

    pub(crate) fn handle_key_down(
        view: &mut WorkspaceView,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        if !view.sidebar.open || view.has_modal() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if view.sidebar.file_tree.inline_rename().is_some() {
            if key == "escape" {
                view.sidebar.file_tree.cancel_inline_rename();
                cx.stop_propagation();
                cx.notify();
                return;
            }
            if key == "enter" {
                Self::commit_inline_rename(view, false, window, cx);
                cx.stop_propagation();
                cx.notify();
                return;
            }
            let text_input = if !mods.control && !mods.alt && !mods.platform {
                printable_input(keystroke)
            } else {
                None
            };
            let clipboard_text = if mods.platform && key.eq_ignore_ascii_case("v") {
                cx.read_from_clipboard().and_then(|item| item.text())
            } else {
                None
            };
            let mut copied: Option<String> = None;
            let outcome = if let Some(rename) = view.sidebar.file_tree.inline_rename_mut() {
                rename.handle_key_edit(
                    key,
                    mods.platform,
                    mods.alt,
                    mods.control,
                    mods.shift,
                    text_input.as_deref(),
                    || clipboard_text,
                    |s| copied = Some(s),
                )
            } else {
                LineEditOutcome::Ignored
            };
            if let Some(s) = copied {
                cx.write_to_clipboard(ClipboardItem::new_string(s));
            }
            if outcome != LineEditOutcome::Ignored {
                cx.stop_propagation();
                cx.notify();
            } else if !mods.platform {
                cx.stop_propagation();
            }
            return;
        }

        if key == "escape" {
            view.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if mods.platform && mods.shift && key.eq_ignore_ascii_case("n") {
            let folder = view.sidebar.file_tree.target_folder_for_new_note();
            view.new_folder_in_folder(&folder, window, cx);
            cx.stop_propagation();
            return;
        }

        if mods.platform && key == "backspace" {
            match view.sidebar.file_tree.selected_row().cloned() {
                Some(FileTreeRow::Folder { rel_path, .. }) => {
                    view.request_trash_entry(rel_path, true, window, cx);
                    cx.stop_propagation();
                    return;
                }
                Some(FileTreeRow::File { rel_path, .. }) => {
                    view.request_trash_entry(rel_path, false, window, cx);
                    cx.stop_propagation();
                    return;
                }
                _ => {}
            }
        }

        if mods.platform && key.eq_ignore_ascii_case("n") {
            let folder = view.sidebar.file_tree.target_folder_for_new_note();
            view.new_note_in_folder(&folder, window, cx);
            cx.stop_propagation();
            return;
        }

        if key == "f2" {
            if view.sidebar.file_tree.start_inline_rename() {
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "enter" {
            let split = mods.platform;
            let selected = view.sidebar.file_tree.selected_row().cloned();
            match selected {
                Some(FileTreeRow::Folder { rel_path, .. }) => {
                    view.sidebar
                        .file_tree
                        .toggle_folder(&rel_path, view.vault.as_deref());
                    cx.notify();
                }
                Some(FileTreeRow::File {
                    rel_path,
                    is_markdown: true,
                    ..
                }) => {
                    view.open_note_path(&rel_path, split, None, window, cx);
                }
                Some(FileTreeRow::File {
                    rel_path,
                    is_markdown: false,
                    ..
                }) => {
                    view.open_non_markdown_file(&rel_path, window, cx);
                }
                Some(FileTreeRow::EmptyVaultNewNote) => {
                    view.new_note_in_folder(Path::new(""), window, cx);
                }
                _ => {}
            }
            cx.stop_propagation();
            return;
        }

        if mods.platform {
            return;
        }

        if key == "up" {
            view.sidebar.file_tree.move_up();
            if let Some(ix) = view.sidebar.file_tree.selected_index() {
                view.sidebar.scroll.scroll_to_item(ix);
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" {
            view.sidebar.file_tree.move_down();
            if let Some(ix) = view.sidebar.file_tree.selected_index() {
                view.sidebar.scroll.scroll_to_item(ix);
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "left" {
            view.sidebar.file_tree.handle_left(view.vault.as_deref());
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "right" {
            view.sidebar.file_tree.handle_right(view.vault.as_deref());
            cx.stop_propagation();
            cx.notify();
        }
    }

    pub(crate) fn open_file_context_menu(
        view: &mut WorkspaceView,
        rel_path: PathBuf,
        is_markdown: bool,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let parent_folder = rel_path.parent().map(Path::to_path_buf).unwrap_or_default();
        let mut items = vec![ContextMenuItem::Action {
            label: "Open",
            shortcut: None,
            destructive: false,
            action: ContextMenuAction::OpenFile(rel_path.clone(), false),
        }];
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Open in Split",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::OpenFile(rel_path.clone(), true),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(parent_folder.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(parent_folder),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Duplicate",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::DuplicateFile(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
        ]);
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Copy Link",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyLink(rel_path.clone()),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, false),
            },
        ]);
        view.set_context_menu(position, items, window, cx);
    }

    pub(crate) fn open_folder_context_menu(
        view: &mut WorkspaceView,
        rel_path: PathBuf,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, true),
            },
        ];
        view.set_context_menu(position, items, window, cx);
    }

    pub(crate) fn open_empty_context_menu(
        view: &mut WorkspaceView,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(PathBuf::new()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(PathBuf::new()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(PathBuf::new()),
            },
        ];
        view.set_context_menu(position, items, window, cx);
    }

    pub(crate) fn render(
        view: &WorkspaceView,
        window: &Window,
        cx: &mut Context<WorkspaceView>,
    ) -> impl IntoElement {
        let theme = view.theme();
        let tree_focused = view.sidebar.is_focused(window);
        let active_rel = view.active_note_rel_path(cx);
        let selected_idx = view.sidebar.file_tree.selected_index();
        let show_all = view.sidebar.file_tree.show_all_files();
        let inline_rename = view.sidebar.file_tree.inline_rename().cloned();
        let drag_source = view.sidebar.drag_source.clone();

        let hover_bg = theme.hover;
        let vault_label = view
            .vault()
            .map(|v| v.name().to_owned())
            .unwrap_or_else(|| "Vault".to_owned());
        let root_target_label = vault_label.clone();

        let header = div()
            .id("file-tree-header")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .h(px(34.0))
            .px(px(12.0))
            .child(
                div()
                    .flex_1()
                    .min_w_0()
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .text_ellipsis()
                    .text_size(px(12.0))
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.text_secondary)
                    .child(SharedString::from(vault_label)),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .flex_none()
                    .child(
                        div()
                            .id("sidebar-all-files-toggle")
                            .flex()
                            .items_center()
                            .justify_center()
                            .w(px(22.0))
                            .h(px(22.0))
                            .rounded(px(4.0))
                            .cursor_pointer()
                            .when(show_all, |btn| btn.bg(theme.accent_soft))
                            .when(!show_all, |btn| btn.hover(move |s| s.bg(hover_bg)))
                            .child(Icon::Sliders.render(
                                13.0,
                                if show_all {
                                    theme.accent
                                } else {
                                    theme.text_muted
                                },
                            ))
                            .tooltip(a11y_tooltip(
                                if show_all {
                                    "Showing all files"
                                } else {
                                    "Showing Markdown notes"
                                },
                                theme.clone(),
                            ))
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.toggle_sidebar_all_files(cx);
                            })),
                    ),
            );

        let mut list = div()
            .id("file-tree-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .py(px(6.0))
            .px(px(6.0))
            .gap(px(1.0))
            .overflow_y_scroll()
            .track_scroll(&view.sidebar.scroll)
            .on_mouse_down(
                MouseButton::Right,
                cx.listener(|this, event: &gpui::MouseDownEvent, window, cx| {
                    cx.stop_propagation();
                    this.open_file_tree_empty_context_menu(event.position, window, cx);
                }),
            )
            .can_drop(|dragged, _, _| {
                dragged.downcast_ref::<DraggedNote>().is_some_and(|entry| {
                    FileTreeState::can_drop_entry_on_folder(
                        &entry.rel_path,
                        entry.is_folder,
                        Path::new(""),
                    )
                })
            })
            .on_drag_move::<DraggedNote>(cx.listener(move |this, _, _, cx| {
                if let Some(ghost) = this.sidebar.drag_ghost.as_ref() {
                    let target = root_target_label.clone();
                    ghost.update(cx, |g, cx| {
                        if g.target_folder.as_deref() != Some(target.as_str()) {
                            g.target_folder = Some(target);
                            cx.notify();
                        }
                    });
                }
            }))
            .on_drop(cx.listener(|this, dragged: &DraggedNote, window, cx| {
                this.sidebar.clear_drag_state();
                if let Err(err) = this.move_entry_to_folder(
                    &dragged.rel_path,
                    dragged.is_folder,
                    dragged.is_markdown,
                    Path::new(""),
                    window,
                    cx,
                ) {
                    this.show_error_toast(err.to_string(), window, cx);
                }
            }));

        for (idx, row) in view.sidebar.file_tree.rows().iter().enumerate() {
            let is_selected = selected_idx == Some(idx);
            match row {
                FileTreeRow::Folder {
                    rel_path,
                    name,
                    depth,
                    expanded,
                } => {
                    let is_dragging = drag_source.as_deref() == Some(rel_path.as_path());
                    let is_renaming = inline_rename
                        .as_ref()
                        .is_some_and(|r| r.rel_path == *rel_path);
                    let folder_path = rel_path.clone();
                    let click_path = rel_path.clone();
                    let right_path = rel_path.clone();
                    let drop_path = rel_path.clone();
                    let can_drop_path = rel_path.clone();
                    let hover_path = rel_path.clone();
                    let chevron_icon = if *expanded {
                        Icon::ChevronDown
                    } else {
                        Icon::ChevronRight
                    };
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT;
                    let accent_soft = theme.accent_soft;
                    let accent_line = theme.accent_line;
                    let mut folder_el = div()
                        .id(("file-tree-folder", idx))
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(5.0))
                        .h(px(TREE_ROW_H))
                        .pl(px(indent))
                        .pr(px(8.0))
                        .rounded(px(6.0))
                        .text_size(px(13.0))
                        .text_color(theme.text)
                        .cursor_pointer()
                        .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                        .when(!(is_selected && tree_focused), |el| {
                            el.hover(move |s| s.bg(hover_bg))
                        })
                        .when(is_dragging, |el| el.opacity(0.45))
                        .can_drop(move |dragged, _, _| {
                            dragged.downcast_ref::<DraggedNote>().is_some_and(|entry| {
                                FileTreeState::can_drop_entry_on_folder(
                                    &entry.rel_path,
                                    entry.is_folder,
                                    &can_drop_path,
                                )
                            })
                        })
                        .drag_over::<DraggedNote>(move |style, _, _, _| {
                            style.bg(accent_soft).border_1().border_color(accent_line)
                        })
                        .on_drag_move::<DraggedNote>(cx.listener({
                            let folder_name = name.clone();
                            move |this, _, window, cx| {
                                Self::schedule_hover_expand(this, hover_path.clone(), window, cx);
                                if let Some(ghost) = this.sidebar.drag_ghost.as_ref() {
                                    let target = folder_name.clone();
                                    ghost.update(cx, |g, cx| {
                                        if g.target_folder.as_deref() != Some(target.as_str()) {
                                            g.target_folder = Some(target);
                                            cx.notify();
                                        }
                                    });
                                }
                            }
                        }))
                        .on_drop(cx.listener(move |this, dragged: &DraggedNote, window, cx| {
                            this.sidebar.clear_drag_state();
                            if let Err(err) = this.move_entry_to_folder(
                                &dragged.rel_path,
                                dragged.is_folder,
                                dragged.is_markdown,
                                &drop_path,
                                window,
                                cx,
                            ) {
                                this.show_error_toast(err.to_string(), window, cx);
                            }
                        }))
                        .on_mouse_down(
                            MouseButton::Right,
                            cx.listener(move |this, event: &gpui::MouseDownEvent, window, cx| {
                                cx.stop_propagation();
                                this.sidebar.file_tree.select_path(&right_path);
                                this.sidebar.focus(window);
                                Self::open_folder_context_menu(
                                    this,
                                    right_path.clone(),
                                    event.position,
                                    window,
                                    cx,
                                );
                            }),
                        )
                        .on_click(cx.listener(move |this, _, window, cx| {
                            if this
                                .sidebar
                                .file_tree
                                .inline_rename()
                                .is_some_and(|r| r.rel_path == click_path)
                            {
                                this.sidebar.focus(window);
                                cx.stop_propagation();
                                cx.notify();
                                return;
                            }
                            if this.sidebar.file_tree.inline_rename().is_some() {
                                Self::commit_inline_rename(this, true, window, cx);
                            }
                            this.sidebar.file_tree.select_path(&click_path);
                            this.sidebar
                                .file_tree
                                .toggle_folder(&folder_path, this.vault.as_deref());
                            this.sidebar.focus(window);
                            cx.notify();
                        }))
                        .child(chevron_icon.render(12.0, theme.text_muted))
                        .child(Icon::Folder.render(TREE_ICON, theme.text_muted));

                    if is_renaming {
                        let rename_el = if let Some(rename) = inline_rename.as_ref() {
                            render_line_input_text(rename.input(), theme, true, 14.0)
                        } else {
                            div()
                        };
                        folder_el = folder_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(3.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.accent)
                                .text_color(theme.text)
                                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                                .child(rename_el),
                        );
                    } else {
                        let drag_payload = DraggedNote {
                            rel_path: rel_path.clone(),
                            label: name.clone(),
                            is_folder: true,
                            is_markdown: false,
                        };
                        let ghost_theme = theme.clone();
                        let weak_view = cx.entity().downgrade();
                        folder_el = folder_el
                            .on_drag(drag_payload, move |dragged, _, _, cx| {
                                let label = dragged.label.clone();
                                let theme = ghost_theme.clone();
                                let ghost = cx.new(|_| DraggedNoteGhost {
                                    label,
                                    is_folder: true,
                                    target_folder: None,
                                    theme,
                                });
                                let ghost_ref = ghost.clone();
                                let source_path = dragged.rel_path.clone();
                                let _ = weak_view.update(cx, |this, cx| {
                                    this.sidebar.drag_source = Some(source_path);
                                    this.sidebar.drag_ghost = Some(ghost_ref);
                                    cx.notify();
                                });
                                ghost
                            })
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .child(SharedString::from(name.clone())),
                            )
                            .when_some(
                                view.sidebar
                                    .file_tree
                                    .folder_item_count(rel_path)
                                    .filter(|&count| count > 0),
                                |el, count| {
                                    el.child(
                                        div()
                                            .flex_none()
                                            .text_size(px(11.0))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(count.to_string())),
                                    )
                                },
                            );
                    }
                    list = list.child(folder_el);
                }
                FileTreeRow::File {
                    rel_path,
                    display_name,
                    depth,
                    is_markdown,
                    ..
                } => {
                    let is_current = active_rel.as_deref() == Some(rel_path.as_path());
                    let is_dragging = drag_source.as_deref() == Some(rel_path.as_path());
                    let is_renaming = inline_rename
                        .as_ref()
                        .is_some_and(|r| r.rel_path == *rel_path);
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT;
                    let click_path = rel_path.clone();
                    let is_md = *is_markdown;
                    let icon_color = if is_current {
                        theme.accent
                    } else {
                        theme.text_muted
                    };
                    let label_color = if is_md {
                        theme.text
                    } else {
                        theme.text_secondary
                    };
                    let mut row_el = div()
                        .id(("file-tree-file", idx))
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .h(px(TREE_ROW_H))
                        .pl(px(indent + 17.0))
                        .pr(px(8.0))
                        .rounded(px(6.0))
                        .text_size(px(13.0))
                        .text_color(label_color)
                        .cursor_pointer()
                        .when(is_current, |el| el.font_weight(FontWeight::MEDIUM))
                        .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                        .when(is_current && !tree_focused, |el| el.bg(theme.hover))
                        .when(
                            !(is_selected && tree_focused) && !(is_current && !tree_focused),
                            |el| el.hover(move |s| s.bg(hover_bg)),
                        )
                        .when(is_dragging, |el| el.opacity(0.45))
                        .child(
                            (if is_md { Icon::FileText } else { Icon::File })
                                .render(TREE_ICON, icon_color),
                        );

                    if is_renaming {
                        let rename_el = if let Some(rename) = inline_rename.as_ref() {
                            render_line_input_text(rename.input(), theme, true, 14.0)
                        } else {
                            div()
                        };
                        row_el = row_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(3.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.accent)
                                .text_color(theme.text)
                                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                                .child(rename_el),
                        );
                    } else {
                        row_el = row_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(display_name.clone())),
                        );
                    }

                    if !is_renaming {
                        let drag_payload = DraggedNote {
                            rel_path: rel_path.clone(),
                            label: display_name.clone(),
                            is_folder: false,
                            is_markdown: is_md,
                        };
                        let ghost_theme = theme.clone();
                        let weak_view = cx.entity().downgrade();
                        row_el = row_el.on_drag(drag_payload, move |dragged, _, _, cx| {
                            let label = dragged.label.clone();
                            let theme = ghost_theme.clone();
                            let ghost = cx.new(|_| DraggedNoteGhost {
                                label,
                                is_folder: false,
                                target_folder: None,
                                theme,
                            });
                            let ghost_ref = ghost.clone();
                            let source_path = dragged.rel_path.clone();
                            let _ = weak_view.update(cx, |this, cx| {
                                this.sidebar.drag_source = Some(source_path);
                                this.sidebar.drag_ghost = Some(ghost_ref);
                                cx.notify();
                            });
                            ghost
                        });
                    }

                    let right_file_path = rel_path.clone();
                    list = list.child(
                        row_el
                            .on_mouse_down(
                                MouseButton::Right,
                                cx.listener(
                                    move |this, event: &gpui::MouseDownEvent, window, cx| {
                                        cx.stop_propagation();
                                        this.sidebar.file_tree.select_path(&right_file_path);
                                        this.sidebar.focus(window);
                                        Self::open_file_context_menu(
                                            this,
                                            right_file_path.clone(),
                                            is_md,
                                            event.position,
                                            window,
                                            cx,
                                        );
                                    },
                                ),
                            )
                            .on_click(cx.listener(
                                move |this, event: &gpui::ClickEvent, window, cx| {
                                    if this
                                        .sidebar
                                        .file_tree
                                        .inline_rename()
                                        .is_some_and(|r| r.rel_path == click_path)
                                    {
                                        this.sidebar.focus(window);
                                        cx.stop_propagation();
                                        cx.notify();
                                        return;
                                    }
                                    if this.sidebar.file_tree.inline_rename().is_some() {
                                        Self::commit_inline_rename(this, true, window, cx);
                                    }
                                    this.sidebar.file_tree.select_path(&click_path);
                                    if is_md {
                                        this.open_note_path(
                                            &click_path,
                                            event.modifiers().platform,
                                            None,
                                            window,
                                            cx,
                                        );
                                    } else {
                                        this.open_non_markdown_file(&click_path, window, cx);
                                        this.sidebar.focus(window);
                                        cx.notify();
                                    }
                                },
                            )),
                    );
                }
                FileTreeRow::EmptyFolder { depth, label, .. } => {
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT + 17.0;
                    list = list.child(
                        div()
                            .id(("file-tree-empty-folder", idx))
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .pl(px(indent))
                            .pr(px(8.0))
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(label.clone())),
                    );
                }
                FileTreeRow::EmptyVaultMessage => {
                    list = list.child(
                        div()
                            .id("file-tree-empty-vault")
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .px(px(10.0))
                            .text_size(px(12.5))
                            .text_color(theme.text_muted)
                            .child("No notes yet"),
                    );
                }
                FileTreeRow::EmptyVaultNewNote => {
                    list = list.child(
                        div()
                            .id("file-tree-empty-new-note")
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent)
                            .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                            .when(is_selected && !tree_focused, |el| el.bg(theme.hover))
                            .child("New note \u{2318}N")
                            .on_click(cx.listener(|this, _, window, cx| {
                                this.new_note_in_folder(Path::new(""), window, cx);
                            })),
                    );
                }
            }
        }

        let resize_hover = theme.accent_line;
        let resize_handle = div()
            .id("file-tree-resize-handle")
            .w(px(4.0))
            .h_full()
            .flex_none()
            .cursor_col_resize()
            .hover(move |s| s.bg(resize_hover))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, event: &gpui::MouseDownEvent, _, cx| {
                    this.sidebar.start_resize(f32::from(event.position.x));
                    cx.stop_propagation();
                }),
            );

        div()
            .id("file-tree-sidebar")
            .flex()
            .flex_row()
            .flex_none()
            .w(px(view.sidebar.width))
            .h_full()
            .bg(theme.surface_2)
            .border_r_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .key_context("AnthologyFileTree")
            .track_focus(&view.sidebar.focus)
            .on_key_down(cx.listener(Self::handle_key_down))
            .child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .child(header)
                    .child(list),
            )
            .child(resize_handle)
    }
}
