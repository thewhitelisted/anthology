use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anthology_vault::registry::Dirs;
use anthology_vault::registry::store::VaultId;
use gpui::{
    App, Bounds, Context, Div, FocusHandle, Focusable, FontWeight, Hsla, IntoElement, KeyDownEvent,
    MouseButton, PathPromptOptions, ScrollHandle, SharedString, Subscription, TitlebarOptions,
    Window, WindowBounds, WindowControlArea, WindowHandle, WindowOptions, div, point, prelude::*,
    px, rgba, size,
};

use crate::a11y::{LABEL_REMOVE_MISSING_VAULT, a11y_tooltip};
use crate::launch::window_title;
use crate::theme::EditorTheme;
use crate::vault::{DiskVault, VaultSource};
use crate::vault_picker::{
    FolderPickOrigin, LocateAction, MISSING_LABEL, PICKER_HEADER, SHEET_W, VAULT_PICKER_SIDEBAR_W,
    VAULT_PICKER_TITLEBAR_H, VAULT_PICKER_WIN_H, VAULT_PICKER_WIN_W, VaultPickerState,
    VaultRegistryController, VaultSheet, format_last_opened, shorten_home_path,
};
use crate::versions::now_epoch_secs;
use crate::workspace_view::{CLOSE_CROSS, CloseActiveTab, WorkspaceView};

pub struct VaultPickerWindow {
    theme: EditorTheme,
    _appearance_sub: Subscription,
    controller: Option<VaultRegistryController>,
    state: VaultPickerState,
    focus_handle: FocusHandle,
    sidebar_scroll: ScrollHandle,
    start_watcher: bool,
}

impl VaultPickerWindow {
    pub fn new(
        mut controller: Option<VaultRegistryController>,
        can_dismiss: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let (recent, missing, error) = match controller.as_mut() {
            Some(ctrl) => match ctrl.list_vaults() {
                Ok((recent, missing)) => (recent, missing, None),
                Err(err) => (Vec::new(), Vec::new(), Some(err.to_string())),
            },
            None => (Vec::new(), Vec::new(), None),
        };
        let mut state = VaultPickerState::new(recent, missing, can_dismiss);
        state.error = error;
        let focus_handle = cx.focus_handle();
        window.focus(&focus_handle);
        let appearance_sub = cx.observe_window_appearance(window, |view, window, cx| {
            view.theme = EditorTheme::for_appearance(window.appearance());
            cx.notify();
        });
        Self {
            theme: EditorTheme::for_appearance(window.appearance()),
            _appearance_sub: appearance_sub,
            controller,
            state,
            focus_handle,
            sidebar_scroll: ScrollHandle::new(),
            start_watcher: false,
        }
    }

    pub fn open_window(
        controller: Option<VaultRegistryController>,
        can_dismiss: bool,
        cx: &mut App,
    ) -> gpui::Result<WindowHandle<Self>> {
        Self::open_window_with_watcher(controller, can_dismiss, false, cx)
    }

    pub fn open_window_with_watcher(
        controller: Option<VaultRegistryController>,
        can_dismiss: bool,
        start_watcher: bool,
        cx: &mut App,
    ) -> gpui::Result<WindowHandle<Self>> {
        for existing in cx.windows() {
            if let Some(handle) = existing.downcast::<Self>() {
                let _ = handle.update(cx, |view, window, cx| {
                    view.state.can_dismiss = can_dismiss;
                    view.start_watcher = view.start_watcher || start_watcher;
                    view.refresh(cx);
                    view.focus(window);
                    window.activate_window();
                    cx.activate(true);
                });
                return Ok(handle);
            }
        }

        let bounds = Bounds::centered(
            None,
            size(px(VAULT_PICKER_WIN_W), px(VAULT_PICKER_WIN_H)),
            cx,
        );
        let mut controller_opt = controller;
        let window = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                is_movable: true,
                titlebar: Some(TitlebarOptions {
                    title: Some("Anthology".into()),
                    appears_transparent: true,
                    traffic_light_position: Some(point(px(14.0), px(13.0))),
                }),
                ..Default::default()
            },
            |window, cx| {
                cx.new(|cx| {
                    let mut view = Self::new(controller_opt.take(), can_dismiss, window, cx);
                    view.start_watcher = start_watcher;
                    view
                })
            },
        )?;
        let _ = window.update(cx, |view, window, cx| {
            view.focus(window);
            cx.activate(true);
        });
        Ok(window)
    }

    pub fn focus(&self, window: &mut Window) {
        window.focus(&self.focus_handle);
    }

    pub fn state(&self) -> &VaultPickerState {
        &self.state
    }

    pub fn active_sheet(&self) -> Option<&VaultSheet> {
        self.state.sheet.as_ref()
    }

    pub fn set_registry(&mut self, controller: VaultRegistryController, cx: &mut Context<Self>) {
        self.controller = Some(controller);
        self.refresh(cx);
    }

    pub fn refresh(&mut self, cx: &mut Context<Self>) {
        let Some(controller) = self.controller.as_mut() else {
            return;
        };
        match controller.list_vaults() {
            Ok((recent, missing)) => {
                self.state.refresh(recent, missing);
                self.state.error = None;
            }
            Err(err) => {
                self.state.error = Some(err.to_string());
            }
        }
        cx.notify();
    }

    fn is_vault_open_in_workspace(&self, target_id: VaultId, cx: &App) -> bool {
        cx.windows().into_iter().any(|window| {
            window
                .downcast::<WorkspaceView>()
                .and_then(|handle| {
                    handle
                        .read(cx)
                        .ok()
                        .map(|view| view.vault_id() == Some(target_id))
                })
                .unwrap_or(false)
        })
    }

    fn focus_window_with_vault(&self, target_id: VaultId, cx: &mut App) -> bool {
        for window in cx.windows() {
            let Some(handle) = window.downcast::<WorkspaceView>() else {
                continue;
            };
            let matches = handle
                .read(cx)
                .ok()
                .is_some_and(|view| view.vault_id() == Some(target_id));
            if matches {
                let _ = handle.update(cx, |view, window, cx| {
                    view.focus_current(window, cx);
                    window.activate_window();
                    cx.activate(true);
                });
                return true;
            }
        }
        false
    }

    fn open_workspace_window_for_vault(
        &mut self,
        id: VaultId,
        path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        if self.focus_window_with_vault(id, cx) {
            window.remove_window();
            return true;
        }
        let Ok(disk_vault) = DiskVault::open(path) else {
            self.state.error = Some(format!("Failed to open {}", path.display()));
            cx.notify();
            return false;
        };
        let dirs = self.controller.as_ref().map(|ctrl| ctrl.dirs().clone());
        let paths = self.controller.as_ref().map(|ctrl| ctrl.vault_paths(id));
        let title = window_title(Some(disk_vault.name()));
        let bounds = Bounds::centered(None, size(px(1100.0), px(720.0)), cx);
        let start_watcher = self.start_watcher;
        let mut vault_opt = Some(disk_vault);
        let opened = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                is_movable: true,
                titlebar: Some(TitlebarOptions {
                    title: Some(title.into()),
                    appears_transparent: true,
                    traffic_light_position: Some(point(px(14.0), px(13.0))),
                }),
                ..Default::default()
            },
            |window, cx| {
                let vault = vault_opt
                    .take()
                    .map(|v| Box::new(v) as Box<dyn VaultSource>);
                cx.new(|cx| {
                    let mut view = WorkspaceView::new(vault, None, None, window, cx);
                    view.set_vault_id(id);
                    if let Some(dirs) = dirs.clone()
                        && let Ok(controller) = VaultRegistryController::load_default(dirs)
                    {
                        view.set_vault_registry(controller);
                    }
                    if let Some(paths) = paths.clone() {
                        view.restore_session_file(&paths.session_path, window, cx);
                        view.set_session_path(paths.session_path);
                        let _ = view.init_snapshots(
                            &paths.external_repo_dir,
                            &paths.db_path,
                            Some(paths.stat_cache_path),
                        );
                    }
                    if start_watcher {
                        let _ = view.start_watcher(cx);
                    }
                    view
                })
            },
        );
        match opened {
            Ok(workspace_window) => {
                let _ = workspace_window.update(cx, |view, window, cx| {
                    view.focus_current(window, cx);
                    window.activate_window();
                    cx.activate(true);
                });
                window.remove_window();
                true
            }
            Err(err) => {
                self.state.error = Some(err.to_string());
                cx.notify();
                false
            }
        }
    }

    pub fn open_vault_by_id(
        &mut self,
        id: VaultId,
        path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        if self.focus_window_with_vault(id, cx) {
            window.remove_window();
            return true;
        }
        let now = now_epoch_secs();
        if let Some(controller) = self.controller.as_mut() {
            match controller.open_folder(path, now) {
                Ok(Ok((opened_id, opened_path, _))) => {
                    return self.open_workspace_window_for_vault(
                        opened_id,
                        &opened_path,
                        window,
                        cx,
                    );
                }
                Ok(Err(kind)) => {
                    self.state.sheet = Some(VaultSheet::Refusal {
                        kind,
                        folder_path: path.to_path_buf(),
                        origin: FolderPickOrigin::OpenFolder,
                    });
                    cx.notify();
                    return false;
                }
                Err(err) => {
                    self.state.error = Some(err.to_string());
                    cx.notify();
                    return false;
                }
            }
        }
        self.open_workspace_window_for_vault(id, path, window, cx)
    }

    pub fn open_vault_in_new_window(
        &mut self,
        id: VaultId,
        path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        self.open_vault_by_id(id, path, window, cx)
    }

    pub fn submit_open_folder(
        &mut self,
        folder: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.submit_folder_with_origin(folder, FolderPickOrigin::OpenFolder, false, window, cx);
    }

    pub fn submit_new_vault_folder(
        &mut self,
        folder: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let mut created_dir = false;
        if !folder.exists() {
            if let Err(err) = fs::create_dir_all(folder) {
                self.state.error = Some(err.to_string());
                cx.notify();
                return;
            }
            created_dir = true;
        }
        self.submit_folder_with_origin(folder, FolderPickOrigin::NewVault, created_dir, window, cx);
    }

    fn submit_folder_with_origin(
        &mut self,
        folder: &Path,
        origin: FolderPickOrigin,
        cleanup_on_failure: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let now = now_epoch_secs();
        let Some(controller) = self.controller.as_mut() else {
            if cleanup_on_failure {
                let _ = fs::remove_dir(folder);
            }
            self.state.error = Some("Vault registry is unavailable.".to_owned());
            cx.notify();
            return;
        };
        match controller.open_folder(folder, now) {
            Ok(Ok((id, path, _))) => {
                self.state.error = None;
                self.open_workspace_window_for_vault(id, &path, window, cx);
            }
            Ok(Err(kind)) => {
                if cleanup_on_failure {
                    let _ = fs::remove_dir(folder);
                }
                self.state.error = None;
                self.state.sheet = Some(VaultSheet::Refusal {
                    kind,
                    folder_path: folder.to_path_buf(),
                    origin,
                });
                cx.notify();
            }
            Err(err) => {
                if cleanup_on_failure {
                    let _ = fs::remove_dir(folder);
                }
                self.state.error = Some(err.to_string());
                cx.notify();
            }
        }
    }

    pub fn submit_locate_folder(
        &mut self,
        missing_id: VaultId,
        folder: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.run_locate(missing_id, folder, false, window, cx);
    }

    fn run_locate(
        &mut self,
        missing_id: VaultId,
        folder: &Path,
        confirm_low_overlap: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let now = now_epoch_secs();
        let open_ids: Vec<VaultId> = cx
            .windows()
            .into_iter()
            .filter_map(|w| {
                w.downcast::<WorkspaceView>()
                    .and_then(|h| h.read(cx).ok().and_then(|v| v.vault_id()))
            })
            .collect();
        let Some(controller) = self.controller.as_mut() else {
            self.state.error = Some("Vault registry is unavailable.".to_owned());
            cx.notify();
            return;
        };
        let result =
            controller.locate_folder(missing_id, folder, confirm_low_overlap, now, |other| {
                open_ids.contains(&other)
            });
        match result {
            Ok(LocateAction::ShowSheet(sheet)) => {
                self.state.sheet = Some(sheet);
                self.state.error = None;
                cx.notify();
            }
            Ok(LocateAction::Assigned { id, path }) => {
                self.state.sheet = None;
                self.open_workspace_window_for_vault(id, &path, window, cx);
            }
            Err(err) => {
                self.state.error = Some(err.to_string());
                cx.notify();
            }
        }
    }

    pub fn request_remove_missing_vault(&mut self, id: VaultId, cx: &mut Context<Self>) {
        let Some(item) = self
            .state
            .missing
            .iter()
            .find(|item| item.id == id)
            .cloned()
        else {
            return;
        };
        self.state.sheet = Some(VaultSheet::ConfirmRemoveMissing {
            vault_id: item.id,
            vault_name: item.name,
            folder_path: item.last_path,
        });
        cx.notify();
    }

    pub fn confirm_remove_missing_vault(&mut self, cx: &mut Context<Self>) {
        let vault_id = match self.state.sheet.as_ref() {
            Some(VaultSheet::ConfirmRemoveMissing { vault_id, .. }) => *vault_id,
            _ => return,
        };
        self.state.sheet = None;
        let Some(controller) = self.controller.as_mut() else {
            self.state.error = Some("Vault registry is unavailable.".to_owned());
            cx.notify();
            return;
        };
        match controller.remove_vault(vault_id) {
            Ok(()) => {
                self.refresh(cx);
            }
            Err(err) => {
                if let Ok((recent, missing)) = controller.list_vaults() {
                    self.state.refresh(recent, missing);
                }
                self.state.error = Some(err.to_string());
                cx.notify();
            }
        }
    }

    pub fn confirm_low_overlap_locate(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let (missing_id, folder_path) = match self.state.sheet.as_ref() {
            Some(VaultSheet::LowOverlap {
                missing_id,
                folder_path,
                ..
            }) => (*missing_id, folder_path.clone()),
            _ => return,
        };
        self.run_locate(missing_id, &folder_path, true, window, cx);
    }

    pub fn resolve_already_registered_open(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let (other_id, other_path) = match self.state.sheet.as_ref() {
            Some(VaultSheet::AlreadyRegistered {
                other_id,
                other_path,
                ..
            }) => (*other_id, other_path.clone()),
            _ => return,
        };
        self.state.sheet = None;
        if self.focus_window_with_vault(other_id, cx) {
            window.remove_window();
        } else {
            self.open_vault_by_id(other_id, &other_path, window, cx);
        }
    }

    pub fn resolve_already_registered_remove(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let (missing_id, other_id, folder_path, other_is_open) = match self.state.sheet.as_ref() {
            Some(VaultSheet::AlreadyRegistered {
                missing_id,
                other_id,
                folder_path,
                other_is_open,
                ..
            }) => (*missing_id, *other_id, folder_path.clone(), *other_is_open),
            _ => return,
        };
        if other_is_open || self.is_vault_open_in_workspace(other_id, cx) {
            return;
        }
        if let Some(controller) = self.controller.as_mut()
            && let Err(err) = controller.remove_vault(other_id)
        {
            self.state.error = Some(err.to_string());
            self.state.sheet = None;
            cx.notify();
            return;
        }
        self.state.sheet = None;
        self.run_locate(missing_id, &folder_path, false, window, cx);
    }

    pub fn dismiss_sheet(&mut self, cx: &mut Context<Self>) {
        self.state.sheet = None;
        cx.notify();
    }

    fn default_new_vault_parent() -> PathBuf {
        if let Some(home) = env::var_os("HOME").map(PathBuf::from) {
            let docs = home.join("Documents");
            if docs.is_dir() {
                return docs;
            }
            return home;
        }
        PathBuf::from("/")
    }

    pub fn prompt_for_vault_folder(
        &mut self,
        origin: FolderPickOrigin,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if origin == FolderPickOrigin::NewVault {
            let parent = Self::default_new_vault_parent();
            let receiver = cx.prompt_for_new_path(&parent, Some("My Vault"));
            cx.spawn_in(window, async move |this, cx| match receiver.await {
                Ok(Ok(Some(folder))) => {
                    let _ = this.update_in(cx, |view, window, cx| {
                        view.submit_new_vault_folder(&folder, window, cx);
                    });
                }
                Ok(Ok(None)) | Err(_) => {}
                Ok(Err(err)) => {
                    let _ = this.update(cx, |view, cx| {
                        view.state.error = Some(err.to_string());
                        cx.notify();
                    });
                }
            })
            .detach();
            return;
        }

        let prompt = match origin {
            FolderPickOrigin::OpenFolder => "Open Vault Folder",
            FolderPickOrigin::Locate(_) => "Locate Vault Folder",
            FolderPickOrigin::NewVault => unreachable!(),
        };
        let receiver = cx.prompt_for_paths(PathPromptOptions {
            files: false,
            directories: true,
            multiple: false,
            prompt: Some(prompt.into()),
        });
        cx.spawn_in(window, async move |this, cx| match receiver.await {
            Ok(Ok(Some(paths))) => {
                let Some(folder) = paths.into_iter().next() else {
                    return;
                };
                let _ = this.update_in(cx, |view, window, cx| match origin {
                    FolderPickOrigin::OpenFolder => {
                        view.submit_open_folder(&folder, window, cx);
                    }
                    FolderPickOrigin::Locate(missing_id) => {
                        view.submit_locate_folder(missing_id, &folder, window, cx);
                    }
                    FolderPickOrigin::NewVault => {
                        view.submit_new_vault_folder(&folder, window, cx);
                    }
                });
            }
            Ok(Ok(None)) | Err(_) => {}
            Ok(Err(err)) => {
                let _ = this.update(cx, |view, cx| {
                    view.state.error = Some(err.to_string());
                    cx.notify();
                });
            }
        })
        .detach();
    }

    fn on_close_window(
        &mut self,
        _: &CloseActiveTab,
        window: &mut Window,
        _cx: &mut Context<Self>,
    ) {
        if self.state.can_dismiss {
            window.remove_window();
        }
    }

    fn on_key_down(&mut self, event: &KeyDownEvent, window: &mut Window, cx: &mut Context<Self>) {
        let key = event.keystroke.key.as_str();
        let mods = event.keystroke.modifiers;

        if self.state.sheet.is_some() {
            if key == "escape" {
                self.state.sheet = None;
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "escape" {
            if self.state.can_dismiss {
                window.remove_window();
            }
            cx.stop_propagation();
            return;
        }

        if key == "w" && mods.platform && self.state.can_dismiss {
            window.remove_window();
            cx.stop_propagation();
            return;
        }

        if key == "up" || (!mods.control && !mods.alt && !mods.platform && key == "k") {
            self.state.move_up();
            self.sidebar_scroll
                .scroll_to_item(1 + self.state.selected_recent);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && !mods.platform && key == "j") {
            self.state.move_down();
            self.sidebar_scroll
                .scroll_to_item(1 + self.state.selected_recent);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "enter" {
            if let Some(selected) = self.state.selected_vault().cloned() {
                if mods.platform {
                    self.open_vault_in_new_window(selected.id, &selected.path, window, cx);
                } else {
                    self.open_vault_by_id(selected.id, &selected.path, window, cx);
                }
            }
            cx.stop_propagation();
        }
    }

    fn render_sidebar(&self, now: i64, cx: &mut Context<Self>) -> Div {
        let theme = self.theme.clone();

        let mut recent_items: Vec<gpui::AnyElement> = Vec::new();
        if self.state.recent.is_empty() {
            recent_items.push(
                div()
                    .px(px(8.0))
                    .py(px(8.0))
                    .text_size(px(12.0))
                    .text_color(theme.text_muted)
                    .child("No recent vaults yet.")
                    .into_any_element(),
            );
        } else {
            for (index, item) in self.state.recent.iter().enumerate() {
                let selected = index == self.state.selected_recent;
                let vault_id = item.id;
                let vault_path = item.path.clone();
                let notes_label = if item.note_count == 1 {
                    "1 note".to_owned()
                } else {
                    format!("{} notes", item.note_count)
                };
                let opened_label = format_last_opened(item.last_opened, now);
                let meta_line = format!("{notes_label} \u{00B7} {opened_label}");
                let display_path = shorten_home_path(&item.path);
                let hover_bg = theme.chrome;

                let row = div()
                    .flex()
                    .flex_col()
                    .w_full()
                    .px(px(10.0))
                    .py(px(8.0))
                    .gap(px(2.0))
                    .rounded(px(6.0))
                    .border_1()
                    .cursor_pointer()
                    .when(selected, |el| {
                        el.bg(theme.accent_soft).border_color(theme.accent_line)
                    })
                    .when(!selected, |el| {
                        el.border_color(Hsla::transparent_black())
                            .hover(move |s| s.bg(hover_bg))
                    })
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, event: &gpui::MouseDownEvent, window, cx| {
                            this.state.select_recent(index);
                            if event.click_count >= 2 {
                                this.open_vault_by_id(vault_id, &vault_path, window, cx);
                            } else {
                                cx.notify();
                            }
                        }),
                    )
                    .child(
                        div()
                            .w_full()
                            .min_w_0()
                            .text_size(px(13.0))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .text_ellipsis()
                            .child(SharedString::from(item.name.clone())),
                    )
                    .child(
                        div()
                            .w_full()
                            .min_w_0()
                            .font_family(theme.mono_font_family)
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .text_ellipsis()
                            .child(SharedString::from(display_path)),
                    )
                    .child(
                        div()
                            .w_full()
                            .min_w_0()
                            .pt(px(2.0))
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .text_ellipsis()
                            .child(SharedString::from(meta_line)),
                    );
                recent_items.push(row.into_any_element());
            }
        }

        let missing_section = if self.state.missing.is_empty() {
            None
        } else {
            let mut list = div()
                .flex()
                .flex_col()
                .gap(px(6.0))
                .w_full()
                .pt(px(10.0))
                .border_t_1()
                .border_color(theme.border)
                .child(
                    div()
                        .px(px(8.0))
                        .text_size(px(11.0))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.warning)
                        .child("Missing vaults"),
                );

            for (missing_idx, item) in self.state.missing.iter().enumerate() {
                let missing_id = item.id;
                let display_path = shorten_home_path(&item.last_path);
                let hover_surface = theme.chrome;
                let hover_danger_bg = theme.danger_soft;
                let hover_danger_border = theme.danger_line;
                let hover_danger_text = theme.danger;

                let card = div()
                    .flex()
                    .flex_col()
                    .gap(px(6.0))
                    .w_full()
                    .p(px(8.0))
                    .rounded(px(6.0))
                    .bg(theme.warning_soft)
                    .border_1()
                    .border_color(theme.warning_line)
                    .child(
                        div()
                            .flex()
                            .flex_col()
                            .gap(px(2.0))
                            .min_w_0()
                            .child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(5.0))
                                    .min_w_0()
                                    .child(
                                        div()
                                            .text_size(px(12.5))
                                            .text_color(theme.warning)
                                            .child("\u{26A0}"),
                                    )
                                    .child(
                                        div()
                                            .flex_1()
                                            .min_w_0()
                                            .text_size(px(12.5))
                                            .font_weight(FontWeight::MEDIUM)
                                            .text_color(theme.text)
                                            .overflow_hidden()
                                            .whitespace_nowrap()
                                            .text_ellipsis()
                                            .child(SharedString::from(item.name.clone())),
                                    ),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(theme.warning)
                                    .child(MISSING_LABEL),
                            )
                            .child(
                                div()
                                    .w_full()
                                    .min_w_0()
                                    .font_family(theme.mono_font_family)
                                    .text_size(px(10.5))
                                    .text_color(theme.text_muted)
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .child(SharedString::from(display_path)),
                            ),
                    )
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .child(
                                div()
                                    .flex_1()
                                    .h(px(24.0))
                                    .px(px(8.0))
                                    .flex()
                                    .items_center()
                                    .justify_center()
                                    .rounded(px(5.0))
                                    .bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border_strong)
                                    .text_size(px(11.5))
                                    .font_weight(FontWeight::MEDIUM)
                                    .text_color(theme.text)
                                    .cursor_pointer()
                                    .hover(move |s| s.bg(hover_surface))
                                    .on_mouse_down(
                                        MouseButton::Left,
                                        cx.listener(move |this, _, window, cx| {
                                            this.prompt_for_vault_folder(
                                                FolderPickOrigin::Locate(missing_id),
                                                window,
                                                cx,
                                            );
                                        }),
                                    )
                                    .child("Locate folder\u{2026}"),
                            )
                            .child(
                                div()
                                    .id(("missing-vault-remove", missing_idx))
                                    .w(px(24.0))
                                    .h(px(24.0))
                                    .flex()
                                    .items_center()
                                    .justify_center()
                                    .rounded(px(5.0))
                                    .bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border_strong)
                                    .text_size(px(13.0))
                                    .text_color(theme.text_secondary)
                                    .cursor_pointer()
                                    .hover(move |s| {
                                        s.bg(hover_danger_bg)
                                            .border_color(hover_danger_border)
                                            .text_color(hover_danger_text)
                                    })
                                    .tooltip(a11y_tooltip(
                                        LABEL_REMOVE_MISSING_VAULT,
                                        theme.clone(),
                                    ))
                                    .on_mouse_down(
                                        MouseButton::Left,
                                        cx.listener(move |this, _, _, cx| {
                                            this.request_remove_missing_vault(missing_id, cx);
                                        }),
                                    )
                                    .child(CLOSE_CROSS),
                            ),
                    );
                list = list.child(card);
            }
            Some(list)
        };

        let has_recent = !self.state.recent.is_empty();

        div()
            .w(px(VAULT_PICKER_SIDEBAR_W))
            .h_full()
            .flex()
            .flex_col()
            .min_h_0()
            .bg(theme.surface_2)
            .border_r_1()
            .border_color(theme.border)
            .child(
                div()
                    .id("vault-picker-sidebar-scroll")
                    .flex_1()
                    .min_h_0()
                    .overflow_y_scroll()
                    .track_scroll(&self.sidebar_scroll)
                    .p(px(10.0))
                    .flex()
                    .flex_col()
                    .gap(px(4.0))
                    .child(
                        div()
                            .px(px(8.0))
                            .pb(px(2.0))
                            .text_size(px(11.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(theme.text_muted)
                            .child("Recent vaults"),
                    )
                    .children(recent_items)
                    .children(missing_section),
            )
            .when(has_recent, |el| {
                el.child(
                    div()
                        .px(px(12.0))
                        .py(px(8.0))
                        .border_t_1()
                        .border_color(theme.border)
                        .text_size(px(10.5))
                        .text_color(theme.text_muted)
                        .child(
                            "\u{2191}\u{2193} select \u{00B7} \u{21A9} open \u{00B7} \u{2318}\u{21A9} new window",
                        ),
                )
            })
    }

    fn render_action_row(
        &self,
        title: &'static str,
        description: &'static str,
        button_label: &'static str,
        primary: bool,
        on_click: impl Fn(&mut Self, &gpui::MouseDownEvent, &mut Window, &mut Context<Self>) + 'static,
        cx: &mut Context<Self>,
    ) -> Div {
        let theme = self.theme.clone();
        let secondary_hover = theme.surface_2;
        div()
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(16.0))
            .w_full()
            .py(px(10.0))
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(2.0))
                    .min_w_0()
                    .flex_1()
                    .child(
                        div()
                            .text_size(px(13.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text)
                            .child(title),
                    )
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(description),
                    ),
            )
            .child(
                div()
                    .px(px(14.0))
                    .h(px(30.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .rounded(px(6.0))
                    .text_size(px(12.5))
                    .font_weight(FontWeight::MEDIUM)
                    .whitespace_nowrap()
                    .cursor_pointer()
                    .when(primary, |el| {
                        el.bg(theme.accent)
                            .text_color(theme.accent_ink)
                            .hover(|s| s.opacity(0.9))
                    })
                    .when(!primary, |el| {
                        el.bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_color(theme.text)
                            .hover(move |s| s.bg(secondary_hover))
                    })
                    .on_mouse_down(MouseButton::Left, cx.listener(on_click))
                    .child(button_label),
            )
    }

    fn render_main_pane(&self, cx: &mut Context<Self>) -> Div {
        let theme = self.theme.clone();
        let selected = self.state.selected_vault().cloned();
        let primary_open_label = self.state.primary_open_label();
        let version_label = format!("Version {}", env!("CARGO_PKG_VERSION"));
        let has_selected = selected.is_some();

        let selected_section = selected.map(|item| {
            let vault_id = item.id;
            let vault_path = item.path.clone();
            let display_path = shorten_home_path(&item.path);
            let notes_label = if item.note_count == 1 {
                "1 note".to_owned()
            } else {
                format!("{} notes", item.note_count)
            };

            div()
                .flex()
                .flex_col()
                .gap(px(10.0))
                .w_full()
                .p(px(14.0))
                .rounded(px(8.0))
                .bg(theme.surface)
                .border_1()
                .border_color(theme.border)
                .child(
                    div()
                        .flex()
                        .flex_col()
                        .gap(px(3.0))
                        .min_w_0()
                        .child(
                            div()
                                .text_size(px(14.5))
                                .font_weight(FontWeight::SEMIBOLD)
                                .text_color(theme.text)
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(item.name)),
                        )
                        .child(
                            div()
                                .font_family(theme.mono_font_family)
                                .text_size(px(11.5))
                                .text_color(theme.text_muted)
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(display_path)),
                        )
                        .child(
                            div()
                                .text_size(px(11.5))
                                .text_color(theme.text_secondary)
                                .child(SharedString::from(notes_label)),
                        ),
                )
                .child(
                    div()
                        .w_full()
                        .h(px(32.0))
                        .flex()
                        .items_center()
                        .justify_center()
                        .rounded(px(6.0))
                        .bg(theme.accent)
                        .text_size(px(13.0))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.accent_ink)
                        .cursor_pointer()
                        .hover(|s| s.opacity(0.9))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(move |this, _, window, cx| {
                                this.open_vault_by_id(vault_id, &vault_path, window, cx);
                            }),
                        )
                        .child(SharedString::from(primary_open_label)),
                )
        });

        let open_folder_row = self.render_action_row(
            "Open folder as vault",
            "Choose an existing folder of Markdown files.",
            "Open folder\u{2026}",
            false,
            |this, _, window, cx| {
                this.prompt_for_vault_folder(FolderPickOrigin::OpenFolder, window, cx);
            },
            cx,
        );

        let new_vault_row = self.render_action_row(
            "Create new vault",
            "Create a new folder for your notes.",
            "New vault\u{2026}",
            !has_selected,
            |this, _, window, cx| {
                this.prompt_for_vault_folder(FolderPickOrigin::NewVault, window, cx);
            },
            cx,
        );

        div()
            .flex_1()
            .min_w_0()
            .h_full()
            .flex()
            .flex_col()
            .justify_between()
            .p(px(28.0))
            .bg(theme.bg)
            .child(
                div()
                    .flex()
                    .flex_col()
                    .gap(px(16.0))
                    .child(
                        div()
                            .flex()
                            .flex_col()
                            .gap(px(2.0))
                            .child(
                                div()
                                    .font_family(theme.body_font_family)
                                    .text_size(px(26.0))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child("Anthology"),
                            )
                            .child(
                                div()
                                    .text_size(px(12.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(version_label)),
                            ),
                    )
                    .when_some(self.state.error.clone(), |el, error| {
                        el.child(
                            div()
                                .px(px(10.0))
                                .py(px(8.0))
                                .rounded(px(6.0))
                                .bg(theme.danger_soft)
                                .border_1()
                                .border_color(theme.danger_line)
                                .text_size(px(12.0))
                                .text_color(theme.danger)
                                .child(SharedString::from(error)),
                        )
                    })
                    .children(selected_section)
                    .child(
                        div()
                            .flex()
                            .flex_col()
                            .w_full()
                            .when(has_selected, |el| {
                                el.pt(px(8.0)).border_t_1().border_color(theme.border)
                            })
                            .child(new_vault_row)
                            .child(
                                div()
                                    .w_full()
                                    .border_t_1()
                                    .border_color(theme.border)
                                    .child(open_folder_row),
                            ),
                    ),
            )
            .child(
                div()
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child("Each vault opens in its own window."),
            )
    }

    fn render_sheet(&self, sheet: &VaultSheet, cx: &mut Context<Self>) -> Div {
        let theme = self.theme.clone();
        let title = sheet.title();
        let body = sheet.body();
        let path_line = shorten_home_path(sheet.folder_path());
        let secondary_hover = theme.surface_2;
        let danger_hover = theme.danger_soft;

        let is_warning = matches!(
            sheet,
            VaultSheet::ConfirmRemoveMissing { .. } | VaultSheet::LowOverlap { .. }
        );

        let buttons = match sheet {
            VaultSheet::ConfirmRemoveMissing { .. } => div()
                .flex()
                .flex_row()
                .items_center()
                .justify_end()
                .gap(px(8.0))
                .w_full()
                .child(
                    div()
                        .px(px(12.0))
                        .h(px(28.0))
                        .flex()
                        .items_center()
                        .rounded(px(6.0))
                        .bg(theme.surface)
                        .border_1()
                        .border_color(theme.danger)
                        .text_size(px(12.5))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.danger)
                        .cursor_pointer()
                        .hover(move |s| s.bg(danger_hover))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                this.confirm_remove_missing_vault(cx);
                            }),
                        )
                        .child("Delete History and Remove"),
                )
                .child(
                    div()
                        .px(px(12.0))
                        .h(px(28.0))
                        .flex()
                        .items_center()
                        .rounded(px(6.0))
                        .bg(theme.accent)
                        .text_size(px(12.5))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.accent_ink)
                        .cursor_pointer()
                        .hover(|s| s.opacity(0.9))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                this.dismiss_sheet(cx);
                            }),
                        )
                        .child("Cancel"),
                ),
            VaultSheet::Refusal { origin, .. } => {
                let origin = *origin;
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_end()
                    .gap(px(8.0))
                    .w_full()
                    .child(
                        div()
                            .px(px(12.0))
                            .h(px(28.0))
                            .flex()
                            .items_center()
                            .rounded(px(6.0))
                            .bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text)
                            .cursor_pointer()
                            .hover(move |s| s.bg(secondary_hover))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(|this, _, _, cx| {
                                    this.dismiss_sheet(cx);
                                }),
                            )
                            .child("Cancel"),
                    )
                    .child(
                        div()
                            .px(px(12.0))
                            .h(px(28.0))
                            .flex()
                            .items_center()
                            .rounded(px(6.0))
                            .bg(theme.accent)
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent_ink)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(move |this, _, window, cx| {
                                    this.dismiss_sheet(cx);
                                    this.prompt_for_vault_folder(origin, window, cx);
                                }),
                            )
                            .child("Choose Another Folder\u{2026}"),
                    )
            }
            VaultSheet::AlreadyRegistered { .. } => {
                let primary_label = sheet.already_registered_primary_label().unwrap_or_default();
                let remove_label = sheet.already_registered_remove_label().unwrap_or_default();
                let remove_enabled = sheet.already_registered_remove_enabled();
                let disabled_hint = sheet.already_registered_disabled_hint();

                div()
                    .flex()
                    .flex_col()
                    .gap(px(8.0))
                    .w_full()
                    .child(
                        div()
                            .w_full()
                            .h(px(30.0))
                            .flex()
                            .items_center()
                            .justify_center()
                            .rounded(px(6.0))
                            .bg(theme.accent)
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent_ink)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(|this, _, window, cx| {
                                    this.resolve_already_registered_open(window, cx);
                                }),
                            )
                            .child(SharedString::from(primary_label)),
                    )
                    .child(
                        div()
                            .flex()
                            .flex_col()
                            .gap(px(4.0))
                            .w_full()
                            .child(
                                div()
                                    .w_full()
                                    .h(px(30.0))
                                    .flex()
                                    .items_center()
                                    .justify_center()
                                    .rounded(px(6.0))
                                    .bg(theme.surface)
                                    .border_1()
                                    .when(remove_enabled, |el| {
                                        el.border_color(theme.danger)
                                            .text_color(theme.danger)
                                            .cursor_pointer()
                                            .hover(move |s| s.bg(danger_hover))
                                    })
                                    .when(!remove_enabled, |el| {
                                        el.border_color(theme.border)
                                            .text_color(theme.text_muted)
                                            .opacity(0.6)
                                    })
                                    .text_size(px(12.5))
                                    .font_weight(FontWeight::MEDIUM)
                                    .on_mouse_down(
                                        MouseButton::Left,
                                        cx.listener(move |this, _, window, cx| {
                                            if remove_enabled {
                                                this.resolve_already_registered_remove(window, cx);
                                            }
                                        }),
                                    )
                                    .child(SharedString::from(remove_label)),
                            )
                            .when_some(disabled_hint, |el, hint| {
                                el.child(
                                    div()
                                        .text_size(px(11.5))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(hint)),
                                )
                            }),
                    )
                    .child(
                        div()
                            .w_full()
                            .h(px(30.0))
                            .flex()
                            .items_center()
                            .justify_center()
                            .rounded(px(6.0))
                            .bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text)
                            .cursor_pointer()
                            .hover(move |s| s.bg(secondary_hover))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(|this, _, _, cx| {
                                    this.dismiss_sheet(cx);
                                }),
                            )
                            .child("Cancel"),
                    )
            }
            VaultSheet::LowOverlap { .. } => div()
                .flex()
                .flex_row()
                .items_center()
                .justify_end()
                .gap(px(8.0))
                .w_full()
                .child(
                    div()
                        .px(px(12.0))
                        .h(px(28.0))
                        .flex()
                        .items_center()
                        .rounded(px(6.0))
                        .bg(theme.surface)
                        .border_1()
                        .border_color(theme.border_strong)
                        .text_size(px(12.5))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.text)
                        .cursor_pointer()
                        .hover(move |s| s.bg(secondary_hover))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, window, cx| {
                                this.confirm_low_overlap_locate(window, cx);
                            }),
                        )
                        .child("Use This Folder"),
                )
                .child(
                    div()
                        .px(px(12.0))
                        .h(px(28.0))
                        .flex()
                        .items_center()
                        .rounded(px(6.0))
                        .bg(theme.accent)
                        .text_size(px(12.5))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.accent_ink)
                        .cursor_pointer()
                        .hover(|s| s.opacity(0.9))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                this.dismiss_sheet(cx);
                            }),
                        )
                        .child("Cancel"),
                ),
        };

        div()
            .absolute()
            .inset_0()
            .occlude()
            .flex()
            .items_center()
            .justify_center()
            .bg(rgba(0x1D1C1A40))
            .on_mouse_down(MouseButton::Left, |_, _, cx| {
                cx.stop_propagation();
            })
            .child(
                div()
                    .flex()
                    .flex_col()
                    .w(px(SHEET_W))
                    .p(px(20.0))
                    .gap(px(12.0))
                    .rounded(px(10.0))
                    .bg(theme.surface)
                    .border_1()
                    .border_color(theme.border_strong)
                    .shadow_lg()
                    .font_family(theme.ui_font_family)
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(8.0))
                            .when(is_warning, |el| {
                                el.child(
                                    div()
                                        .text_size(px(15.0))
                                        .text_color(theme.warning)
                                        .child("\u{26A0}"),
                                )
                            })
                            .child(
                                div()
                                    .text_size(px(14.5))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child(SharedString::from(title)),
                            ),
                    )
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text_secondary)
                            .child(SharedString::from(body)),
                    )
                    .child(
                        div()
                            .px(px(8.0))
                            .py(px(6.0))
                            .rounded(px(5.0))
                            .bg(theme.surface_2)
                            .font_family(theme.mono_font_family)
                            .text_size(px(11.5))
                            .text_color(theme.text_muted)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .text_ellipsis()
                            .child(SharedString::from(path_line)),
                    )
                    .child(div().pt(px(4.0)).child(buttons)),
            )
    }
}

pub fn default_registry_controller(dirs: Option<Dirs>) -> Option<VaultRegistryController> {
    let dirs = dirs.or_else(|| {
        let home = env::var_os("HOME")?;
        Some(Dirs::for_home(Path::new(&home)))
    })?;
    VaultRegistryController::load_default(dirs).ok()
}

impl Focusable for VaultPickerWindow {
    fn focus_handle(&self, _cx: &App) -> FocusHandle {
        self.focus_handle.clone()
    }
}

impl Render for VaultPickerWindow {
    fn render(&mut self, _window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = self.theme.clone();
        let now = now_epoch_secs();
        let esc_hover = theme.border;

        let titlebar = div()
            .w_full()
            .h(px(VAULT_PICKER_TITLEBAR_H))
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .pl(px(78.0))
            .pr(px(14.0))
            .bg(theme.chrome)
            .border_b_1()
            .border_color(theme.border)
            .window_control_area(WindowControlArea::Drag)
            .child(
                div()
                    .text_size(px(12.0))
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(theme.text_secondary)
                    .child(PICKER_HEADER),
            )
            .when(self.state.can_dismiss, |el| {
                el.child(
                    div()
                        .px(px(6.0))
                        .py(px(2.0))
                        .rounded(px(4.0))
                        .text_size(px(11.0))
                        .text_color(theme.text_muted)
                        .cursor_pointer()
                        .hover(move |s| s.bg(esc_hover))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|_, _, window, _| {
                                window.remove_window();
                            }),
                        )
                        .child("Esc"),
                )
            });

        let sheet = self
            .state
            .sheet
            .as_ref()
            .map(|sheet| self.render_sheet(sheet, cx));

        div()
            .relative()
            .size_full()
            .flex()
            .flex_col()
            .overflow_hidden()
            .bg(theme.bg)
            .font_family(theme.ui_font_family)
            .track_focus(&self.focus_handle)
            .on_action(cx.listener(Self::on_close_window))
            .on_key_down(cx.listener(Self::on_key_down))
            .child(titlebar)
            .child(
                div()
                    .flex_1()
                    .min_h_0()
                    .w_full()
                    .flex()
                    .flex_row()
                    .child(self.render_sidebar(now, cx))
                    .child(self.render_main_pane(cx)),
            )
            .children(sheet)
    }
}
