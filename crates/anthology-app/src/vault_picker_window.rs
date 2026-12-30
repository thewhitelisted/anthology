use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anthology_vault::registry::Dirs;
use anthology_vault::registry::store::VaultId;
use gpui::{
    App, Bounds, Context, Div, FocusHandle, Focusable, FontWeight, IntoElement, KeyDownEvent,
    MouseButton, PathPromptOptions, ScrollHandle, SharedString, Subscription, TitlebarOptions,
    Window, WindowBounds, WindowControlArea, WindowHandle, WindowOptions, div, point, prelude::*,
    px, size,
};

use crate::a11y::{LABEL_REMOVE_MISSING_VAULT, a11y_tooltip};
use crate::icons::Icon;
use crate::launch::window_title;
use crate::theme::EditorTheme;
use crate::ui_chrome::render_keycap;
use crate::vault::{DiskVault, VaultSource};
use crate::vault_picker::{
    FolderPickOrigin, LocateAction, MISSING_LABEL, SHEET_W, VAULT_PICKER_MIN_H, VAULT_PICKER_MIN_W,
    VAULT_PICKER_TITLEBAR_H, VAULT_PICKER_WIN_H, VAULT_PICKER_WIN_W, VaultPickerState,
    VaultRegistryController, VaultSheet, format_last_opened, format_with_commas, shorten_home_path,
};
use crate::versions::now_epoch_secs;
use crate::workspace_view::{CloseActiveTab, WorkspaceView};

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
                window_min_size: Some(size(px(VAULT_PICKER_MIN_W), px(VAULT_PICKER_MIN_H))),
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
        let bounds = paths
            .as_ref()
            .and_then(|p| crate::session::Session::load(&p.session_path))
            .and_then(|s| s.window_bounds)
            .and_then(crate::session::SessionWindowBounds::validated)
            .map(|b| {
                Bounds::new(
                    point(px(b.x as f32), px(b.y as f32)),
                    size(px(b.width as f32), px(b.height as f32)),
                )
            })
            .unwrap_or_else(|| {
                Bounds::centered(
                    None,
                    size(
                        px(crate::session::WINDOW_DEFAULT_W as f32),
                        px(crate::session::WINDOW_DEFAULT_H as f32),
                    ),
                    cx,
                )
            });
        let start_watcher = self.start_watcher;
        let mut vault_opt = Some(disk_vault);
        let opened = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                window_min_size: Some(size(
                    px(crate::session::WINDOW_MIN_W as f32),
                    px(crate::session::WINDOW_MIN_H as f32),
                )),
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
                    view.load_default_settings(window, cx);
                    view.set_vault_id(id);
                    if let Some(dirs) = dirs.clone()
                        && let Ok(controller) = VaultRegistryController::load_default(dirs)
                    {
                        view.set_vault_registry(controller);
                    }
                    if let Some(paths) = paths.clone() {
                        view.restore_session_file(&paths.session_path, window, cx);
                        view.open_first_vault_note_if_empty(window, cx);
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

        if let Some(sheet) = self.state.sheet.clone() {
            if key == "escape" {
                self.state.sheet = None;
                cx.stop_propagation();
                cx.notify();
            } else if key == "enter" {
                match sheet {
                    VaultSheet::ConfirmRemoveMissing { .. } | VaultSheet::LowOverlap { .. } => {
                        self.dismiss_sheet(cx);
                    }
                    VaultSheet::Refusal { origin, .. } => {
                        self.dismiss_sheet(cx);
                        self.prompt_for_vault_folder(origin, window, cx);
                    }
                    VaultSheet::AlreadyRegistered { .. } => {
                        self.resolve_already_registered_open(window, cx);
                    }
                }
                cx.stop_propagation();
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

    fn render_content(&self, now: i64, cx: &mut Context<Self>) -> Div {
        let theme = self.theme.clone();
        let hover_bg = theme.hover;
        let hover_danger_bg = theme.danger_soft;
        let hover_danger_text = theme.danger;

        let mut body = div()
            .id("vault-picker-body")
            .flex_1()
            .min_h_0()
            .w_full()
            .overflow_y_scroll()
            .track_scroll(&self.sidebar_scroll)
            .px(px(32.0))
            .py(px(28.0))
            .flex()
            .flex_col()
            .gap(px(20.0))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_end()
                    .gap(px(12.0))
                    .child(
                        div()
                            .font_family(theme.body_font_family)
                            .text_size(px(24.0))
                            .font_weight(FontWeight::BOLD)
                            .text_color(theme.text)
                            .child("Open a vault"),
                    )
                    .child(
                        div()
                            .pb(px(3.0))
                            .text_size(px(13.0))
                            .text_color(theme.text_muted)
                            .child("One vault per window"),
                    ),
            )
            .when_some(self.state.error.clone(), |el, error| {
                el.child(
                    div()
                        .px(px(12.0))
                        .py(px(8.0))
                        .rounded(px(6.0))
                        .bg(theme.danger_soft)
                        .border_1()
                        .border_color(theme.danger_line)
                        .text_size(px(12.5))
                        .text_color(theme.danger)
                        .child(SharedString::from(error)),
                )
            });

        if self.state.recent.is_empty() && self.state.missing.is_empty() {
            body = body.child(
                div()
                    .flex()
                    .flex_col()
                    .items_center()
                    .justify_center()
                    .gap(px(8.0))
                    .py(px(48.0))
                    .px(px(24.0))
                    .rounded(px(10.0))
                    .bg(theme.surface_2)
                    .border_1()
                    .border_color(theme.border)
                    .child(Icon::Folder.render(24.0, theme.text_muted))
                    .child(
                        div()
                            .text_size(px(15.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(theme.text)
                            .child("No vaults yet"),
                    )
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text_muted)
                            .child(
                                "Create a new vault or open an existing folder of Markdown files.",
                            ),
                    ),
            );
        } else {
            if !self.state.recent.is_empty() {
                let mut recent_list = div().flex().flex_col().gap(px(2.0)).w_full().child(
                    div()
                        .px(px(10.0))
                        .pb(px(4.0))
                        .text_size(px(12.0))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child("Recent"),
                );

                for (index, item) in self.state.recent.iter().enumerate() {
                    let selected = index == self.state.selected_recent;
                    let vault_id = item.id;
                    let vault_path = item.path.clone();
                    let notes_label = if item.note_count == 1 {
                        "1 note".to_owned()
                    } else {
                        format!("{} notes", format_with_commas(item.note_count))
                    };
                    let status_suffix = if self.is_vault_open_in_workspace(item.id, cx) {
                        "open in another window".to_owned()
                    } else {
                        format_last_opened(item.last_opened, now)
                    };
                    let meta_line = format!("{notes_label} \u{00B7} {status_suffix}");
                    let display_path = shorten_home_path(&item.path);

                    recent_list = recent_list.child(
                        div()
                            .id(("recent-vault-row", index))
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(16.0))
                            .w_full()
                            .px(px(12.0))
                            .py(px(10.0))
                            .rounded(px(8.0))
                            .cursor_pointer()
                            .when(selected, |el| el.bg(theme.accent_soft))
                            .when(!selected, |el| el.hover(move |s| s.bg(hover_bg)))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(
                                    move |this, event: &gpui::MouseDownEvent, window, cx| {
                                        this.state.select_recent(index);
                                        if event.click_count >= 2 {
                                            this.open_vault_by_id(
                                                vault_id,
                                                &vault_path,
                                                window,
                                                cx,
                                            );
                                        } else {
                                            cx.notify();
                                        }
                                    },
                                ),
                            )
                            .child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(12.0))
                                    .min_w_0()
                                    .flex_1()
                                    .child(Icon::Folder.render(16.0, theme.text_muted))
                                    .child(
                                        div()
                                            .flex()
                                            .flex_col()
                                            .gap(px(1.0))
                                            .min_w_0()
                                            .flex_1()
                                            .child(
                                                div()
                                                    .text_size(px(14.0))
                                                    .font_weight(FontWeight::MEDIUM)
                                                    .text_color(theme.text)
                                                    .overflow_hidden()
                                                    .whitespace_nowrap()
                                                    .text_ellipsis()
                                                    .child(SharedString::from(item.name.clone())),
                                            )
                                            .child(
                                                div()
                                                    .text_size(px(12.0))
                                                    .text_color(theme.text_muted)
                                                    .overflow_hidden()
                                                    .whitespace_nowrap()
                                                    .text_ellipsis()
                                                    .child(SharedString::from(display_path)),
                                            ),
                                    ),
                            )
                            .child(
                                div()
                                    .flex_none()
                                    .text_size(px(12.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(meta_line)),
                            ),
                    );
                }
                body = body.child(recent_list);
            }

            if !self.state.missing.is_empty() {
                let mut missing_list = div().flex().flex_col().gap(px(4.0)).w_full().child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .px(px(10.0))
                        .pb(px(4.0))
                        .child(
                            div()
                                .text_size(px(12.0))
                                .font_weight(FontWeight::SEMIBOLD)
                                .text_color(theme.warning)
                                .child("Missing vaults"),
                        )
                        .child(
                            div()
                                .text_size(px(12.0))
                                .text_color(theme.text_muted)
                                .child(SharedString::from(self.state.missing.len().to_string())),
                        ),
                );

                for (missing_idx, item) in self.state.missing.iter().enumerate() {
                    let missing_id = item.id;
                    let display_path = shorten_home_path(&item.last_path);
                    let subtitle = format!("{display_path} \u{00B7} {MISSING_LABEL}");

                    missing_list = missing_list.child(
                        div()
                            .id(("missing-vault-row", missing_idx))
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(12.0))
                            .w_full()
                            .px(px(12.0))
                            .py(px(10.0))
                            .rounded(px(8.0))
                            .child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(12.0))
                                    .min_w_0()
                                    .flex_1()
                                    .child(Icon::AlertTriangle.render(16.0, theme.warning))
                                    .child(
                                        div()
                                            .flex()
                                            .flex_col()
                                            .gap(px(1.0))
                                            .min_w_0()
                                            .flex_1()
                                            .child(
                                                div()
                                                    .text_size(px(14.0))
                                                    .font_weight(FontWeight::MEDIUM)
                                                    .text_color(theme.text_secondary)
                                                    .overflow_hidden()
                                                    .whitespace_nowrap()
                                                    .text_ellipsis()
                                                    .child(SharedString::from(item.name.clone())),
                                            )
                                            .child(
                                                div()
                                                    .text_size(px(12.0))
                                                    .text_color(theme.text_muted)
                                                    .overflow_hidden()
                                                    .whitespace_nowrap()
                                                    .text_ellipsis()
                                                    .child(SharedString::from(subtitle)),
                                            ),
                                    ),
                            )
                            .child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(8.0))
                                    .flex_none()
                                    .child(
                                        div()
                                            .id(("missing-vault-locate", missing_idx))
                                            .h(px(26.0))
                                            .px(px(12.0))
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
                                            .hover(move |s| s.bg(hover_bg))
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
                                            .w(px(26.0))
                                            .h(px(26.0))
                                            .flex()
                                            .items_center()
                                            .justify_center()
                                            .rounded(px(6.0))
                                            .cursor_pointer()
                                            .hover(move |s| {
                                                s.bg(hover_danger_bg).text_color(hover_danger_text)
                                            })
                                            .tooltip(a11y_tooltip(
                                                LABEL_REMOVE_MISSING_VAULT,
                                                theme.clone(),
                                            ))
                                            .on_mouse_down(
                                                MouseButton::Left,
                                                cx.listener(move |this, _, _, cx| {
                                                    this.request_remove_missing_vault(
                                                        missing_id, cx,
                                                    );
                                                }),
                                            )
                                            .child(Icon::Close.render(13.0, theme.text_muted)),
                                    ),
                            ),
                    );
                }
                body = body.child(missing_list);
            }
        }

        let selected = self.state.selected_vault().cloned();
        let primary_open_label = self.state.primary_open_label();

        let mut keybind_hints = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(10.0))
            .min_w_0()
            .overflow_hidden();
        for (key, action) in [
            ("\u{2191}\u{2193}", "select"),
            ("\u{21A9}", "open"),
            ("\u{2318}\u{21A9}", "new window"),
        ] {
            keybind_hints = keybind_hints.child(
                div()
                    .flex()
                    .flex_row()
                    .flex_none()
                    .items_center()
                    .gap(px(4.0))
                    .child(render_keycap(key, &theme))
                    .child(
                        div()
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .whitespace_nowrap()
                            .child(action),
                    ),
            );
        }

        let bottom_bar = div()
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(12.0))
            .w_full()
            .h(px(52.0))
            .flex_none()
            .px(px(20.0))
            .bg(theme.surface_2)
            .border_t_1()
            .border_color(theme.border)
            .child(keybind_hints)
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .flex_shrink_0()
                    .child(
                        div()
                            .id("vault-picker-new")
                            .h(px(30.0))
                            .px(px(12.0))
                            .flex()
                            .flex_shrink_0()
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
                            .hover(move |s| s.bg(hover_bg))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(|this, _, window, cx| {
                                    this.prompt_for_vault_folder(
                                        FolderPickOrigin::NewVault,
                                        window,
                                        cx,
                                    );
                                }),
                            )
                            .child("New vault\u{2026}"),
                    )
                    .child(
                        div()
                            .id("vault-picker-open-folder")
                            .h(px(30.0))
                            .px(px(12.0))
                            .flex()
                            .flex_shrink_0()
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
                            .hover(move |s| s.bg(hover_bg))
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(|this, _, window, cx| {
                                    this.prompt_for_vault_folder(
                                        FolderPickOrigin::OpenFolder,
                                        window,
                                        cx,
                                    );
                                }),
                            )
                            .child("Open folder\u{2026}"),
                    )
                    .when_some(selected, |el, item| {
                        let vault_id = item.id;
                        let vault_path = item.path.clone();
                        el.child(
                            div()
                                .id("vault-picker-open-primary")
                                .h(px(30.0))
                                .max_w(px(170.0))
                                .px(px(14.0))
                                .flex()
                                .items_center()
                                .justify_center()
                                .overflow_hidden()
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
                                        this.open_vault_by_id(vault_id, &vault_path, window, cx);
                                    }),
                                )
                                .child(
                                    div()
                                        .min_w_0()
                                        .overflow_hidden()
                                        .whitespace_nowrap()
                                        .text_ellipsis()
                                        .child(SharedString::from(primary_open_label)),
                                ),
                        )
                    }),
            );

        div()
            .flex_1()
            .min_h_0()
            .w_full()
            .flex()
            .flex_col()
            .bg(theme.bg)
            .child(body)
            .child(bottom_bar)
    }

    fn render_sheet(&self, sheet: &VaultSheet, cx: &mut Context<Self>) -> Div {
        let theme = self.theme.clone();
        let title = sheet.title();
        let body = sheet.body();
        let path_line = shorten_home_path(sheet.folder_path());
        let secondary_hover = theme.surface_2;
        let danger_hover = theme.danger_soft;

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
                        .px(px(14.0))
                        .h(px(30.0))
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
                        .px(px(14.0))
                        .h(px(30.0))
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
                            .px(px(14.0))
                            .h(px(30.0))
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
                            .px(px(14.0))
                            .h(px(30.0))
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
                        .px(px(14.0))
                        .h(px(30.0))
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
                        .px(px(14.0))
                        .h(px(30.0))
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

        let sheet_icon = match sheet {
            VaultSheet::ConfirmRemoveMissing { .. } => {
                Icon::AlertTriangle.render(22.0, theme.danger)
            }
            VaultSheet::LowOverlap { .. } => Icon::AlertTriangle.render(22.0, theme.warning),
            VaultSheet::AlreadyRegistered { .. } => Icon::Folder.render(22.0, theme.text_muted),
            VaultSheet::Refusal { .. } => Icon::AlertTriangle.render(22.0, theme.text_secondary),
        };

        div()
            .absolute()
            .inset_0()
            .occlude()
            .flex()
            .items_center()
            .justify_center()
            .bg(theme.scrim)
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, _, cx| {
                    this.dismiss_sheet(cx);
                }),
            )
            .child(
                div()
                    .flex()
                    .flex_col()
                    .w(px(SHEET_W))
                    .p(px(20.0))
                    .gap(px(12.0))
                    .rounded(px(10.0))
                    .bg(theme.surface)
                    .shadow(theme.popover_shadows())
                    .font_family(theme.ui_font_family)
                    .on_mouse_down(MouseButton::Left, |_, _, cx| {
                        cx.stop_propagation();
                    })
                    .child(sheet_icon)
                    .child(
                        div()
                            .text_size(px(15.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(theme.text)
                            .child(SharedString::from(title)),
                    )
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text_secondary)
                            .child(SharedString::from(body)),
                    )
                    .child(
                        div()
                            .px(px(10.0))
                            .py(px(8.0))
                            .rounded(px(6.0))
                            .bg(theme.surface_2)
                            .font_family(theme.mono_font_family)
                            .text_size(px(12.0))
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
            .justify_end()
            .pl(px(78.0))
            .pr(px(14.0))
            .bg(theme.chrome)
            .border_b_1()
            .border_color(theme.border)
            .window_control_area(WindowControlArea::Drag)
            .when(self.state.can_dismiss, |el| {
                el.child(
                    div()
                        .id("vault-picker-dismiss")
                        .px(px(6.0))
                        .py(px(2.0))
                        .rounded(px(4.0))
                        .text_size(px(11.0))
                        .text_color(theme.text_muted)
                        .cursor_pointer()
                        .hover(move |s| s.bg(esc_hover))
                        .tooltip(a11y_tooltip("Close (Esc)", theme.clone()))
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
            .child(self.render_content(now, cx))
            .children(sheet)
    }
}
