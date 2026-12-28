use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anthology_app::launch::{start_from, window_title};
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::vault_picker::{VaultPaths, VaultRegistryController, vault_paths_for_id};
use anthology_app::versions::now_epoch_secs;
use anthology_app::{
    EditorState, VaultPickerWindow, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys, load_bundled_fonts, register_app_menus,
};
use anthology_vault::registry::Dirs;
use anthology_vault::registry::store::VaultId;
use gpui::{
    App, Application, Bounds, TitlebarOptions, WindowBounds, WindowOptions, point, prelude::*, px,
    size,
};

struct Startup {
    vault: Option<DiskVault>,
    vault_id: Option<VaultId>,
    vault_paths: Option<VaultPaths>,
    note: Option<EditorState>,
    notice: Option<String>,
    open_picker: bool,
    registry: Option<VaultRegistryController>,
}

fn default_dirs() -> Option<Dirs> {
    let home = env::var_os("HOME")?;
    Some(Dirs::for_home(Path::new(&home)))
}

fn startup(arg: Option<PathBuf>) -> Result<Startup, String> {
    let mut registry =
        default_dirs().and_then(|dirs| VaultRegistryController::load_default(dirs).ok());

    if let Some(arg) = arg {
        let started = start_from(&arg)?;
        let (vault_id, vault_paths) = match registry.as_mut() {
            Some(controller) => {
                match controller.open_folder(started.vault.root(), now_epoch_secs()) {
                    Ok(Ok((id, _, _))) => {
                        let paths = vault_paths_for_id(controller.dirs(), id);
                        (Some(id), Some(paths))
                    }
                    _ => (None, None),
                }
            }
            None => (None, None),
        };
        return Ok(Startup {
            vault: Some(started.vault),
            vault_id,
            vault_paths,
            note: started.note,
            notice: started.notice,
            open_picker: false,
            registry,
        });
    }

    if let Some(controller) = registry.as_mut()
        && let Ok(Some((id, path))) = controller.last_opened_live_vault()
        && let Ok(vault) = DiskVault::open(&path)
    {
        let paths = vault_paths_for_id(controller.dirs(), id);
        return Ok(Startup {
            vault: Some(vault),
            vault_id: Some(id),
            vault_paths: Some(paths),
            note: None,
            notice: None,
            open_picker: false,
            registry,
        });
    }

    Ok(Startup {
        vault: None,
        vault_id: None,
        vault_paths: None,
        note: None,
        notice: None,
        open_picker: true,
        registry,
    })
}

fn main() -> ExitCode {
    anthology_app::crash_log::install_panic_hook();
    let startup_state = match startup(env::args_os().nth(1).map(PathBuf::from)) {
        Ok(startup) => startup,
        Err(err) => {
            eprintln!("anthology-app: {err}");
            return ExitCode::FAILURE;
        }
    };

    Application::new()
        .with_assets(anthology_app::icons::IconAssets)
        .run(move |cx: &mut App| {
            load_bundled_fonts(cx.text_system());
            bind_editor_keys(cx);
            bind_workspace_keys(cx);
            bind_quit(cx);
            register_app_menus(cx);
            cx.on_window_closed(|cx| {
                if cx.windows().is_empty() {
                    cx.quit();
                }
            })
            .detach();

            if startup_state.open_picker {
                let _ = VaultPickerWindow::open_window_with_watcher(
                    startup_state.registry,
                    false,
                    true,
                    cx,
                );
                return;
            }

            let bounds = Bounds::centered(None, size(px(1100.0), px(720.0)), cx);
            let title = window_title(startup_state.vault.as_ref().map(DiskVault::name));
            let mut startup = Some(startup_state);
            let window = cx.open_window(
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
                    let Some(state) = startup.take() else {
                        return cx.new(|cx| WorkspaceView::new(None, None, None, window, cx));
                    };
                    let had_explicit_note = state.note.is_some();
                    let vault = state.vault.map(|v| Box::new(v) as Box<dyn VaultSource>);
                    cx.new(|cx| {
                        let mut view =
                            WorkspaceView::new(vault, state.note, state.notice, window, cx);
                        if let Some(id) = state.vault_id {
                            view.set_vault_id(id);
                        }
                        if let Some(registry) = state.registry {
                            view.set_vault_registry(registry);
                        }
                        if let Some(paths) = state.vault_paths {
                            if !had_explicit_note {
                                view.restore_session_file(&paths.session_path, window, cx);
                            }
                            view.set_session_path(paths.session_path);
                            let _ = view.init_snapshots(
                                &paths.external_repo_dir,
                                &paths.db_path,
                                Some(paths.stat_cache_path),
                            );
                            let _ = view.start_watcher(cx);
                        }
                        view
                    })
                },
            );

            if let Ok(window) = window {
                let _ = window.update(cx, |view, window, cx| {
                    view.focus_current(window, cx);
                    cx.activate(true);
                });
            }
        });

    ExitCode::SUCCESS
}
