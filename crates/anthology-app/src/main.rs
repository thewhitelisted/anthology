use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anthology_app::launch::{start_from, window_title};
use anthology_app::session::SESSION_FILE_NAME;
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    EditorState, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
    load_bundled_fonts,
};
use anthology_vault::registry::Dirs;
use gpui::{
    App, Application, Bounds, TitlebarOptions, WindowBounds, WindowOptions, point, prelude::*, px,
    size,
};

struct VaultPaths {
    session_path: PathBuf,
    external_repo_dir: PathBuf,
    db_path: PathBuf,
    stat_cache_path: PathBuf,
}

fn default_vault_paths(vault_root: &Path) -> Option<VaultPaths> {
    let home = env::var_os("HOME")?;
    let dirs = Dirs::for_home(Path::new(&home));
    let mut hash: u64 = 0xcbf29ce484222325;
    for byte in vault_root.as_os_str().as_encoded_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    let id = format!("{hash:016x}");
    let support_dir = dirs.app_support.join("vaults").join(&id);
    let cache_dir = dirs.caches.join(&id);
    Some(VaultPaths {
        session_path: support_dir.join(SESSION_FILE_NAME),
        external_repo_dir: support_dir.join("repo.git"),
        db_path: cache_dir.join("index.db"),
        stat_cache_path: cache_dir.join("stat_cache.json"),
    })
}

const SAMPLE_NOTE: &str = "\
---
tags: [anthology, prototype]
aliases: [GPUI Prototype]
---
# Anthology Live Preview Prototype

Move the cursor into `inline code`, [a markdown link](notes/target.md), or $E = mc^2$ to reveal raw syntax.

- [ ] Review soft-wrapped text shaping and mouse hit-testing @due(2026-12-15) !high #m3
- [x] Verify LayoutQuery adapter with anthology-vim check_layout

$$
\\int_0^1 x^2 \\, dx = \\frac{1}{3}
$$

> Press Cmd-Shift-B to toggle Bar vs Block caret reveal, Cmd-Z / Cmd-Shift-Z to undo/redo, and Cmd-S to save.
";

struct Startup {
    vault: Option<DiskVault>,
    note: Option<EditorState>,
    notice: Option<String>,
}

fn startup(arg: Option<PathBuf>) -> Result<Startup, String> {
    let Some(arg) = arg else {
        return Ok(Startup {
            vault: None,
            note: Some(EditorState::from_text(SAMPLE_NOTE)),
            notice: None,
        });
    };
    let started = start_from(&arg)?;
    Ok(Startup {
        vault: Some(started.vault),
        note: started.note,
        notice: started.notice,
    })
}

fn main() -> ExitCode {
    let Startup {
        vault,
        note,
        notice,
    } = match startup(env::args_os().nth(1).map(PathBuf::from)) {
        Ok(startup) => startup,
        Err(err) => {
            eprintln!("anthology-app: {err}");
            return ExitCode::FAILURE;
        }
    };

    Application::new().run(move |cx: &mut App| {
        load_bundled_fonts(cx.text_system());
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
        cx.on_window_closed(|cx| {
            if cx.windows().is_empty() {
                cx.quit();
            }
        })
        .detach();

        let bounds = Bounds::centered(None, size(px(1100.0), px(720.0)), cx);
        let title = window_title(vault.as_ref().map(DiskVault::name));
        let mut startup = Some((vault, note, notice));
        let window = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                titlebar: Some(TitlebarOptions {
                    title: Some(title.into()),
                    appears_transparent: true,
                    traffic_light_position: Some(point(px(14.0), px(13.0))),
                }),
                ..Default::default()
            },
            |window, cx| {
                let (vault, note, notice) = startup.take().unwrap_or((None, None, None));
                let had_explicit_note = note.is_some();
                let vault_paths = vault.as_ref().and_then(|v| default_vault_paths(v.root()));
                let vault = vault.map(|vault| Box::new(vault) as Box<dyn VaultSource>);
                cx.new(|cx| {
                    let mut view = WorkspaceView::new(vault, note, notice, window, cx);
                    if let Some(paths) = vault_paths {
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
