use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anthology_app::vault::{DiskVault, VaultSource, resolve_launch};
use anthology_app::{
    EditorState, Quit, WorkspaceView, bind_editor_keys, bind_workspace_keys, load_bundled_fonts,
};
use gpui::{
    App, Application, Bounds, TitlebarOptions, WindowBounds, WindowOptions, point, prelude::*, px,
    size,
};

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
}

fn startup(arg: Option<PathBuf>) -> Result<Startup, String> {
    let Some(arg) = arg else {
        return Ok(Startup {
            vault: None,
            note: Some(EditorState::from_text(SAMPLE_NOTE)),
        });
    };
    let launch = resolve_launch(&arg).map_err(|err| err.to_string())?;
    let vault = DiskVault::open(&launch.vault).map_err(|err| err.to_string())?;
    let note = match launch.open {
        Some(rel) => {
            let path = vault.root().join(&rel);
            Some(open_note(&path)?)
        }
        None => None,
    };
    Ok(Startup {
        vault: Some(vault),
        note,
    })
}

fn open_note(path: &Path) -> Result<EditorState, String> {
    EditorState::open_file(path).map_err(|err| format!("failed to open {}: {err}", path.display()))
}

fn main() -> ExitCode {
    let Startup { vault, note } = match startup(env::args_os().nth(1).map(PathBuf::from)) {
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
        cx.on_action(|_: &Quit, cx| cx.quit());

        let bounds = Bounds::centered(None, size(px(1100.0), px(720.0)), cx);
        let title = vault.as_ref().map(|vault| vault.name().to_owned());
        let mut startup = Some((vault, note));
        let window = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                titlebar: Some(TitlebarOptions {
                    title: title.map(Into::into),
                    appears_transparent: true,
                    traffic_light_position: Some(point(px(14.0), px(13.0))),
                }),
                ..Default::default()
            },
            |window, cx| {
                let (vault, note) = startup.take().unwrap_or((None, None));
                let vault = vault.map(|vault| Box::new(vault) as Box<dyn VaultSource>);
                cx.new(|cx| WorkspaceView::new(vault, note, window, cx))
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
