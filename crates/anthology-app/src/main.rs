use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use anthology_app::{EditorState, EditorView, Quit, bind_editor_keys, load_bundled_fonts};
use gpui::{
    App, Application, Bounds, Focusable, WindowBounds, WindowOptions, prelude::*, px, size,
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

fn load_initial_state() -> Result<EditorState, String> {
    if let Some(arg) = env::args_os().nth(1) {
        let path = PathBuf::from(arg);
        EditorState::open_file(&path)
            .map_err(|err| format!("failed to open {}: {err}", path.display()))
    } else {
        Ok(EditorState::from_text(SAMPLE_NOTE))
    }
}

fn main() -> ExitCode {
    let initial_state = match load_initial_state() {
        Ok(state) => state,
        Err(err) => {
            eprintln!("anthology-app: {err}");
            return ExitCode::FAILURE;
        }
    };

    Application::new().run(move |cx: &mut App| {
        load_bundled_fonts(cx.text_system());
        bind_editor_keys(cx);
        cx.on_action(|_: &Quit, cx| cx.quit());

        let bounds = Bounds::centered(None, size(px(900.0), px(680.0)), cx);
        let mut initial = Some(initial_state);
        let window = cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                ..Default::default()
            },
            |_, cx| {
                let state = initial
                    .take()
                    .unwrap_or_else(|| EditorState::from_text(SAMPLE_NOTE));
                cx.new(|cx| EditorView::new(state, cx))
            },
        );

        if let Ok(window) = window {
            let _ = window.update(cx, |view, window, cx| {
                window.focus(&view.focus_handle(cx));
                cx.activate(true);
            });
        }
    });

    ExitCode::SUCCESS
}
