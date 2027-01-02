use std::sync::Arc;

use anthology_app::{
    EditorState, EditorTheme, EditorView, GpuiTextShaper, MathRenderCache, NoteView, SnippetStack,
    SnippetTabOutcome, VimHost, bind_editor_keys,
};
use anthology_layout::{BoxKind, CaretShape, LayoutConfig, MonospaceShaper, RunKind, RunStyle};
use anthology_vim::{Input, Key, KeyCode, Modifiers};
use gpui::{AppContext, TestAppContext, VisualContext, VisualTestContext, px, rgb, size};
use jiff::civil::Date;

fn key(code: KeyCode) -> Input {
    Input::Key(Key::new(code, Modifiers::NONE).expect("valid key"))
}

fn shift_key(code: KeyCode) -> Input {
    Input::Key(
        Key::new(
            code,
            Modifiers {
                ctrl: false,
                alt: false,
                shift: true,
            },
        )
        .expect("valid shift key"),
    )
}

#[test]
fn math_render_cache_tracks_hits_misses_and_color_or_size_keys() {
    let cache = MathRenderCache::new();
    let dark = rgb(0x1D1C1A).into();
    let light = rgb(0xE8E6E1).into();

    let first = cache
        .render(r"\frac{1}{2}", false, 17.0, dark)
        .expect("valid");
    assert_eq!(cache.stats().misses, 1);
    assert_eq!(cache.stats().hits, 0);

    let second = cache
        .render(r"\frac{1}{2}", false, 17.0, dark)
        .expect("cached");
    assert!(Arc::ptr_eq(&first, &second));
    assert_eq!(cache.stats().misses, 1);
    assert_eq!(cache.stats().hits, 1);

    let _display = cache
        .render(r"\frac{1}{2}", true, 17.0, dark)
        .expect("display");
    assert_eq!(cache.stats().misses, 2);

    let _recolored = cache
        .render(r"\frac{1}{2}", false, 17.0, light)
        .expect("color");
    assert_eq!(cache.stats().misses, 3);

    let _resized = cache
        .render(r"\frac{1}{2}", false, 20.0, dark)
        .expect("size");
    assert_eq!(cache.stats().misses, 4);

    let err1 = cache
        .render(r"\nope", false, 17.0, dark)
        .expect_err("invalid");
    let err2 = cache
        .render(r"\nope", false, 17.0, dark)
        .expect_err("cached invalid");
    assert_eq!(err1, err2);
    assert_eq!(cache.stats().hits, 2);
}

#[test]
fn math_snippets_expand_mk_dm_sr_frac_with_tab_and_shift_tab_stops() {
    let mut state = EditorState::from_text("mk");
    state.set_caret(2);
    let mut stack = SnippetStack::new();

    let outcome = stack.try_tab(&mut state);
    assert!(matches!(
        outcome,
        SnippetTabOutcome::Expanded { new_caret: 1, .. }
    ));
    assert_eq!(state.text(), "$$");
    assert_eq!(state.selection().head, 1);
    assert!(stack.is_active());

    let applied = state.replace_range_with_edits(1..1, "x").expect("insert x");
    stack.on_edited(&applied);
    assert_eq!(state.text(), "$x$");

    let applied = state
        .replace_range_with_edits(2..2, "sr")
        .expect("insert sr");
    stack.on_edited(&applied);
    let sr_out = stack.try_tab(&mut state);
    assert!(matches!(sr_out, SnippetTabOutcome::Expanded { .. }));
    assert_eq!(state.text(), "$x^2$");
    assert_eq!(state.selection().head, 4);

    let applied = state
        .replace_range_with_edits(4..4, "+//")
        .expect("insert +//");
    stack.on_edited(&applied);
    let frac_out = stack.try_tab(&mut state);
    assert!(matches!(frac_out, SnippetTabOutcome::Expanded { .. }));
    assert_eq!(state.text(), "$x^2+\\frac{}{}$");
    assert_eq!(stack.depth(), 2);

    let applied = state
        .replace_range_with_edits(state.selection().head..state.selection().head, "a")
        .expect("num");
    stack.on_edited(&applied);
    let jump_den = stack.try_tab(&mut state);
    assert!(matches!(jump_den, SnippetTabOutcome::Jumped { .. }));
    let applied = state
        .replace_range_with_edits(state.selection().head..state.selection().head, "b")
        .expect("den");
    stack.on_edited(&applied);
    assert_eq!(state.text(), "$x^2+\\frac{a}{b}$");

    let back = stack.try_shift_tab(&mut state);
    assert!(back.is_some());
    assert_eq!(
        state
            .content()
            .expect("c")
            .slice(back.expect("b") - 1..back.expect("b"))
            .ok()
            .as_deref(),
        Some("a")
    );

    let forward_den = stack.try_tab(&mut state);
    assert!(matches!(forward_den, SnippetTabOutcome::Jumped { .. }));
    let exit_frac = stack.try_tab(&mut state);
    assert!(matches!(exit_frac, SnippetTabOutcome::Jumped { .. }));
    assert_eq!(stack.depth(), 1);

    let exit_mk = stack.try_tab(&mut state);
    assert!(matches!(exit_mk, SnippetTabOutcome::Jumped { .. }));
    assert!(!stack.is_active());
    assert_eq!(state.selection().head, state.text().len());

    let mut dm_state = EditorState::from_text("dm");
    dm_state.set_caret(2);
    let mut dm_stack = SnippetStack::new();
    let dm_out = dm_stack.try_tab(&mut dm_state);
    assert!(matches!(
        dm_out,
        SnippetTabOutcome::Expanded { new_caret: 3, .. }
    ));
    assert_eq!(dm_state.text(), "$$\n\n$$");
    assert!(dm_stack.is_active());
    let dm_exit = dm_stack.try_tab(&mut dm_state);
    assert!(matches!(
        dm_exit,
        SnippetTabOutcome::Jumped { new_caret: 6 }
    ));
    assert!(!dm_stack.is_active());
}

#[test]
fn math_snippet_boundaries_and_context_guards_match_spec() {
    let mut word_mid = EditorState::from_text("foomk");
    word_mid.set_caret(5);
    let mut stack = SnippetStack::new();
    assert_eq!(stack.try_tab(&mut word_mid), SnippetTabOutcome::NotHandled);
    assert_eq!(word_mid.text(), "foomk");

    let mut in_code = EditorState::from_text("```\nmk\n```");
    in_code.set_caret(6);
    assert_eq!(stack.try_tab(&mut in_code), SnippetTabOutcome::NotHandled);

    let mut in_inline_code = EditorState::from_text("`mk`");
    in_inline_code.set_caret(3);
    assert_eq!(
        stack.try_tab(&mut in_inline_code),
        SnippetTabOutcome::NotHandled
    );

    let mut in_frontmatter = EditorState::from_text("---\ntitle: mk\n---\n");
    in_frontmatter.set_caret(13);
    assert_eq!(
        stack.try_tab(&mut in_frontmatter),
        SnippetTabOutcome::NotHandled
    );

    let mut in_cmd = EditorState::from_text("$\\cosr$");
    in_cmd.set_caret(6);
    assert_eq!(stack.try_tab(&mut in_cmd), SnippetTabOutcome::NotHandled);
    assert_eq!(in_cmd.text(), "$\\cosr$");

    let mut after_linebreak = EditorState::from_text("$\\\\sr$");
    after_linebreak.set_caret(5);
    assert!(matches!(
        stack.try_tab(&mut after_linebreak),
        SnippetTabOutcome::Expanded { .. }
    ));
    assert_eq!(after_linebreak.text(), "$\\\\^2$");

    let mut undo_state = EditorState::from_text("mk");
    undo_state.set_caret(2);
    assert!(matches!(
        stack.try_tab(&mut undo_state),
        SnippetTabOutcome::Expanded { .. }
    ));
    assert_eq!(undo_state.text(), "$$");
    assert!(undo_state.undo());
    assert_eq!(undo_state.text(), "mk");
}

#[test]
fn vim_insert_math_snippets_support_shift_tab_esc_and_dot_repeat() {
    let mut state = EditorState::from_text(" ");
    state.set_caret(0);
    let mut vim = VimHost::new();
    vim.set_enabled(true, &mut state);
    let shaper = MonospaceShaper::default();
    let cfg = LayoutConfig::default();

    let step = |vim: &mut VimHost, state: &mut EditorState, input: Input| {
        let layout = state.build_layout(&shaper, cfg).expect("layout");
        vim.step(input, state, &layout, &[])
    };

    step(&mut vim, &mut state, key(KeyCode::Char('i')));
    step(&mut vim, &mut state, Input::Text("mk".to_owned()));
    let r = step(&mut vim, &mut state, key(KeyCode::Tab));
    assert!(r.mutated);
    assert_eq!(state.text(), "$$ ");
    assert!(vim.snippet_session_active());

    step(&mut vim, &mut state, Input::Text("x".to_owned()));
    step(&mut vim, &mut state, Input::Text("sr".to_owned()));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    assert_eq!(state.text(), "$x^2$ ");

    step(&mut vim, &mut state, key(KeyCode::Tab));
    assert!(!vim.snippet_session_active());
    assert_eq!(state.selection().head, 5);

    step(&mut vim, &mut state, key(KeyCode::Esc));
    assert!(!vim.snippet_session_active());

    state.set_caret(state.text().len());
    let dot = step(&mut vim, &mut state, key(KeyCode::Char('.')));
    assert!(dot.mutated);
    assert_eq!(state.text(), "$x^2$ $x^2$");

    step(&mut vim, &mut state, key(KeyCode::Char('a')));
    step(&mut vim, &mut state, Input::Text(" mk".to_owned()));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    step(&mut vim, &mut state, Input::Text("//".to_owned()));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    let prev = state.selection().head;
    step(&mut vim, &mut state, shift_key(KeyCode::Tab));
    assert!(state.selection().head < prev);
    step(&mut vim, &mut state, key(KeyCode::Esc));
    assert!(!vim.snippet_session_active());
}

#[gpui::test]
fn gpui_editor_renders_math_with_cache_hits_and_post_exit_errors(cx: &mut TestAppContext) {
    cx.update(bind_editor_keys);
    let src = "Inline $x^2$ and broken $\\nope$\n\n$$\n\\frac{a}{b}\n$$";
    let (editor, cx): (gpui::Entity<EditorView>, &mut VisualTestContext) = cx
        .add_window_view(|_, cx| EditorView::new(NoteView::open(EditorState::from_text(src)), cx));

    let handle = cx.window_handle();
    cx.simulate_window_resize(handle, size(px(720.0), px(480.0)));
    cx.run_until_parked();

    let stats_first = editor.read_with(cx, |view, _| view.math_cache().stats());
    assert!(stats_first.misses >= 3);

    editor.update(cx, |view, cx| {
        view.state().set_caret(1);
        cx.notify();
    });
    cx.run_until_parked();
    let stats_second = editor.read_with(cx, |view, _| view.math_cache().stats());
    assert!(stats_second.hits > stats_first.hits);
    assert_eq!(stats_second.misses, stats_first.misses);

    let shaper_cache = Arc::new(MathRenderCache::new());
    let theme = EditorTheme::default();
    let today = Date::constant(2026, 12, 25);
    let (outside_errors, inside_errors, outside_has_box, inside_revealed) = cx
        .update_window(cx.window_handle(), |_, window, _| {
            let shaper = GpuiTextShaper::with_math_cache(
                window.text_system().clone(),
                theme.clone(),
                today,
                shaper_cache.clone(),
            );
            let mut state = EditorState::from_text(src);
            state.set_caret(0);
            let outside = state
                .build_layout(&shaper, LayoutConfig::default())
                .expect("outside layout");
            let outside_has_box = outside.lines()[0]
                .runs
                .iter()
                .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::InlineMath { .. })));

            let broken_inner = src.find("\\nope").expect("broken") + 2;
            state.set_caret(broken_inner);
            state.set_caret_shape(CaretShape::Bar);
            let inside = state
                .build_layout(&shaper, LayoutConfig::default())
                .expect("inside layout");
            let inside_revealed = inside.lines()[0]
                .runs
                .iter()
                .any(|r| r.kind == RunKind::Text(RunStyle::MathSource))
                && !inside.lines()[0]
                    .runs
                    .iter()
                    .any(|r| r.kind == RunKind::Text(RunStyle::MathError));

            (
                outside.math_errors().len(),
                inside.math_errors().len(),
                outside_has_box,
                inside_revealed,
            )
        })
        .expect("window update");

    assert_eq!(outside_errors, 1);
    assert_eq!(inside_errors, 0);
    assert!(outside_has_box);
    assert!(inside_revealed);
}

#[test]
fn vim_pending_find_and_replace_dot_are_not_hijacked_after_snippet_insert() {
    let mut state = EditorState::from_text(" a.b");
    state.set_caret(0);
    let mut vim = VimHost::new();
    vim.set_enabled(true, &mut state);
    let shaper = MonospaceShaper::default();
    let cfg = LayoutConfig::default();

    let step = |vim: &mut VimHost, state: &mut EditorState, input: Input| {
        let layout = state.build_layout(&shaper, cfg).expect("layout");
        vim.step(input, state, &layout, &[])
    };

    step(&mut vim, &mut state, key(KeyCode::Char('i')));
    step(&mut vim, &mut state, Input::Text("mk".to_owned()));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    step(&mut vim, &mut state, Input::Text("x".to_owned()));
    step(&mut vim, &mut state, key(KeyCode::Tab));
    step(&mut vim, &mut state, key(KeyCode::Esc));
    assert_eq!(state.text(), "$x$ a.b");

    step(&mut vim, &mut state, key(KeyCode::Char('f')));
    step(&mut vim, &mut state, key(KeyCode::Char('.')));
    let dot_pos = state.text().find('.').expect("dot");
    assert_eq!(state.selection().head, dot_pos);
    assert_eq!(state.text(), "$x$ a.b");

    step(&mut vim, &mut state, key(KeyCode::Char('l')));
    step(&mut vim, &mut state, key(KeyCode::Char('r')));
    step(&mut vim, &mut state, key(KeyCode::Char('.')));
    assert_eq!(state.text(), "$x$ a..");
}

#[gpui::test]
fn gpui_non_vim_escape_dismisses_snippet_and_paste_cut_keep_stops_aligned(cx: &mut TestAppContext) {
    cx.update(bind_editor_keys);
    let (editor, cx): (gpui::Entity<EditorView>, &mut VisualTestContext) = cx
        .add_window_view(|_, cx| EditorView::new(NoteView::open(EditorState::from_text("mk")), cx));
    let handle = cx.window_handle();
    cx.simulate_window_resize(handle, size(px(720.0), px(480.0)));
    cx.update_window(handle, |_, window, cx| {
        editor.update(cx, |view, cx| {
            view.set_vim_enabled(false, cx);
            view.state().set_caret(2);
            window.focus(&gpui::Focusable::focus_handle(view, cx));
        });
    })
    .expect("setup");
    cx.run_until_parked();

    cx.simulate_keystrokes("tab");
    cx.run_until_parked();
    assert!(editor.read_with(cx, |view, _| view.snippet_session_active()));
    assert_eq!(editor.update(cx, |view, _| view.state().text()), "$$");

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(!editor.read_with(cx, |view, _| view.snippet_session_active()));

    editor.update(cx, |view, cx| {
        let len = view.state().text().len();
        view.state().replace_range_with_edits(0..len, "mk");
        view.state().set_caret(2);
        cx.notify();
    });
    cx.run_until_parked();

    cx.simulate_keystrokes("tab");
    cx.run_until_parked();
    assert!(editor.read_with(cx, |view, _| view.snippet_session_active()));

    cx.write_to_clipboard(gpui::ClipboardItem::new_string("alpha+beta".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();
    assert_eq!(
        editor.update(cx, |view, _| view.state().text()),
        "$alpha+beta$"
    );
    assert!(editor.read_with(cx, |view, _| view.snippet_session_active()));

    editor.update(cx, |view, cx| {
        view.state().set_selection(6, 11);
        cx.notify();
    });
    cx.simulate_keystrokes("cmd-x");
    cx.run_until_parked();
    assert_eq!(editor.update(cx, |view, _| view.state().text()), "$alpha$");
    assert!(editor.read_with(cx, |view, _| view.snippet_session_active()));

    cx.simulate_keystrokes("tab");
    cx.run_until_parked();
    assert!(!editor.read_with(cx, |view, _| view.snippet_session_active()));
    assert_eq!(
        editor.update(cx, |view, _| view.state().selection().head),
        7
    );
}

#[gpui::test]
fn maths_in_a_sentence_has_no_padding_of_its_own(cx: &mut TestAppContext) {
    let cx = cx.add_empty_window();
    cx.update(|window, _| {
        let cache = Arc::new(MathRenderCache::new());
        let theme = EditorTheme::default();
        let shaper = GpuiTextShaper::with_math_cache(
            window.text_system().clone(),
            theme.clone(),
            Date::constant(2026, 12, 25),
            cache.clone(),
        );
        for (src, display) in [("Let $A$, be", false), ("Let $$A$$, be", true)] {
            let state = EditorState::from_text(src);
            let layout = state
                .build_layout(&shaper, LayoutConfig::default())
                .expect("layout");
            let run = layout.lines()[0]
                .runs
                .iter()
                .find(|run| matches!(run.kind, RunKind::InlineBox(_)))
                .expect("a formula");
            let rendered = cache
                .render("A", display, shaper.math_font_size(display), theme.text)
                .expect("valid");
            assert!(
                (run.width - rendered.width).abs() < 1e-3,
                "{src}: {} is not {}",
                run.width,
                rendered.width
            );
        }
    });
}
