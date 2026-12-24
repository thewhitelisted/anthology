use std::fs;

use anthology_app::{
    CommandAction, CommandRegistry, EditorState, TaskCommand, VimHost, VimLayoutAdapter,
    editor_key_bindings,
};
use anthology_layout::{CaretShape, LayoutConfig, MonospaceShaper};
use anthology_text::{SelectionKind, VisualKind};
use anthology_vim::{
    CommandCatalogue, CommandName, Input, Invocation, Key, KeyCode, Mode, Modifiers, check_layout,
};
use gpui::{Keystroke, Modifiers as GpuiModifiers};

struct VimHarness {
    state: EditorState,
    vim: VimHost,
    shaper: MonospaceShaper,
    layout_config: LayoutConfig,
}

impl VimHarness {
    fn new(text: &str) -> Self {
        let mut state = EditorState::from_text(text);
        let mut vim = VimHost::new();
        vim.set_enabled(true, &mut state);
        Self {
            state,
            vim,
            shaper: MonospaceShaper::new(10.0, 20.0),
            layout_config: LayoutConfig {
                max_width: Some(400.0),
                viewport_height: 200.0,
            },
        }
    }

    fn with_state(mut state: EditorState, mut vim: VimHost) -> Self {
        if !vim.is_enabled() {
            vim.set_enabled(true, &mut state);
        } else {
            state.set_caret_shape(VimHost::caret_shape_for_mode(vim.mode()));
        }
        Self {
            state,
            vim,
            shaper: MonospaceShaper::new(10.0, 20.0),
            layout_config: LayoutConfig {
                max_width: Some(400.0),
                viewport_height: 200.0,
            },
        }
    }

    fn build_layout(&self) -> anthology_layout::Layout {
        self.state
            .build_layout(&self.shaper, self.layout_config)
            .unwrap_or_else(|| {
                let empty = EditorState::from_text("");
                empty
                    .build_layout(&self.shaper, self.layout_config)
                    .expect("empty layout")
            })
    }

    fn key(&mut self, key: Key) -> anthology_app::VimStepReport {
        let layout = self.build_layout();
        self.vim
            .step(Input::Key(key), &mut self.state, &layout, &[])
    }

    fn ch(&mut self, c: char) -> anthology_app::VimStepReport {
        self.key(Key::char(c).expect("valid char key"))
    }

    fn ctrl(&mut self, c: char) -> anthology_app::VimStepReport {
        self.key(Key::new(KeyCode::Char(c), Modifiers::CTRL).expect("valid ctrl key"))
    }

    fn esc(&mut self) -> anthology_app::VimStepReport {
        self.key(Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc key"))
    }

    fn enter(&mut self) -> anthology_app::VimStepReport {
        self.key(Key::new(KeyCode::Enter, Modifiers::NONE).expect("enter key"))
    }

    fn text(&mut self, s: &str) -> anthology_app::VimStepReport {
        let layout = self.build_layout();
        self.vim
            .step(Input::Text(s.to_owned()), &mut self.state, &layout, &[])
    }

    fn keys(&mut self, seq: &str) {
        for c in seq.chars() {
            self.ch(c);
        }
    }

    fn ex(&mut self, cmd: &str) -> anthology_app::VimStepReport {
        self.ch(':');
        for c in cmd.chars() {
            self.ch(c);
        }
        self.enter()
    }
}

#[test]
fn default_vim_mode_is_disabled_and_toggleable() {
    let mut state = EditorState::from_text("hello\n");
    let mut vim = VimHost::new();
    assert!(!vim.is_enabled());
    assert_eq!(state.caret_shape(), CaretShape::Bar);

    assert!(vim.toggle_enabled(&mut state));
    assert!(vim.is_enabled());
    assert_eq!(vim.mode(), Mode::Normal);
    assert_eq!(vim.mode_label(), "NORMAL");
    assert_eq!(state.caret_shape(), CaretShape::Block);

    assert!(!vim.toggle_enabled(&mut state));
    assert!(!vim.is_enabled());
    assert_eq!(state.caret_shape(), CaretShape::Bar);
}

#[test]
fn mode_transitions_and_caret_shapes() {
    let mut h = VimHarness::new("alpha beta\ngamma\n");
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.vim.mode_label(), "NORMAL");
    assert_eq!(h.state.caret_shape(), CaretShape::Block);

    h.ch('i');
    assert_eq!(h.vim.mode(), Mode::Insert);
    assert_eq!(h.vim.mode_label(), "INSERT");
    assert_eq!(h.state.caret_shape(), CaretShape::Bar);
    h.esc();
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.state.caret_shape(), CaretShape::Block);

    h.ch('v');
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));
    assert_eq!(h.vim.mode_label(), "VISUAL");
    assert_eq!(h.state.caret_shape(), CaretShape::Block);
    h.esc();

    h.ch('V');
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Line));
    assert_eq!(h.vim.mode_label(), "V-LINE");
    assert_eq!(h.state.caret_shape(), CaretShape::Block);
    h.esc();

    h.ctrl('v');
    assert_eq!(
        h.vim.mode(),
        Mode::Visual(VisualKind::Block { to_line_end: false })
    );
    assert_eq!(h.vim.mode_label(), "V-BLOCK");
    assert_eq!(h.state.caret_shape(), CaretShape::Block);
    h.esc();

    h.ch('R');
    assert_eq!(h.vim.mode(), Mode::Replace);
    assert_eq!(h.vim.mode_label(), "REPLACE");
    assert_eq!(h.state.caret_shape(), CaretShape::Underline);
    h.esc();

    h.ch('/');
    assert_eq!(h.vim.mode(), Mode::Search);
    assert_eq!(h.vim.mode_label(), "SEARCH");
    assert_eq!(h.vim.command_line_display().as_deref(), Some("/"));
    h.esc();

    h.ch(':');
    assert_eq!(h.vim.mode(), Mode::CommandLine);
    assert_eq!(h.vim.mode_label(), "COMMAND");
    assert_eq!(h.vim.command_line_display().as_deref(), Some(":"));
    h.esc();
    assert_eq!(h.vim.mode(), Mode::Normal);
}

#[test]
fn motions_hjkl_and_gj_gk_via_layout_adapter() {
    let text = "01234567890123456789\nsecond\n";
    let mut h = VimHarness::new(text);
    h.layout_config = LayoutConfig {
        max_width: Some(100.0),
        viewport_height: 200.0,
    };

    let layout = h.build_layout();
    assert!(layout.line_count() >= 3);
    let content = h.state.content().expect("editable content");
    assert_eq!(
        check_layout(&VimLayoutAdapter::new(&layout), content, h.state.document()),
        Ok(())
    );

    h.keys("ll");
    assert_eq!(h.state.selection().head, 2);
    h.ch('h');
    assert_eq!(h.state.selection().head, 1);

    h.keys("gj");
    let after_gj = h.state.selection().head;
    assert!(
        (10..20).contains(&after_gj),
        "gj must land on second visual wrapped segment, got {after_gj}"
    );

    h.keys("gk");
    assert_eq!(h.state.selection().head, 1);

    h.ch('j');
    assert_eq!(h.state.selection().head, 22);
    h.ch('k');
    assert_eq!(h.state.selection().head, 1);
}

#[test]
fn operators_dd_dw_ciw_and_delete_to_line_end() {
    let mut h = VimHarness::new("one two three\nfour five\nsix\n");
    h.keys("dw");
    assert_eq!(h.state.text(), "two three\nfour five\nsix\n");

    h.keys("d$");
    assert_eq!(h.state.text(), "\nfour five\nsix\n");

    h.ch('j');
    h.keys("ciw");
    assert_eq!(h.vim.mode(), Mode::Insert);
    h.text("FOUR");
    h.esc();
    assert_eq!(h.state.text(), "\nFOUR five\nsix\n");

    h.keys("dd");
    assert_eq!(h.state.text(), "\nsix\n");
}

#[test]
fn visual_selections_char_line_and_block() {
    let mut h = VimHarness::new("abcd\nefgh\nijkl\n");
    h.keys("vld");
    assert_eq!(h.state.text(), "cd\nefgh\nijkl\n");
    assert_eq!(h.vim.mode(), Mode::Normal);

    h.keys("Vjd");
    assert_eq!(h.state.text(), "ijkl\n");

    let mut h2 = VimHarness::new("1234\n5678\n90ab\n");
    h2.ctrl('v');
    h2.keys("jjl");
    assert_eq!(
        h2.state.selection().kind,
        SelectionKind::Visual(VisualKind::Block { to_line_end: false })
    );
    h2.ch('d');
    assert_eq!(h2.state.text(), "34\n78\nab\n");
}

#[test]
fn ex_write_noh_and_confirm_substitute() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("vim_save.md");
    fs::write(&path, "foo bar foo\nbaz foo\n").expect("seed file");

    let state = EditorState::open_file(&path).expect("open file");
    let mut h = VimHarness::with_state(state, VimHost::new());

    h.ch('/');
    h.keys("foo");
    h.enter();
    assert!(h.vim.engine().search_highlight_active());

    h.ex("noh");
    assert!(!h.vim.engine().search_highlight_active());

    h.ex("%s/foo/qux/gc");
    assert!(h.vim.engine().confirm_active());
    assert_eq!(
        h.vim.command_line_display().as_deref(),
        Some("replace (y/n/a/q/l)?")
    );
    h.ch('y');
    h.ch('n');
    h.ch('q');
    assert!(!h.vim.engine().confirm_active());
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.state.text(), "qux bar foo\nbaz foo\n");

    h.ex("w");
    assert!(!h.state.is_dirty());
    assert_eq!(
        fs::read_to_string(&path).expect("read saved"),
        "qux bar foo\nbaz foo\n"
    );

    h.ch('u');
    assert_eq!(h.state.text(), "foo bar foo\nbaz foo\n");
}

#[test]
fn task_toggle_via_space_tt_and_shared_command_ignores_code_and_frontmatter() {
    let doc = "\
---
title: - [ ] not a task
---
- [ ] first task
- [x] second task
- [-] cancelled task
```markdown
- [ ] fenced task
```
plain line
";
    let mut h = VimHarness::new(doc);

    h.state
        .set_caret(doc.find("title:").expect("frontmatter line"));
    h.keys(" tt");
    assert_eq!(h.state.text(), doc);
    assert!(!h.state.can_undo());

    let first_offset = h.state.text().find("- [ ] first").expect("first task");
    h.state.set_caret(first_offset);

    h.ch(' ');
    assert_eq!(h.vim.pending_display(), "<Space>");
    let layout = h.build_layout();
    let cont1 = h.vim.continuations(&h.state, &layout, &[]);
    assert!(cont1.iter().any(|c| c.key == Key::char('t').unwrap()));

    h.ch('t');
    assert_eq!(h.vim.pending_display(), "<Space>t");
    let cont2 = h.vim.continuations(&h.state, &layout, &[]);
    assert!(
        cont2
            .iter()
            .any(|c| c.key == Key::char('t').unwrap() && c.label == "Toggle task")
    );
    assert!(
        cont2
            .iter()
            .any(|c| c.key == Key::char('c').unwrap() && c.label == "Cancel task")
    );

    h.ch('t');
    assert!(h.state.text().contains("- [x] first task"));

    let fence_offset = h.state.text().find("- [ ] fenced").expect("fenced task");
    h.state.set_caret(fence_offset);
    h.keys(" tt");
    assert!(h.state.text().contains("- [ ] fenced task"));

    h.state.set_caret(first_offset);
    h.keys("Vjj tt");
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert!(h.state.text().contains("- [ ] first task"));
    assert!(h.state.text().contains("- [ ] second task"));
    assert!(h.state.text().contains("- [ ] cancelled task"));

    h.ch('u');
    assert!(h.state.text().contains("- [x] first task"));
    assert!(h.state.text().contains("- [x] second task"));
    assert!(h.state.text().contains("- [-] cancelled task"));

    let registry = CommandRegistry::new();
    let toggle_cmd = CommandName::new("task.toggle").expect("valid cmd");
    assert_eq!(registry.label(&toggle_cmd).as_deref(), Some("Toggle task"));
    h.state.set_caret(first_offset);
    let res = registry.execute(
        &Invocation {
            name: toggle_cmd,
            count: None,
        },
        &mut h.state,
    );
    assert!(res.mutated);
    assert!(h.state.text().contains("- [ ] first task"));
}

#[test]
fn dot_repeat_and_undo_redo_sessions() {
    let mut h = VimHarness::new("alpha\nbeta\ngamma\n");
    h.ch('i');
    h.text("hi ");
    h.text("there ");
    h.esc();
    assert_eq!(h.state.text(), "hi there alpha\nbeta\ngamma\n");

    h.ch('u');
    assert_eq!(h.state.text(), "alpha\nbeta\ngamma\n");
    h.ctrl('r');
    assert_eq!(h.state.text(), "hi there alpha\nbeta\ngamma\n");

    h.keys("dd");
    assert_eq!(h.state.text(), "beta\ngamma\n");
    h.ch('.');
    assert_eq!(h.state.text(), "gamma\n");

    let mut task_h = VimHarness::new("- [ ] one\n- [ ] two\n");
    task_h.keys(" tt");
    assert_eq!(task_h.state.text(), "- [x] one\n- [ ] two\n");
    task_h.ch('j');
    task_h.ch('.');
    assert_eq!(task_h.state.text(), "- [x] one\n- [x] two\n");
}

#[test]
fn read_only_buffer_allows_motions_and_refuses_mutations() {
    let mut state = EditorState::from_text("- [ ] item one\nitem two\n");
    state.set_read_only(true);
    let mut h = VimHarness::with_state(state, VimHost::new());

    h.ch('j');
    assert!(h.state.selection().head > 0);
    h.ch('k');
    assert_eq!(h.state.selection().head, 0);

    h.ch('i');
    assert_eq!(h.vim.mode(), Mode::Normal);
    h.keys("dd");
    assert_eq!(h.state.text(), "- [ ] item one\nitem two\n");
    h.keys(" tt");
    assert_eq!(h.state.text(), "- [ ] item one\nitem two\n");

    let dir = tempfile::tempdir().expect("tempdir");
    let bad_path = dir.path().join("binary.md");
    fs::write(&bad_path, [0x61, 0xFF, 0xFE]).expect("write invalid utf8");
    let ro_state = EditorState::open_file(&bad_path).expect("open non-utf8");
    assert!(ro_state.is_read_only());
    let mut ro_h = VimHarness::with_state(ro_state, VimHost::new());
    ro_h.keys("dd");
    assert_eq!(ro_h.vim.mode(), Mode::Normal);
}

#[test]
fn esc_stack_returns_consumed_false_when_nothing_to_cancel() {
    let mut h = VimHarness::new("hello world\n");
    let first = h.esc();
    assert!(!first.consumed);

    h.ch('i');
    let exit_insert = h.esc();
    assert!(exit_insert.consumed);
    assert_eq!(h.vim.mode(), Mode::Normal);

    let idle_again = h.esc();
    assert!(!idle_again.consumed);
}

#[test]
fn toml_config_loading_and_hot_reload_error_recovery() {
    let toml = r#"
[vim]
enabled = true
leader = ","
clear_search_on_esc = true

[vim.maps.normal]
j = "gj"
"<leader>s" = "file.save"
"#;
    let vim = VimHost::from_toml(toml).expect("parse valid toml");
    assert!(vim.is_enabled());
    assert!(vim.engine().config().clear_search_on_esc);

    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("cfg.md");
    fs::write(&path, "hello\n").expect("seed file");
    let mut state = EditorState::open_file(&path).expect("open file");
    state.insert_text("edited ");
    assert!(state.is_dirty());

    let mut h = VimHarness::with_state(state, vim);
    h.keys(",s");
    assert!(!h.state.is_dirty());

    let bad = "[vim]\nenabled = not_a_bool\n";
    assert!(h.vim.reload_toml(bad).is_err());
    assert!(h.vim.last_config_error().is_some());
    assert!(h.vim.is_enabled());
}

#[test]
fn keystroke_translation_never_passes_cmd_chords_to_vim() {
    let cmd_s = Keystroke {
        modifiers: GpuiModifiers {
            platform: true,
            ..Default::default()
        },
        key: "s".to_owned(),
        key_char: Some("s".to_owned()),
    };
    assert_eq!(VimHost::translate_keystroke(&cmd_s), None);

    let mut vim = VimHost::new();
    let mut state = EditorState::from_text("abc");
    vim.set_enabled(true, &mut state);
    assert!(!vim.should_route_to_vim_key_down(&cmd_s));

    let ctrl_r = Keystroke {
        modifiers: GpuiModifiers {
            control: true,
            ..Default::default()
        },
        key: "r".to_owned(),
        key_char: None,
    };
    assert_eq!(
        VimHost::translate_keystroke(&ctrl_r),
        Some(Key::new(KeyCode::Char('r'), Modifiers::CTRL).unwrap())
    );
    assert!(vim.should_route_to_vim_key_down(&ctrl_r));

    let esc = Keystroke {
        modifiers: GpuiModifiers::default(),
        key: "escape".to_owned(),
        key_char: None,
    };
    assert_eq!(
        VimHost::translate_keystroke(&esc),
        Some(Key::new(KeyCode::Esc, Modifiers::NONE).unwrap())
    );

    let upper_a = Keystroke {
        modifiers: GpuiModifiers {
            shift: true,
            ..Default::default()
        },
        key: "a".to_owned(),
        key_char: Some("A".to_owned()),
    };
    assert_eq!(
        VimHost::translate_keystroke(&upper_a),
        Some(Key::char('A').unwrap())
    );

    let alt_j = Keystroke {
        modifiers: GpuiModifiers {
            alt: true,
            ..Default::default()
        },
        key: "j".to_owned(),
        key_char: Some("∆".to_owned()),
    };
    assert_eq!(
        VimHost::translate_keystroke(&alt_j),
        Some(
            Key::new(
                KeyCode::Char('j'),
                Modifiers {
                    ctrl: false,
                    alt: true,
                    shift: false,
                },
            )
            .unwrap()
        )
    );

    let left_arrow = Keystroke {
        modifiers: GpuiModifiers::default(),
        key: "left".to_owned(),
        key_char: None,
    };
    let mut h = VimHarness::new("hello\n");
    assert!(h.vim.should_route_to_vim_key_down(&left_arrow));
    h.ch('i');
    assert!(!h.vim.should_route_to_vim_key_down(&left_arrow));
    h.esc();
    h.ch(':');
    assert!(!h.vim.should_route_to_vim_key_down(&left_arrow));
    h.esc();
}

#[test]
fn ex_quit_flushes_pending_save_refuses_on_flush_error_or_conflict_and_wq_refuses_cleanly() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("quit_test.md");
    fs::write(&path, "initial\n").expect("seed file");

    let state = EditorState::open_file(&path).expect("open file");
    let mut h = VimHarness::with_state(state, VimHost::new());

    let clean_q = h.ex("q");
    assert_eq!(clean_q.actions, vec![CommandAction::CloseTab]);

    h.ch('i');
    h.text("dirty ");
    h.esc();
    assert!(h.state.is_dirty());

    let dirty_q = h.ex("q");
    assert_eq!(dirty_q.actions, vec![CommandAction::CloseTab]);
    assert!(!h.state.is_dirty());
    assert_eq!(
        fs::read_to_string(&path).expect("read flushed"),
        "dirty initial\n"
    );

    let force_q = h.ex("q!");
    assert_eq!(force_q.actions, vec![CommandAction::ForceCloseTab]);

    h.ch('0');
    h.ch('i');
    h.text("wq ");
    h.esc();
    let wq_ok = h.ex("wq");
    assert_eq!(wq_ok.actions, vec![CommandAction::CloseTab]);
    assert!(!h.state.is_dirty());
    assert_eq!(
        fs::read_to_string(&path).expect("read saved"),
        "wq dirty initial\n"
    );

    fs::write(&path, "external conflict\n").expect("external write");
    h.ch('i');
    h.text("more ");
    h.esc();
    let wq_conflict = h.ex("wq");
    assert!(wq_conflict.actions.is_empty());
    assert!(h.state.conflict().is_some());
    assert!(h.state.status_message().contains("Save blocked"));
    assert_eq!(
        fs::read_to_string(&path).expect("disk untouched on conflict"),
        "external conflict\n"
    );

    let q_conflict = h.ex("q");
    assert!(q_conflict.actions.is_empty());
    assert!(h.state.conflict().is_some());
    assert_eq!(
        h.state.status_message(),
        anthology_app::workspace_view::CONFLICTED_CLOSE
    );
    assert_eq!(
        fs::read_to_string(&path).expect("disk still untouched"),
        "external conflict\n"
    );

    let deleted_dir = tempfile::tempdir().expect("tempdir");
    let missing_path = deleted_dir.path().join("vanished.md");
    fs::write(&missing_path, "base\n").expect("seed vanished");
    let vanished_state = EditorState::open_file(&missing_path).expect("open vanished");
    let mut vh = VimHarness::with_state(vanished_state, VimHost::new());
    vh.ch('i');
    vh.text("edit ");
    vh.esc();
    fs::remove_file(&missing_path).expect("delete on disk");
    fs::create_dir(&missing_path).expect("replace with dir to force flush failure");

    let q_flush_err = vh.ex("q");
    assert!(q_flush_err.actions.is_empty());
    assert!(vh.state.is_dirty());
    assert!(
        vh.state.status_message().contains("Save failed"),
        "expected flush error status, got {:?}",
        vh.state.status_message()
    );

    let wq_write_err = vh.ex("wq");
    assert!(wq_write_err.actions.is_empty());
    assert!(vh.state.is_dirty());
    assert!(vh.state.status_message().contains("Save failed"));

    let mut scratch = VimHarness::new("unsaved scratch\n");
    let wq_scratch = scratch.ex("wq");
    assert!(wq_scratch.actions.is_empty());
    assert!(scratch.state.status_message().contains("no file path"));
}

#[test]
fn repeating_task_toggle_done_clearing_and_overflow_abort() {
    let doc = "\
- [ ] weekly @sched(2026-12-01) @due(2026-12-03) @every(1w)
- [ ] dateless @after(3d)
- [x] finished @done(2026-12-10) @sched(2026-12-12) @every(1w)
";
    let mut h = VimHarness::new(doc);
    h.vim
        .registry_mut()
        .set_today(jiff::civil::date(2026, 12, 14));

    h.keys(" tt");
    assert!(
        h.state
            .text()
            .contains("- [ ] weekly @sched(2026-12-15) @due(2026-12-17) @every(1w)")
    );

    h.ch('j');
    h.keys(" tt");
    assert!(
        h.state
            .text()
            .contains("- [ ] dateless @after(3d) @sched(2026-12-17)")
    );

    h.ch('j');
    h.keys(" tt");
    assert!(
        h.state
            .text()
            .contains("- [ ] finished @sched(2026-12-12) @every(1w)")
    );
    assert!(!h.state.text().contains("@done(2026-12-10)"));

    let overflow_doc = "\
- [ ] normal task
- [ ] overflow @sched(9999-12-30) @every(1w)
";
    let mut ov = VimHarness::new(overflow_doc);
    ov.vim
        .registry_mut()
        .set_today(jiff::civil::date(2026, 12, 14));
    ov.keys("Vj tt");
    assert_eq!(ov.state.text(), overflow_doc);
    assert!(!ov.state.can_undo());
    assert_eq!(ov.state.status_message(), "Repeat goes past 9999-12-31");
    assert_eq!(ov.vim.mode(), Mode::Normal);
}

#[test]
fn checkbox_click_through_vim_host_matches_space_tt_and_space_tc_and_undoes_with_u() {
    let doc = "\
- [ ] Water plants @every(1w) @sched(2026-12-13)
- [x] filed @done(2026-12-12)
plain line
";
    let mut h = VimHarness::new(doc);
    h.vim
        .registry_mut()
        .set_today(jiff::civil::date(2026, 12, 13));
    let plain = doc.find("plain").expect("plain");
    h.state.set_caret(plain);

    let result = h
        .vim
        .registry()
        .execute_task_at(TaskCommand::Toggle, 0, &mut h.state);
    h.vim.notify_edited(&result.applied);
    assert!(result.mutated);
    assert!(
        h.state
            .text()
            .starts_with("- [ ] Water plants @every(1w) @sched(2026-12-20)\n")
    );
    assert_eq!(h.state.selection().head, plain);

    let filed = h.state.text().find("filed").expect("filed");
    let result = h
        .vim
        .registry()
        .execute_task_at(TaskCommand::Toggle, filed, &mut h.state);
    h.vim.notify_edited(&result.applied);
    assert!(h.state.text().contains("- [ ] filed\nplain line"));
    let plain_after = h.state.text().find("plain").expect("plain");
    assert_eq!(h.state.selection().head, plain_after);

    let result = h
        .vim
        .registry()
        .execute_task_at(TaskCommand::Cancel, filed, &mut h.state);
    h.vim.notify_edited(&result.applied);
    assert!(h.state.text().contains("- [-] filed\n"));

    h.state.set_caret(filed);
    h.keys(" tc");
    assert!(h.state.text().contains("- [ ] filed\n"));

    h.ch('u');
    assert!(h.state.text().contains("- [-] filed\n"));
    h.ch('u');
    assert!(h.state.text().contains("- [ ] filed\n"));
    h.ch('u');
    assert!(h.state.text().contains("- [x] filed @done(2026-12-12)\n"));
    h.ch('u');
    assert_eq!(h.state.text(), doc);
}

#[test]
fn space_tt_on_a_repeating_task_reports_completion_feedback_without_writing_done() {
    let doc = "- [ ] Water plants @every(1w) @sched(2026-12-13)\n";
    let mut h = VimHarness::new(doc);
    h.vim
        .registry_mut()
        .set_today(jiff::civil::date(2026, 12, 13));
    h.state.set_caret(6);
    h.ch(' ');
    h.ch('t');
    let report = h.ch('t');
    assert_eq!(
        h.state.text(),
        "- [ ] Water plants @every(1w) @sched(2026-12-20)\n"
    );
    assert!(!h.state.text().contains("[x]"));
    assert_eq!(report.repeat_completions.len(), 1);
    let completion = &report.repeat_completions[0];
    assert_eq!(&h.state.text()[completion.checkbox.clone()], "[ ]");
    assert_eq!(
        &h.state.text()[completion.advanced[0].clone()],
        "@sched(2026-12-20)"
    );
    assert_eq!(h.state.status_message(), "Done · next 2026-12-20");
    h.ch('u');
    assert_eq!(h.state.text(), doc);
}

#[test]
fn a_cached_layout_follows_scroll_so_h_m_l_use_the_viewport_on_screen() {
    let text: String = (0..40).map(|i| format!("line {i:02}\n")).collect();
    let line_start = |i: usize| i * "line 00\n".len();
    let mut h = VimHarness::new(&text);
    let mut cached = h.build_layout();
    assert_eq!(cached.viewport().first.start, 0);

    let max_scroll = cached.total_height() - h.layout_config.viewport_height;
    h.state.scroll_by(200.0, max_scroll);
    let fresh = h.build_layout();
    assert_eq!(fresh.viewport().first.start, line_start(10));
    assert_ne!(cached.viewport(), fresh.viewport());

    h.state.apply_scroll(&mut cached);
    assert_eq!(cached.viewport(), fresh.viewport());
    h.vim.step(
        Input::Key(Key::char('H').expect("H")),
        &mut h.state,
        &cached,
        &[],
    );
    assert_eq!(h.state.selection().head, line_start(10));
    h.vim.step(
        Input::Key(Key::char('L').expect("L")),
        &mut h.state,
        &cached,
        &[],
    );
    assert_eq!(h.state.selection().head, line_start(19));

    let ctrl_d = Key::new(KeyCode::Char('d'), Modifiers::CTRL).expect("ctrl-d");
    h.vim.step(Input::Key(ctrl_d), &mut h.state, &cached, &[]);
    let top = h.build_layout().viewport().first.start;
    assert!(top > line_start(10), "ctrl-d scrolled to {top}");
    assert_ne!(cached.viewport(), h.build_layout().viewport());
    h.state.apply_scroll(&mut cached);
    assert_eq!(cached.viewport(), h.build_layout().viewport());
    h.vim.step(
        Input::Key(Key::char('H').expect("H")),
        &mut h.state,
        &cached,
        &[],
    );
    assert_eq!(h.state.selection().head, top);

    h.state.scroll_by(-1000.0, max_scroll);
    h.state.apply_scroll(&mut cached);
    assert_eq!(cached.viewport().first.start, 0);
    h.vim.step(
        Input::Key(Key::char('M').expect("M")),
        &mut h.state,
        &cached,
        &[],
    );
    assert_eq!(h.state.selection().head, line_start(5));
}

impl VimHarness {
    fn frame(&mut self) -> anthology_layout::Layout {
        let mut layout = self.build_layout();
        self.state.follow_caret(&mut layout);
        layout
    }

    fn followed_keys(&mut self, seq: &[Key]) {
        for key in seq {
            let layout = self.frame();
            self.vim
                .step(Input::Key(*key), &mut self.state, &layout, &[]);
        }
    }

    fn typed(&mut self, seq: &str) {
        let keys: Vec<Key> = seq.chars().map(|c| Key::char(c).expect("key")).collect();
        self.followed_keys(&keys);
    }

    fn assert_caret_visible(&mut self, what: &str) {
        let layout = self.frame();
        let head = self.state.selection().head;
        let line = layout.visual_line_at(head);
        let viewport = layout.viewport();
        assert!(
            viewport.first.start <= line.start && line.start <= viewport.last.start,
            "{what}: caret {head} on {line:?} outside {viewport:?}"
        );
    }
}

#[test]
fn every_caret_move_scrolls_just_enough_to_keep_the_caret_line_visible() {
    let text: String = (0..60).map(|i| format!("line {i:02}\n")).collect();
    let line_start = |i: usize| i * "line 00\n".len();
    let mut h = VimHarness::new(&text);
    let enter = Key::new(KeyCode::Enter, Modifiers::NONE).expect("enter");
    let esc = Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc");
    let ctrl_o = Key::new(KeyCode::Char('o'), Modifiers::CTRL).expect("ctrl-o");

    h.assert_caret_visible("start");
    assert_eq!(h.state.scroll_y(), 0.0);

    h.typed("G");
    assert_eq!(h.state.selection().head, line_start(59));
    h.assert_caret_visible("G");
    assert_eq!(h.frame().viewport().last.start, line_start(59));

    h.typed("gg");
    h.assert_caret_visible("gg");
    assert_eq!(h.state.scroll_y(), 0.0);

    for step in 1..=15 {
        h.typed("j");
        assert_eq!(h.state.selection().head, line_start(step));
        h.assert_caret_visible("j");
    }
    assert_eq!(h.frame().viewport().first.start, line_start(6));
    assert_eq!(h.frame().viewport().last.start, line_start(15));
    h.typed("k");
    assert_eq!(
        h.frame().viewport().first.start,
        line_start(6),
        "k inside the viewport does not scroll"
    );

    h.typed("/line 47");
    h.followed_keys(&[enter]);
    assert_eq!(h.state.selection().head, line_start(47));
    h.assert_caret_visible("/ search");

    h.typed("n");
    h.assert_caret_visible("n");

    h.followed_keys(&[ctrl_o]);
    assert!(h.state.selection().head < line_start(20));
    h.assert_caret_visible("ctrl-o");

    h.typed("Go");
    h.typed("tail");
    h.followed_keys(&[esc]);
    h.assert_caret_visible("insert at the end");
    h.typed("gg");
    h.typed("u");
    h.assert_caret_visible("undo");

    h.typed("gg");
    h.assert_caret_visible("gg again");
    let layout = h.frame();
    h.state.move_down_in_layout(&layout, false);
    for _ in 0..30 {
        let layout = h.frame();
        h.state.move_down_in_layout(&layout, false);
    }
    h.assert_caret_visible("standard down keys");

    let before = h.state.scroll_y();
    let max_scroll = h.frame().total_height() - h.layout_config.viewport_height;
    h.state.scroll_by(-before, max_scroll);
    assert_eq!(h.state.scroll_y(), 0.0);
    h.frame();
    assert_eq!(
        h.state.scroll_y(),
        0.0,
        "a wheel scroll with no caret move stays put"
    );
}

#[test]
fn vim_has_no_chord_and_is_toggled_through_the_command() {
    let banned = Keystroke::parse("cmd-shift-v").expect("keystroke");
    for binding in editor_key_bindings() {
        assert!(
            binding.keystrokes().iter().all(|k| k.inner() != &banned),
            "cmd-shift-v is bound to {}",
            binding.action().name()
        );
        assert!(!binding.action().name().contains("ToggleVim"));
    }

    let registry = CommandRegistry::new();
    let mut state = EditorState::from_text("hello\n");
    let result = registry.execute(
        &Invocation {
            name: CommandName::new("view.toggle_vim").expect("name"),
            count: None,
        },
        &mut state,
    );
    assert_eq!(result.action, Some(CommandAction::ToggleVim));
}

#[test]
fn an_edit_away_from_the_caret_never_scrolls_but_an_edit_at_the_caret_follows_it() {
    let text: String = (0..200).map(|i| format!("- [ ] task {i:03}\n")).collect();
    let line_len = "- [ ] task 000\n".len();
    let registry = CommandRegistry::new();
    for (caret_line, command) in [
        (0, TaskCommand::Toggle),
        (0, TaskCommand::Cancel),
        (150, TaskCommand::Toggle),
        (150, TaskCommand::Cancel),
    ] {
        let mut h = VimHarness::new(&text);
        h.state.set_caret(caret_line * line_len);
        h.frame();
        let max_scroll = h.frame().total_height() - h.layout_config.viewport_height;
        h.state.scroll_by(2000.0 - h.state.scroll_y(), max_scroll);
        h.frame();
        assert_eq!(h.state.scroll_y(), 2000.0);

        let before = h.state.text();
        let result = registry.execute_task_at(command, 105 * line_len + 2, &mut h.state);
        assert!(result.mutated, "{command:?}");
        assert_ne!(h.state.text(), before);
        h.frame();
        assert_eq!(
            h.state.scroll_y(),
            2000.0,
            "{command:?} on line 105 with the caret on line {caret_line}"
        );
        assert!(
            h.state.text()[h.state.selection().head..]
                .starts_with(&format!("- [ ] task {caret_line:03}"))
        );
    }

    let shifted: String = (0..200)
        .map(|i| {
            if i == 105 {
                "- [x] task 105 @done(2026-12-01)\n".to_owned()
            } else {
                format!("- [ ] task {i:03}\n")
            }
        })
        .collect();
    let mut h = VimHarness::new(&shifted);
    let caret = shifted.find("- [ ] task 150").expect("line 150");
    h.state.set_caret(caret);
    h.frame();
    let max_scroll = h.frame().total_height() - h.layout_config.viewport_height;
    h.state.scroll_by(2000.0 - h.state.scroll_y(), max_scroll);
    h.frame();
    let at = shifted.find("[x] task 105").expect("line 105");
    let result = registry.execute_task_at(TaskCommand::Cancel, at, &mut h.state);
    assert!(result.mutated);
    assert!(
        h.state.text().len() < shifted.len(),
        "the edit shifts the caret's offset"
    );
    assert!(h.state.selection().head < caret);
    h.frame();
    assert_eq!(
        h.state.scroll_y(),
        2000.0,
        "an offset shift is not a caret move"
    );

    let mut h = VimHarness::new(&text);
    h.frame();
    let max_scroll = h.frame().total_height() - h.layout_config.viewport_height;
    h.state.scroll_by(2000.0, max_scroll);
    h.frame();
    assert_eq!(h.state.scroll_y(), 2000.0);
    h.typed("x");
    assert!(h.state.text().starts_with(" [ ] task 000"));
    h.assert_caret_visible("vim x at the caret");
    assert_eq!(h.state.scroll_y(), 0.0);

    h.state.scroll_by(2000.0, max_scroll);
    h.frame();
    h.typed("p");
    h.assert_caret_visible("vim p at the caret");

    h.state.scroll_by(2000.0, max_scroll);
    h.frame();
    h.typed("u");
    h.assert_caret_visible("undo at the caret");

    let mut plain = EditorState::from_text(text.clone());
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let config = LayoutConfig {
        max_width: Some(400.0),
        viewport_height: 200.0,
    };
    let frame = |state: &mut EditorState| {
        let mut layout = state.build_layout(&shaper, config).expect("layout");
        state.follow_caret(&mut layout);
        layout
    };
    frame(&mut plain);
    let max_scroll = frame(&mut plain).total_height() - config.viewport_height;
    plain.scroll_by(2000.0, max_scroll);
    frame(&mut plain);
    assert_eq!(plain.scroll_y(), 2000.0);
    assert!(plain.insert_text("typed "));
    let layout = frame(&mut plain);
    assert_eq!(plain.scroll_y(), 0.0);
    assert_eq!(layout.viewport().first.start, 0);
}

#[test]
fn leaving_insert_or_replace_refreshes_syntax_reveal_for_stepped_back_caret() {
    for exit in [
        Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc"),
        Key::new(KeyCode::Char('['), Modifiers::CTRL).expect("ctrl-["),
        Key::new(KeyCode::Char('c'), Modifiers::CTRL).expect("ctrl-c"),
    ] {
        let mut h = VimHarness::new("x *foo* ");
        h.state.set_caret(7);
        assert!(h.build_layout().revealed().is_empty());
        h.ch('i');
        assert_eq!(h.vim.mode(), Mode::Insert);
        assert!(h.build_layout().revealed().is_empty());
        h.key(exit);
        assert_eq!(h.vim.mode(), Mode::Normal);
        assert_eq!(h.state.selection().head, 6);
        assert_eq!(h.build_layout().revealed(), vec![2..7]);
    }

    let mut hr = VimHarness::new("x *foo* ");
    hr.state.set_caret(7);
    assert!(hr.build_layout().revealed().is_empty());
    hr.ch('R');
    assert_eq!(hr.vim.mode(), Mode::Replace);
    assert!(hr.build_layout().revealed().is_empty());
    hr.esc();
    assert_eq!(hr.vim.mode(), Mode::Normal);
    assert_eq!(hr.state.selection().head, 6);
    assert_eq!(hr.build_layout().revealed(), vec![2..7]);
}

#[test]
fn replace_mode_cursor_reveals_spans_on_opening_and_closing_delimiters() {
    let text = "a *foo* `bar` $x$ [lnk](url) z";
    for token in ["*foo*", "`bar`", "$x$", "[lnk](url)"] {
        let start = text.find(token).expect("token start");
        let end = start + token.len();
        let closing = end - 1;

        for offset in [start, closing] {
            let mut h = VimHarness::new(text);
            h.state.set_caret(offset);
            h.ch('R');
            assert_eq!(h.vim.mode(), Mode::Replace);
            assert_eq!(h.state.caret_shape(), CaretShape::Underline);
            assert!(
                h.build_layout().revealed().contains(&(start..end)),
                "Replace mode at {offset} on {token} must reveal {start}..{end}"
            );
            h.esc();

            let mut hr = VimHarness::new(text);
            hr.state.set_caret(offset);
            hr.ch('r');
            assert_eq!(hr.vim.mode(), Mode::Normal);
            assert!(
                hr.build_layout().revealed().contains(&(start..end)),
                "single-char replace r at {offset} on {token} must reveal {start}..{end}"
            );
        }
    }
}
