use anthology_app::list_editing::enter;
use anthology_app::task_line::{Block, Kind, Line, list_kind};
use anthology_app::{CommandRegistry, EditorState, VimHost, editor_key_bindings};
use anthology_layout::{LayoutConfig, MonospaceShaper};
use anthology_parse::{BlockKind, parse};
use anthology_text::{SelectionKind, VisualKind};
use anthology_vim::{CommandName, Input, Invocation, Key, KeyCode, Modifiers};
use gpui::Keystroke;

fn command(name: &str, state: &mut EditorState) -> bool {
    let invocation = Invocation {
        name: CommandName::new(name).expect("command name"),
        count: None,
    };
    CommandRegistry::new().execute(&invocation, state).mutated
}

fn at(text: &str, caret: usize) -> EditorState {
    let mut state = EditorState::from_text(text);
    state.set_caret(caret);
    state
}

fn shown(state: &EditorState) -> (String, usize) {
    (state.text(), state.selection().head)
}

#[test]
fn line_to_task_sets_and_strips_and_keeps_the_caret_on_its_character() {
    let mut state = at("foo\n", 1);
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(shown(&state), ("- [ ] foo\n".to_owned(), 7));
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(shown(&state), ("foo\n".to_owned(), 1));

    let mut state = at("- [x] foo\n", 7);
    assert!(command("task.toggle_bullet", &mut state));
    assert_eq!(shown(&state), ("- foo\n".to_owned(), 3));
    assert!(command("task.toggle_bullet", &mut state));
    assert_eq!(shown(&state), ("foo\n".to_owned(), 1));

    let mut state = at("  * foo\n", 0);
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(shown(&state), ("  * [ ] foo\n".to_owned(), 8));
}

#[test]
fn toggles_apply_after_the_quote_prefix_and_move_a_prefix_caret_to_the_text() {
    let mut state = at("> foo\n", 0);
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(shown(&state), ("> - [ ] foo\n".to_owned(), 8));

    let mut state = at("> > - [ ] a\n", 1);
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(shown(&state), ("> > a\n".to_owned(), 4));
}

#[test]
fn toggles_leave_blocks_the_parser_marks_as_code_or_structure() {
    for text in [
        "```\nfoo\n```\n",
        "---\ntitle: x\n---\nbody\n",
        "# foo\n",
        "- - -\n",
        "    foo\n",
        "<div>\nfoo\n</div>\n",
        "$$\nx^2\n$$\n",
        "[x]: /url\n",
        "1. foo\n",
        "\n",
    ] {
        let line = if text.starts_with("---\n")
            || text.starts_with('`')
            || text.starts_with('<')
            || text.starts_with('$')
        {
            1
        } else {
            0
        };
        let state = EditorState::from_text(text);
        let caret = state
            .content()
            .and_then(|c| c.offset(line, 0).ok())
            .expect("offset");
        for name in ["task.toggle_line", "task.toggle_bullet"] {
            let mut state = at(text, caret);
            assert!(!command(name, &mut state), "{name} on {text:?}");
            assert_eq!(
                shown(&state),
                (text.to_owned(), caret),
                "{name} on {text:?}"
            );
            assert!(!state.can_undo(), "{name} on {text:?}");
        }
    }
}

#[test]
fn a_selection_aligns_every_eligible_line_in_one_undo_step() {
    let text = "foo\n- [ ] bar\n```\nbaz\n```\n2. qux\n";
    let mut state = EditorState::from_text(text);
    state.set_selection(0, text.len());
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(
        state.text(),
        "- [ ] foo\n- [ ] bar\n```\nbaz\n```\n2. qux\n"
    );
    let mut state = EditorState::from_text("- [ ] a\n  - [x] b\n");
    state.set_selection(0, 17);
    assert!(command("task.toggle_line", &mut state));
    assert_eq!(state.text(), "a\n  b\n");
    assert!(state.undo());
    assert_eq!(state.text(), "- [ ] a\n  - [x] b\n");
    assert!(!state.can_undo());
}

#[test]
fn read_only_buffers_are_not_toggled() {
    let mut state = at("foo\n", 0);
    state.set_read_only(true);
    assert!(!command("task.toggle_line", &mut state));
    assert_eq!(state.text(), "foo\n");
    assert_eq!(state.status_message(), "Buffer is read-only");
}

fn press_enter(text: &str, caret: usize) -> (String, usize) {
    let mut state = at(text, caret);
    enter(&mut state).expect("enter edits");
    shown(&state)
}

#[test]
fn enter_continues_tasks_and_bullets_and_splits_at_the_caret() {
    assert_eq!(
        press_enter("- [x] foo", 9),
        ("- [x] foo\n- [ ] ".to_owned(), 16)
    );
    assert_eq!(
        press_enter("- [ ] buy  milk", 9),
        ("- [ ] buy\n- [ ] milk".to_owned(), 16)
    );
    assert_eq!(press_enter("  * foo", 7), ("  * foo\n  * ".to_owned(), 12));
    assert_eq!(
        press_enter("> - [ ] a", 9),
        ("> - [ ] a\n> - [ ] ".to_owned(), 18)
    );
    assert_eq!(press_enter("foo", 1), ("f\noo".to_owned(), 2));
    assert_eq!(
        press_enter("```\n- [ ] a\n```", 11),
        ("```\n- [ ] a\n\n```".to_owned(), 12)
    );
}

#[test]
fn enter_before_the_text_opens_a_line_above() {
    assert_eq!(press_enter("- [ ] foo", 0), ("\n- [ ] foo".to_owned(), 1));
    assert_eq!(press_enter("- [ ] foo", 2), ("\n- [ ] foo".to_owned(), 3));
    assert_eq!(press_enter("> foo", 0), ("\n> foo".to_owned(), 1));
    assert_eq!(press_enter("> foo", 1), ("> \n> foo".to_owned(), 4));
    assert_eq!(press_enter("> > a", 2), ("> > \n> > a".to_owned(), 7));
    assert_eq!(
        press_enter("> - [ ] foo", 2),
        ("> \n> - [ ] foo".to_owned(), 5)
    );
}

#[test]
fn enter_on_an_empty_item_outdents_or_exits_and_on_an_empty_quote_line_drops_a_level() {
    assert_eq!(press_enter("- [ ] ", 6), (String::new(), 0));
    assert_eq!(
        press_enter("- a\n  - b\n  - ", 14),
        ("- a\n  - b\n- ".to_owned(), 12)
    );
    assert_eq!(
        press_enter("- a\n  - b\n    - [ ] ", 20),
        ("- a\n  - b\n  - [ ] ".to_owned(), 18)
    );
    assert_eq!(press_enter("> ", 2), (String::new(), 0));
    assert_eq!(press_enter("> > ", 4), ("> ".to_owned(), 2));
    assert_eq!(
        press_enter("> some text", 11),
        ("> some text\n> ".to_owned(), 14)
    );
}

#[test]
fn enter_keeps_crlf_and_is_one_undo_step() {
    let mut state = at("- [ ] a\r\n", 7);
    enter(&mut state).expect("enter edits");
    assert_eq!(shown(&state), ("- [ ] a\r\n- [ ] \r\n".to_owned(), 15));
    assert!(state.undo());
    assert_eq!(state.text(), "- [ ] a\r\n");
    assert!(!state.can_undo());
}

#[test]
fn enter_over_a_selection_replaces_it_and_continues_in_one_undo_step() {
    let mut state = EditorState::from_text("- [ ] foo bar");
    state.set_selection(9, 13);
    enter(&mut state).expect("enter edits");
    assert_eq!(shown(&state), ("- [ ] foo\n- [ ] ".to_owned(), 16));
    assert!(state.undo());
    assert_eq!(state.text(), "- [ ] foo bar");
    assert!(!state.can_undo());
}

#[test]
fn the_toggles_are_bound_to_cmd_l_and_cmd_shift_l() {
    for (keys, action) in [
        ("cmd-l", "ToggleTaskLine"),
        ("cmd-shift-l", "ToggleBulletLine"),
    ] {
        let keystroke = Keystroke::parse(keys).expect("keystroke");
        let bound: Vec<&str> = editor_key_bindings()
            .iter()
            .filter(|b| b.keystrokes().iter().any(|k| k.inner() == &keystroke))
            .map(|b| b.action().name())
            .collect();
        assert_eq!(bound.len(), 1, "{keys}");
        assert!(bound[0].ends_with(action), "{keys} -> {bound:?}");
    }
}

struct Vim {
    state: EditorState,
    vim: VimHost,
}

impl Vim {
    fn new(text: &str, caret: usize) -> Self {
        let mut state = at(text, caret);
        let mut vim = VimHost::new();
        vim.set_enabled(true, &mut state);
        Self { state, vim }
    }

    fn key(&mut self, key: Key) {
        let shaper = MonospaceShaper::new(10.0, 20.0);
        let layout = self
            .state
            .build_layout(&shaper, LayoutConfig::default())
            .expect("layout");
        self.vim
            .step(Input::Key(key), &mut self.state, &layout, &[]);
    }

    fn keys(&mut self, seq: &str) {
        for c in seq.chars() {
            self.key(Key::char(c).expect("char key"));
        }
    }

    fn named(&mut self, code: KeyCode) {
        self.key(Key::new(code, Modifiers::NONE).expect("key"));
    }
}

#[test]
fn space_tl_and_space_tb_toggle_in_normal_and_visual_mode() {
    let mut h = Vim::new("foo\nbar\n", 0);
    h.keys(" tl");
    assert_eq!(h.state.text(), "- [ ] foo\nbar\n");
    h.keys(" tb");
    assert_eq!(h.state.text(), "- foo\nbar\n");
    h.keys(" tb");
    assert_eq!(h.state.text(), "foo\nbar\n");

    let mut h = Vim::new("foo\nbar\n", 0);
    h.keys("Vj");
    assert_eq!(
        h.state.selection().kind,
        SelectionKind::Visual(VisualKind::Line)
    );
    h.keys(" tl");
    assert_eq!(h.state.text(), "- [ ] foo\n- [ ] bar\n");
    h.keys("u");
    assert_eq!(h.state.text(), "foo\nbar\n");
}

#[test]
fn enter_in_vim_insert_continues_the_list_and_undoes_with_the_insert() {
    let mut h = Vim::new("- [ ] a\n", 0);
    h.keys("A");
    h.named(KeyCode::Enter);
    assert_eq!(shown(&h.state), ("- [ ] a\n- [ ] \n".to_owned(), 14));
    h.keys("b");
    h.named(KeyCode::Esc);
    assert_eq!(h.state.text(), "- [ ] a\n- [ ] b\n");
    h.keys("u");
    assert_eq!(h.state.text(), "- [ ] a\n");

    let mut h = Vim::new("> foo\n", 0);
    h.keys("i");
    h.named(KeyCode::Enter);
    assert_eq!(shown(&h.state), ("\n> foo\n".to_owned(), 1));

    let mut h = Vim::new("foo\n", 0);
    h.keys("a");
    h.named(KeyCode::Enter);
    assert_eq!(shown(&h.state), ("f\noo\n".to_owned(), 2));
}

#[test]
fn quoted_code_keeps_its_prefix_and_quoted_lists_outdent_inside_the_quote() {
    let text = "> ```\n> - [ ] a\n> ```\n";
    let mut state = at(text, 8);
    assert!(!command("task.toggle_line", &mut state));
    assert_eq!(state.text(), text);
    assert_eq!(
        press_enter(text, 15),
        ("> ```\n> - [ ] a\n> \n> ```\n".to_owned(), 18)
    );
    assert_eq!(
        press_enter("> - a\n>   - b\n>   - ", 20),
        ("> - a\n>   - b\n> - ".to_owned(), 18)
    );
    let mut state = at("> > foo\n", 5);
    assert!(command("task.toggle_bullet", &mut state));
    assert_eq!(shown(&state), ("> > - foo\n".to_owned(), 7));
}

fn parsed_kind(text: &str, indent: usize) -> (Option<Kind>, bool) {
    let mut kind = None;
    let mut verbatim = false;
    for block in parse(text).blocks() {
        for idx in block.preorder() {
            match &block[idx].kind {
                BlockKind::ListItem(item) if item.marker.start == indent => {
                    let ordered = block
                        .ancestors(idx)
                        .any(|a| block[a].kind == BlockKind::List { ordered: true });
                    if !ordered {
                        kind = Some(if item.task.is_some() {
                            Kind::Task
                        } else {
                            Kind::Bullet
                        });
                    }
                }
                BlockKind::IndentedCode { .. }
                | BlockKind::FencedCode { .. }
                | BlockKind::Html
                | BlockKind::LinkDefinitions
                | BlockKind::DisplayMath { .. }
                | BlockKind::Heading { .. }
                | BlockKind::ThematicBreak => verbatim = true,
                _ => {}
            }
        }
    }
    (kind, verbatim)
}

#[test]
fn the_line_shape_agrees_with_the_parser_on_every_prose_list_line() {
    let mut agreed = 0;
    for indent in ["", "  ", "   ", "\t"] {
        for marker in ["-", "*", "+", "1.", "1)"] {
            for sep in ["", " ", "  ", "\t", "     "] {
                for boxed in ["", "[ ]", "[x]", "[X]", "[-]", "[y]", "[ ]x", "[  ]"] {
                    for gap in ["", " ", "\t", "  "] {
                        for body in ["", "foo", "[ ] a"] {
                            let text = format!("{indent}{marker}{sep}{boxed}{gap}{body}");
                            let (parsed, verbatim) = parsed_kind(&text, indent.len());
                            let line = Line {
                                text: text.clone().into_bytes(),
                                block: Block::Prose,
                                quote_len: 0,
                                quote_outer_len: 0,
                                parent_indent: None,
                            };
                            if verbatim {
                                let mut state = at(&text, 0);
                                assert!(!command("task.toggle_line", &mut state), "{text:?}");
                            } else {
                                assert_eq!(list_kind(&line), parsed, "{text:?}");
                                agreed += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(agreed > 5_000, "{agreed}");
}
