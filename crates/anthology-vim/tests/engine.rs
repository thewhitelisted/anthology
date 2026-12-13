use std::collections::HashMap;
use std::ops::Range;

use anthology_parse::{Document, Span, parse};
use anthology_text::{Loaded, Selection, TextBuffer, VisualKind};
use anthology_vim::{
    BufferEffect, ClipboardMode, CommandCatalogue, CommandName, ConfigError, Context, Effect,
    Engine, Input, Key, KeyCode, LayoutQuery, Mode, Modifiers, NoteId, StepOutcome, Viewport,
    VimConfig, VimEngine, VisualLine,
};
use proptest::prelude::*;

struct TestCatalogue(HashMap<CommandName, String>);
impl TestCatalogue {
    fn new(entries: &[(&str, &str)]) -> Self {
        Self(
            entries
                .iter()
                .map(|(k, v)| (CommandName::new(k).expect("valid command"), (*v).to_owned()))
                .collect(),
        )
    }
}
impl CommandCatalogue for TestCatalogue {
    fn label(&self, name: &CommandName) -> Option<String> {
        self.0.get(name).cloned()
    }
}

/// Simple wrapping layout that splits each logical line into chunks of `wrap_cols` bytes
/// (falling back to whole lines if a chunk lands mid-char) so `gj`/`gk` and scroll are testable.
struct WrappingLayout {
    lines: Vec<VisualLine>,
    vp_first: usize,
    vp_height: usize,
}

impl WrappingLayout {
    fn new(text: &str, wrap_width: usize, vp_height: usize) -> Self {
        let mut lines = Vec::new();
        let mut pos = 0;
        let bytes = text.as_bytes();
        while pos < text.len() {
            let nl = text[pos..].find('\n').map(|i| pos + i + 1);
            let line_end = nl.unwrap_or(text.len());
            let mut cur = pos;
            while cur < line_end {
                let mut next = (cur + wrap_width).min(line_end);
                while next < line_end && !text.is_char_boundary(next) {
                    next += 1;
                }
                if next == cur {
                    next = line_end;
                }
                lines.push(VisualLine {
                    start: cur,
                    end: next,
                });
                cur = next;
            }
            pos = line_end;
        }
        if lines.is_empty() || bytes.last() == Some(&b'\n') {
            lines.push(VisualLine {
                start: text.len(),
                end: text.len(),
            });
        }
        Self {
            lines,
            vp_first: 0,
            vp_height: vp_height.max(1),
        }
    }

    fn idx_of(&self, vl: VisualLine) -> usize {
        self.lines.iter().position(|&l| l == vl).unwrap_or(0)
    }
}

impl LayoutQuery for WrappingLayout {
    fn visual_line_at(&self, offset: usize) -> VisualLine {
        for &vl in &self.lines {
            if offset >= vl.start && offset < vl.end {
                return vl;
            }
        }
        *self.lines.last().expect("at least one visual line")
    }
    fn visual_line_above(&self, line: VisualLine) -> Option<VisualLine> {
        let idx = self.idx_of(line);
        idx.checked_sub(1).map(|i| self.lines[i])
    }
    fn visual_line_below(&self, line: VisualLine) -> Option<VisualLine> {
        let idx = self.idx_of(line);
        self.lines.get(idx + 1).copied()
    }
    fn x_of(&self, offset: usize) -> f32 {
        let vl = self.visual_line_at(offset);
        (offset.saturating_sub(vl.start)) as f32 * 8.0
    }
    fn offset_at_x(&self, line: VisualLine, x: f32) -> usize {
        let cols = (x.max(0.0) / 8.0).round() as usize;
        (line.start + cols).min(line.end)
    }
    fn viewport(&self) -> Viewport {
        let first = self.lines[self.vp_first.min(self.lines.len() - 1)];
        let last_idx = (self.vp_first + self.vp_height - 1).min(self.lines.len() - 1);
        Viewport {
            first,
            last: self.lines[last_idx],
        }
    }
    fn revealed(&self) -> Vec<Range<usize>> {
        Vec::new()
    }
}

struct Harness {
    engine: VimEngine,
    buffer: TextBuffer,
    document: Document,
    selection: Selection,
    layout: WrappingLayout,
    catalogue: TestCatalogue,
    diagnostics: Vec<Span>,
    read_only: bool,
    wrap_width: usize,
    vp_height: usize,
    ran_commands: Vec<String>,
    jumps: Vec<usize>,
    scrolls: Vec<VisualLine>,
    last_consumed: bool,
}

impl Harness {
    fn new(text: &str) -> Self {
        Self::with_config(text, VimConfig::default(), &[])
    }

    fn with_config(text: &str, config: VimConfig, cmds: &[(&str, &str)]) -> Self {
        let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
            panic!("test text is utf-8");
        };
        let document = parse(text);
        let wrap_width = 80;
        let vp_height = 6;
        let layout = WrappingLayout::new(text, wrap_width, vp_height);
        Self {
            engine: VimEngine::new(config),
            buffer,
            document,
            selection: Selection::caret(0),
            layout,
            catalogue: TestCatalogue::new(cmds),
            diagnostics: Vec::new(),
            read_only: false,
            wrap_width,
            vp_height,
            ran_commands: Vec::new(),
            jumps: Vec::new(),
            scrolls: Vec::new(),
            last_consumed: true,
        }
    }

    fn set_wrap(&mut self, wrap_width: usize, vp_height: usize) {
        self.wrap_width = wrap_width;
        self.vp_height = vp_height;
        self.layout = WrappingLayout::new(&self.buffer.text(), wrap_width, vp_height);
    }

    fn feed(&mut self, input: Input) -> Vec<Effect> {
        let ctx = Context {
            text: &self.buffer,
            document: &self.document,
            selection: self.selection,
            layout: &self.layout,
            commands: &self.catalogue,
            diagnostics: &self.diagnostics,
            note: NoteId(1),
            read_only: self.read_only,
        };
        let eng = std::mem::take(&mut self.engine);
        let StepOutcome {
            mut engine,
            effects,
            consumed,
        } = eng.step(input, &ctx);
        self.last_consumed = consumed;
        for effect in &effects {
            let applied = match effect {
                Effect::Buffer(BufferEffect::Replace(edits)) => self
                    .buffer
                    .replace_ranges(edits)
                    .expect("engine emits valid replace_ranges"),
                Effect::Buffer(BufferEffect::OpenUndoSession) => {
                    self.buffer.open_session().expect("open undo session");
                    Vec::new()
                }
                Effect::Buffer(BufferEffect::CloseUndoSession) => {
                    self.buffer.close_session().expect("close undo session");
                    Vec::new()
                }
                Effect::Buffer(BufferEffect::Undo) => self.buffer.undo().unwrap_or_default(),
                Effect::Buffer(BufferEffect::Redo) => self.buffer.redo().unwrap_or_default(),
                Effect::Select(sel) => {
                    sel.ranges(&self.buffer)
                        .expect("engine emits grapheme-aligned selection");
                    self.selection = *sel;
                    Vec::new()
                }
                Effect::Scroll { first } => {
                    self.scrolls.push(*first);
                    self.layout.vp_first = self.layout.idx_of(*first);
                    Vec::new()
                }
                Effect::Jump(loc) => {
                    let target = anthology_vim::snap_grapheme(&self.buffer, loc.offset);
                    self.selection = Selection::caret(target);
                    self.jumps.push(target);
                    Vec::new()
                }
                Effect::Run(inv) => {
                    self.ran_commands.push(inv.name.as_str().to_owned());
                    Vec::new()
                }
            };
            if !applied.is_empty() {
                let text = self.buffer.text();
                self.document = parse(&text);
                self.layout = WrappingLayout::new(&text, self.wrap_width, self.vp_height);
                engine = engine.edited(&applied);
            }
        }
        self.engine = engine;
        effects
    }

    fn key(&mut self, ch: char) -> Vec<Effect> {
        self.feed(Input::Key(Key::char(ch).expect("valid char key")))
    }

    fn keys(&mut self, seq: &str) {
        for ch in seq.chars() {
            self.key(ch);
        }
    }

    fn ctrl(&mut self, ch: char) -> Vec<Effect> {
        self.feed(Input::Key(
            Key::new(KeyCode::Char(ch), Modifiers::CTRL).expect("ctrl key"),
        ))
    }

    fn esc(&mut self) -> Vec<Effect> {
        self.feed(Input::Key(
            Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc"),
        ))
    }

    fn enter(&mut self) -> Vec<Effect> {
        self.feed(Input::Key(
            Key::new(KeyCode::Enter, Modifiers::NONE).expect("enter"),
        ))
    }

    fn text(&mut self, s: &str) -> Vec<Effect> {
        self.feed(Input::Text(s.to_owned()))
    }
}

#[test]
fn esc_priority_stack_and_aliases_and_level7_handoff() {
    let cfg = VimConfig {
        clear_search_on_esc: true,
        ..VimConfig::default()
    };
    let mut h = Harness::with_config("foo bar foo\n", cfg, &[]);

    // Search sets highlight active
    h.keys("/foo");
    h.enter();
    assert!(h.engine.search_highlight_active());

    // Enter Visual, then start pending `g` prefix:
    // Esc #1 cancels pending prefix (level 4), staying in Visual
    h.keys("vg");
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert!(!h.engine.pending().is_empty());
    h.ctrl('['); // Ctrl-[ alias
    assert!(h.last_consumed);
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert!(h.engine.pending().is_empty());
    assert!(h.engine.search_highlight_active());

    // Esc #2 exits Visual to Normal (level 5), preserving search highlight
    h.ctrl('c'); // Ctrl-C alias
    assert!(h.last_consumed);
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert!(h.engine.search_highlight_active());

    // Esc #3 clears search highlight (level 6)
    h.esc();
    assert!(h.last_consumed);
    assert!(!h.engine.search_highlight_active());

    // Esc #4 in idle Normal returns consumed = false for app Level 7 (Back to current)
    let effs = h.esc();
    assert!(!h.last_consumed);
    assert!(effs.is_empty());
}

#[test]
fn logical_and_visual_vertical_motions_preserve_sticky_columns_and_goal_x() {
    // Logical j/k with sticky grapheme column across multi-byte UTF-8 and short middle line
    let mut h = Harness::new("€abc\nx\n€def\n");
    h.keys("ll"); // col 2 ('b')
    assert_eq!(h.selection.head, "€a".len());
    h.key('j'); // short line "x", clamped to 'x' (col 0)
    assert_eq!(h.selection.head, "€abc\n".len());
    h.key('j'); // restores col 2 ('e' in "€def")!
    assert_eq!(h.selection.head, "€abc\nx\n€d".len());

    // Visual gj/gk on a soft-wrapped single logical line
    let mut h2 = Harness::new("0123456789abcdef\n");
    h2.set_wrap(6, 4);
    h2.keys("lll"); // offset 3 on visual line 0 (0..6)
    assert_eq!(h2.selection.head, 3);
    h2.keys("gj"); // offset 9 on visual line 1 (6..12)
    assert_eq!(h2.selection.head, 9);
    h2.keys("gj"); // offset 15 on visual line 2 (12..17)
    assert_eq!(h2.selection.head, 15);
    h2.keys("gk"); // back to offset 9
    assert_eq!(h2.selection.head, 9);
}

#[test]
fn core_motions_viewport_scroll_and_operators() {
    let mut h = Harness::new("  hello (world)!\nsecond line\nthird line\nfourth line\n");
    h.key('^');
    assert_eq!(h.selection.head, 2);
    h.keys("f(");
    assert_eq!(h.selection.head, 8);
    h.key('%');
    assert_eq!(h.selection.head, 14);
    h.key('0');
    assert_eq!(h.selection.head, 0);

    // 2dd deletes first two lines
    h.keys("2dd");
    assert_eq!(h.buffer.text(), "third line\nfourth line\n");

    // u restores, Ctrl-R redoes
    h.key('u');
    assert_eq!(
        h.buffer.text(),
        "  hello (world)!\nsecond line\nthird line\nfourth line\n"
    );
    h.ctrl('r');
    assert_eq!(h.buffer.text(), "third line\nfourth line\n");

    // Scroll & viewport commands emit Scroll / move caret
    h.keys("zz");
    assert!(!h.scrolls.is_empty());
    h.ctrl('d');
    assert!(h.scrolls.len() >= 2);
    h.key('L');
    assert!(h.selection.head > 0);
}

#[test]
fn anthology_text_objects_ih_ah_math_link_code() {
    // Preamble + empty/blank-only heading + populated heading with trailing blank
    let md = "pre\n# Empty\n\n# Pop\nbody\n\n# Next\nok\n";
    let mut h = Harness::new(md);

    // In preamble: dih and dah are no-ops
    h.keys("dih");
    assert_eq!(h.buffer.text(), md);
    h.keys("dah");
    assert_eq!(h.buffer.text(), md);

    // On "# Empty\n\n": dih is a no-op (only blank line), dah deletes heading + blank line
    h.key('j');
    h.keys("dih");
    assert_eq!(h.buffer.text(), md);
    h.keys("dah");
    assert_eq!(h.buffer.text(), "pre\n# Pop\nbody\n\n# Next\nok\n");

    // On "# Pop\nbody\n\n": dih deletes "body\n" leaving the trailing blank line intact!
    h.keys("dih");
    assert_eq!(h.buffer.text(), "pre\n# Pop\n\n# Next\nok\n");

    // Inline math & link: inside span + seek forward on same line only
    let mut h2 = Harness::new("no math here\nx $a+b$ and [lbl](t.md)\n");
    // On line 0, di$ must NOT jump to line 1!
    h2.keys("di$");
    assert_eq!(h2.buffer.text(), "no math here\nx $a+b$ and [lbl](t.md)\n");
    // On line 1 at col 0 ('x'), di$ seeks forward on the same line to `$a+b$`
    h2.key('j');
    h2.keys("di$");
    assert_eq!(h2.buffer.text(), "no math here\nx $$ and [lbl](t.md)\n");
    // Seek forward on same line to `[lbl](t.md)` and delete inner label
    h2.keys("dil");
    assert_eq!(h2.buffer.text(), "no math here\nx $$ and [](t.md)\n");

    // Fenced code ic / ac
    let mut h3 = Harness::new("```\nlet x = 1;\n```\nafter\n");
    h3.key('j');
    h3.keys("dic");
    assert_eq!(h3.buffer.text(), "```\n```\nafter\n");
    h3.keys("dac");
    assert_eq!(h3.buffer.text(), "after\n");
}

#[test]
fn counted_structural_jumps_clamp_to_last_or_first_target() {
    let md = "# H1\n$a$\n# H2\n$b$\n# H3\n";
    let mut h = Harness::new(md);
    // 5]] clamps to H3 (the last heading)
    h.keys("5]]");
    assert_eq!(h.selection.head, md.find("# H3").expect("H3"));
    // Another ]] is a no-op
    let before = h.selection.head;
    h.keys("]]");
    assert_eq!(h.selection.head, before);
    // 10[[ clamps to H1 (the first heading)
    h.keys("10[[");
    assert_eq!(h.selection.head, 0);

    // Diagnostics ]d / [d clamping
    h.diagnostics = vec![Span::new(5, 8), Span::new(14, 17)];
    h.keys("3]d");
    assert_eq!(h.selection.head, 14);
    h.keys("3[d");
    assert_eq!(h.selection.head, 5);
}

#[test]
fn registers_separate_vs_unnamedplus_and_black_hole() {
    let mut h = Harness::new("one\ntwo\nthree\n");
    // Yank line 1 into system clipboard `"+yy`
    h.keys("\"+yy");
    assert_eq!(h.engine.registers().system().expect("sys").text, "one\n");
    assert!(h.engine.registers().unnamed().is_none());

    // Delete line 1 into unnamed `dd` — does NOT clobber system clipboard!
    h.keys("dd");
    assert_eq!(
        h.engine.registers().unnamed().expect("unnamed").text,
        "one\n"
    );
    assert_eq!(h.engine.registers().system().expect("sys").text, "one\n");

    // Black-hole delete `"_dd` does NOT overwrite unnamed register!
    h.keys("\"_dd");
    assert_eq!(h.buffer.text(), "three\n");
    assert_eq!(
        h.engine.registers().unnamed().expect("unnamed").text,
        "one\n"
    );

    // `unnamedplus` syncs `""` and `"+`
    let cfg = VimConfig {
        clipboard: ClipboardMode::UnnamedPlus,
        ..VimConfig::default()
    };
    let mut h2 = Harness::with_config("alpha\nbeta\n", cfg, &[]);
    h2.keys("dd");
    assert_eq!(h2.engine.registers().system().expect("sys").text, "alpha\n");
}

#[test]
fn jumplist_ctrl_o_and_ctrl_i_roundtrip() {
    let mut h = Harness::new("line1\nline2\nline3\n");
    h.key('G'); // jump from 0 to line3 (12)
    assert_eq!(h.selection.head, 12);
    h.ctrl('o'); // back to 0
    assert_eq!(h.selection.head, 0);
    h.ctrl('i'); // forward to 12
    assert_eq!(h.selection.head, 12);
}

#[test]
fn semantic_dot_repeat_insert_operator_and_yank_preservation() {
    let mut h = Harness::new("foo bar baz\n");
    // Insert session -> 1 undo step, repeatable via `.`, preserved across `yy`
    h.key('i');
    h.text("hi ");
    h.esc();
    assert_eq!(h.buffer.text(), "hi foo bar baz\n");
    h.keys("yy"); // non-mutating: must not clobber `.`
    h.key('.');
    assert_eq!(h.buffer.text(), "hi hi foo bar baz\n");
    h.key('u');
    assert_eq!(h.buffer.text(), "hi foo bar baz\n");

    // `diw` + `.`
    let mut h2 = Harness::new("alpha beta gamma\n");
    h2.keys("diw");
    assert_eq!(h2.buffer.text(), " beta gamma\n");
    h2.key('w');
    h2.key('.');
    assert_eq!(h2.buffer.text(), "  gamma\n");
}

#[test]
fn substitute_confirm_keeps_accepted_replacements_on_esc_as_one_undo_step() {
    let mut h = Harness::new("cat dog cat bird cat\n");
    h.keys(":%s/cat/fox/gc");
    h.enter();
    assert!(h.engine.confirm_active());
    assert!(h.buffer.is_session_open());
    h.key('y'); // accept 1st
    h.key('n'); // skip 2nd
    h.esc(); // quit confirm prompt, keeping 1st replacement
    assert!(!h.engine.confirm_active());
    assert!(!h.buffer.is_session_open());
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert_eq!(h.buffer.text(), "fox dog cat bird cat\n");
    // Single undo reverts it cleanly
    h.key('u');
    assert_eq!(h.buffer.text(), "cat dog cat bird cat\n");
}

#[test]
fn toml_config_leader_keymaps_which_key_and_validation() {
    let toml = r#"
[vim]
enabled = true
leader = "<Space>"
clipboard = "unnamedplus"
clear_search_on_esc = true
timeout_ms = 400

[vim.maps.normal]
"<leader>a" = "agenda.toggle"
"<leader>tt" = "task.toggle"
j = "gj"
j = "gj"
"#;
    let cat = TestCatalogue::new(&[
        ("agenda.toggle", "Toggle Agenda"),
        ("task.toggle", "Toggle Task"),
    ]);
    let loaded = VimConfig::parse_toml(toml, Some(&cat)).expect("valid toml");
    assert!(loaded.config.enabled);
    assert_eq!(loaded.config.clipboard, ClipboardMode::UnnamedPlus);
    assert!(loaded.config.clear_search_on_esc);
    assert_eq!(loaded.config.timeout_ms, 400);
    assert_eq!(loaded.warnings.len(), 1); // duplicate `j` warning

    // Unknown command rejected
    let bad = "[vim.maps.normal]\n\"<leader>z\" = \"no.such_cmd\"\n";
    assert_eq!(
        VimConfig::parse_toml(bad, Some(&cat)),
        Err(ConfigError::UnknownCommand("no.such_cmd".to_owned()))
    );

    // Which-key continuations and command execution
    let mut h = Harness::with_config(
        "- [ ] item\n",
        loaded.config,
        &[
            ("agenda.toggle", "Toggle Agenda"),
            ("task.toggle", "Toggle Task"),
        ],
    );
    h.key(' ');
    assert_eq!(h.engine.pending().len(), 1);
    let ctx = Context {
        text: &h.buffer,
        document: &h.document,
        selection: h.selection,
        layout: &h.layout,
        commands: &h.catalogue,
        diagnostics: &h.diagnostics,
        note: NoteId(1),
        read_only: false,
    };
    let conts = h.engine.continuations(&ctx);
    assert!(conts.iter().any(|c| c.label == "Toggle Agenda"));
    h.key('a');
    assert_eq!(h.ran_commands, vec!["agenda.toggle"]);
    assert!(h.engine.pending().is_empty());

    // Timeout clears unfinished pending sequence
    h.key(' ');
    assert!(!h.engine.pending().is_empty());
    h.feed(Input::Timeout);
    assert!(h.engine.pending().is_empty());
}

fn any_input() -> impl Strategy<Value = Input> {
    prop_oneof![
        8 => prop::sample::select(&[
            'h', 'j', 'k', 'l', 'w', 'b', 'e', '0', '^', '$', 'v', 'V',
            'i', 'a', 'A', 'o', 'd', 'c', 'y', 'x', 'X', 'p', 'u', '.',
            'g', ']', '[', 'z', '1', '2', '~', ':', '/',
        ][..]).prop_map(|c| Input::Key(Key::char(c).expect("char"))),
        2 => Just(Input::Key(Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc"))),
        1 => Just(Input::Key(Key::new(KeyCode::Char('r'), Modifiers::CTRL).expect("C-r"))),
        1 => Just(Input::Key(Key::new(KeyCode::Char('v'), Modifiers::CTRL).expect("C-v"))),
        1 => Just(Input::Key(Key::new(KeyCode::Enter, Modifiers::NONE).expect("enter"))),
        2 => prop::sample::select(&["a", "€", "é", " "][..]).prop_map(|s| Input::Text((*s).to_owned())),
        1 => Just(Input::Timeout),
    ]
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn random_keystrokes_preserve_grapheme_safety_and_clean_esc_recovery(
        inputs in prop::collection::vec(any_input(), 1..40),
        read_only in any::<bool>(),
    ) {
        let mut h = Harness::new("# Title\r\n€a $x+1$ [link](b.md)\r\n\r\n```\ncode\n```\n");
        h.read_only = read_only;
        for input in inputs {
            let effects = h.feed(input);
            if read_only {
                prop_assert!(
                    effects.iter().all(|e| !matches!(e, Effect::Buffer(_))),
                    "read-only mode emitted buffer effect: {effects:?}"
                );
            }
            prop_assert!(h.buffer.is_grapheme_boundary(h.selection.anchor));
            prop_assert!(h.buffer.is_grapheme_boundary(h.selection.head));
        }
        // Pressing Esc at most 4 times always returns to idle Normal with closed undo session
        for _ in 0..4 {
            h.esc();
        }
        prop_assert_eq!(h.engine.mode(), Mode::Normal);
        prop_assert!(!h.engine.undo_session_open());
        prop_assert!(!h.buffer.is_session_open());
        prop_assert!(h.engine.pending().is_empty());
    }
}
