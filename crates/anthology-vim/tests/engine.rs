use std::collections::HashMap;
use std::ops::Range;

use anthology_parse::{Document, Span, parse};
use anthology_text::{
    AppliedEdit, Bias, INDENT, Loaded, Selection, TextBuffer, VisualKind, map_offset,
};
use anthology_vim::{
    BufferEffect, ClipboardMode, CommandCatalogue, CommandName, ConfigError, ConfirmState, Context,
    Effect, Engine, Input, Key, KeyCode, LayoutQuery, Mode, Modifiers, NoteId, StepOutcome,
    Viewport, VimConfig, VimEngine, VisualLine,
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
                Effect::Buffer(BufferEffect::Undo) => {
                    let undone = self.buffer.undo();
                    self.caret_to_earliest_change(undone)
                }
                Effect::Buffer(BufferEffect::Redo) => {
                    let redone = self.buffer.redo();
                    self.caret_to_earliest_change(redone)
                }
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
                Effect::OpenFile { .. } => Vec::new(),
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

    fn caret_to_earliest_change(&mut self, applied: Option<Vec<AppliedEdit>>) -> Vec<AppliedEdit> {
        let Some(applied) = applied else {
            return Vec::new();
        };
        let caret = applied
            .iter()
            .enumerate()
            .map(|(i, edit)| map_offset(&applied[i + 1..], edit.inserted.start, Bias::Before))
            .min()
            .unwrap_or(self.selection.head);
        self.selection = Selection::caret(anthology_vim::snap_grapheme(&self.buffer, caret));
        applied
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

    h.keys("/foo");
    h.enter();
    assert!(h.engine.search_highlight_active());

    h.keys("vg");
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert!(!h.engine.pending().is_empty());
    h.ctrl('[');
    assert!(h.last_consumed);
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert!(h.engine.pending().is_empty());
    assert!(h.engine.search_highlight_active());

    h.ctrl('c');
    assert!(h.last_consumed);
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert!(h.engine.search_highlight_active());

    h.esc();
    assert!(h.last_consumed);
    assert!(!h.engine.search_highlight_active());

    let effs = h.esc();
    assert!(!h.last_consumed);
    assert!(effs.is_empty());
}

#[test]
fn logical_and_visual_vertical_motions_preserve_sticky_columns_and_goal_x() {
    let mut h = Harness::new("€abc\nx\n€def\n");
    h.keys("ll");
    assert_eq!(h.selection.head, "€a".len());
    h.key('j');
    assert_eq!(h.selection.head, "€abc\n".len());
    h.key('j');
    assert_eq!(h.selection.head, "€abc\nx\n€d".len());

    let mut h2 = Harness::new("0123456789abcdef\n");
    h2.set_wrap(6, 4);
    h2.keys("lll");
    assert_eq!(h2.selection.head, 3);
    h2.keys("gj");
    assert_eq!(h2.selection.head, 9);
    h2.keys("gj");
    assert_eq!(h2.selection.head, 15);
    h2.keys("gk");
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

    h.keys("2dd");
    assert_eq!(h.buffer.text(), "third line\nfourth line\n");

    h.key('u');
    assert_eq!(
        h.buffer.text(),
        "  hello (world)!\nsecond line\nthird line\nfourth line\n"
    );
    h.ctrl('r');
    assert_eq!(h.buffer.text(), "third line\nfourth line\n");

    h.keys("zz");
    assert!(!h.scrolls.is_empty());
    h.ctrl('d');
    assert!(h.scrolls.len() >= 2);
    h.key('L');
    assert!(h.selection.head > 0);
}

#[test]
fn anthology_text_objects_ih_ah_math_link_code() {
    let md = "pre\n# Empty\n\n# Pop\nbody\n\n# Next\nok\n";
    let mut h = Harness::new(md);

    h.keys("dih");
    assert_eq!(h.buffer.text(), md);
    h.keys("dah");
    assert_eq!(h.buffer.text(), md);

    h.key('j');
    h.keys("dih");
    assert_eq!(h.buffer.text(), md);
    h.keys("dah");
    assert_eq!(h.buffer.text(), "pre\n# Pop\nbody\n\n# Next\nok\n");

    h.keys("dih");
    assert_eq!(h.buffer.text(), "pre\n# Pop\n\n# Next\nok\n");

    let mut h2 = Harness::new("no math here\nx $a+b$ and [lbl](t.md)\n");

    h2.keys("di$");
    assert_eq!(h2.buffer.text(), "no math here\nx $a+b$ and [lbl](t.md)\n");

    h2.key('j');
    h2.keys("di$");
    assert_eq!(h2.buffer.text(), "no math here\nx $$ and [lbl](t.md)\n");

    h2.keys("dil");
    assert_eq!(h2.buffer.text(), "no math here\nx $$ and [](t.md)\n");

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

    h.keys("5]]");
    assert_eq!(h.selection.head, md.find("# H3").expect("H3"));

    let before = h.selection.head;
    h.keys("]]");
    assert_eq!(h.selection.head, before);

    h.keys("10[[");
    assert_eq!(h.selection.head, 0);

    h.diagnostics = vec![Span::new(5, 8), Span::new(14, 17)];
    h.keys("3]d");
    assert_eq!(h.selection.head, 14);
    h.keys("3[d");
    assert_eq!(h.selection.head, 5);
}

#[test]
fn registers_separate_vs_unnamedplus_and_black_hole() {
    let mut h = Harness::new("one\ntwo\nthree\n");

    h.keys("\"+yy");
    assert_eq!(h.engine.registers().system().expect("sys").text, "one\n");
    assert!(h.engine.registers().unnamed().is_none());

    h.keys("dd");
    assert_eq!(
        h.engine.registers().unnamed().expect("unnamed").text,
        "one\n"
    );
    assert_eq!(h.engine.registers().system().expect("sys").text, "one\n");

    h.keys("\"_dd");
    assert_eq!(h.buffer.text(), "three\n");
    assert_eq!(
        h.engine.registers().unnamed().expect("unnamed").text,
        "one\n"
    );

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
    h.key('G');
    assert_eq!(h.selection.head, 12);
    h.ctrl('o');
    assert_eq!(h.selection.head, 0);
    h.ctrl('i');
    assert_eq!(h.selection.head, 12);
}

#[test]
fn semantic_dot_repeat_insert_operator_and_yank_preservation() {
    let mut h = Harness::new("foo bar baz\n");

    h.key('i');
    h.text("hi ");
    h.esc();
    assert_eq!(h.buffer.text(), "hi foo bar baz\n");
    h.keys("yy");
    h.key('.');
    assert_eq!(h.buffer.text(), "hi hi foo bar baz\n");
    h.key('u');
    assert_eq!(h.buffer.text(), "hi foo bar baz\n");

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
    h.key('y');
    h.key('n');
    h.esc();
    assert!(!h.engine.confirm_active());
    assert!(!h.buffer.is_session_open());
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert_eq!(h.buffer.text(), "fox dog cat bird cat\n");

    h.key('u');
    assert_eq!(h.buffer.text(), "cat dog cat bird cat\n");
}

#[test]
fn substitute_confirm_unequal_lengths_does_not_double_shift() {
    let mut h_longer = Harness::new("a x a x a\n");
    h_longer.keys(":%s/a/long/gc");
    h_longer.enter();
    h_longer.key('y');
    h_longer.key('n');
    h_longer.key('y');
    assert!(!h_longer.engine.confirm_active());
    assert_eq!(h_longer.buffer.text(), "long x a x long\n");

    let mut h_shorter = Harness::new("hello x hello x hello\n");
    h_shorter.keys(":%s/hello/h/gc");
    h_shorter.enter();
    h_shorter.key('y');
    h_shorter.key('y');
    h_shorter.key('l');
    assert!(!h_shorter.engine.confirm_active());
    assert_eq!(h_shorter.buffer.text(), "h x h x h\n");
}

#[test]
fn dollar_operators_preserve_line_breaks() {
    let mut h1 = Harness::new("alpha beta\ngamma\n");
    h1.keys("wd$");
    assert_eq!(h1.buffer.text(), "alpha \ngamma\n");

    let mut h2 = Harness::new("alpha beta\ngamma\n");
    h2.keys("wc$");
    h2.text("Z");
    h2.esc();
    assert_eq!(h2.buffer.text(), "alpha Z\ngamma\n");

    let mut h3 = Harness::new("alpha beta\ngamma\n");
    h3.keys("wy$");
    assert_eq!(
        h3.engine.registers().unnamed().expect("unnamed").text,
        "beta"
    );
    assert_eq!(h3.buffer.text(), "alpha beta\ngamma\n");
}

#[test]
fn shorthand_deletes_respect_selected_register_and_esc_cancels_register() {
    let mut h = Harness::new("abcdef\n");
    h.keys("\"+x");
    assert_eq!(h.buffer.text(), "bcdef\n");
    assert_eq!(h.engine.registers().system().expect("sys").text, "a");

    h.keys("\"_x");
    assert_eq!(h.buffer.text(), "cdef\n");
    assert_eq!(h.engine.registers().system().expect("sys").text, "a");

    h.key('l');
    h.keys("\"+X");
    assert_eq!(h.buffer.text(), "def\n");
    assert_eq!(h.engine.registers().system().expect("sys").text, "c");

    h.keys("\"+D");
    assert_eq!(h.buffer.text(), "\n");
    assert_eq!(h.engine.registers().system().expect("sys").text, "def");

    let mut h2 = Harness::new("xyz\n");
    h2.keys("\"_D");
    assert_eq!(h2.buffer.text(), "\n");
    assert!(h2.engine.registers().unnamed().is_none());

    let mut h3 = Harness::new("hello\n");
    h3.keys("\"+C");
    h3.text("world");
    h3.esc();
    assert_eq!(h3.buffer.text(), "world\n");
    assert_eq!(h3.engine.registers().system().expect("sys").text, "hello");

    let mut h4 = Harness::new("abc\n");
    h4.keys("\"+");
    h4.esc();
    assert!(h4.last_consumed);
    h4.key('x');
    assert_eq!(h4.engine.registers().unnamed().expect("unnamed").text, "a");
    assert!(h4.engine.registers().system().is_none());
}

#[test]
fn multi_key_insert_keymap_esc_mismatch_and_timeout_replay() {
    let toml = r#"
[vim]
enabled = true

[vim.maps.insert]
jj = "<Esc>"

[vim.maps.normal]
"=" = "agenda.toggle"
"#;
    let cat = TestCatalogue::new(&[("agenda.toggle", "Toggle Agenda")]);
    let loaded = VimConfig::parse_toml(toml, Some(&cat)).expect("valid toml");

    let mut h = Harness::with_config("hi\n", loaded.config, &[("agenda.toggle", "Toggle Agenda")]);
    h.key('=');
    assert_eq!(h.ran_commands, vec!["agenda.toggle"]);

    h.key('A');
    assert_eq!(h.engine.mode(), Mode::Insert);
    h.keys("jj");
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert!(!h.buffer.is_session_open());
    assert_eq!(h.buffer.text(), "hi\n");

    h.key('A');
    h.keys("ja");
    assert_eq!(h.engine.mode(), Mode::Insert);
    assert_eq!(h.buffer.text(), "hija\n");
    h.key('j');
    h.feed(Input::Timeout);
    assert_eq!(h.buffer.text(), "hijaj\n");
    h.esc();
    assert_eq!(h.engine.mode(), Mode::Normal);
}

#[test]
fn insert_tab_types_the_editor_indent_and_dot_repeats_it() {
    let tab = Input::Key(Key::new(KeyCode::Tab, Modifiers::NONE).expect("tab"));
    let mut h = Harness::new("a\nb\n");
    h.key('i');
    h.feed(tab.clone());
    h.esc();
    assert_eq!(h.buffer.text(), format!("{INDENT}a\nb\n"));
    h.keys("j0.");
    assert_eq!(h.buffer.text(), format!("{INDENT}a\n{INDENT}b\n"));

    let toml = "[vim.maps.insert]\n\"<Tab>\" = \"<Esc>\"\n";
    let loaded = VimConfig::parse_toml(toml, None).expect("valid toml");
    let mut h = Harness::with_config("a\n", loaded.config, &[]);
    h.key('i');
    h.feed(tab);
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert_eq!(h.buffer.text(), "a\n");
}

#[test]
fn pending_change_template_does_not_leak_across_yw_or_read_only_dw() {
    let mut h = Harness::new("one two three\n");
    h.keys("yw");
    h.key('i');
    h.text("hi ");
    h.esc();
    assert_eq!(h.buffer.text(), "hi one two three\n");
    assert_eq!(h.selection.head, 2);
    h.key('.');
    assert_eq!(h.buffer.text(), "hihi  one two three\n");

    let mut h2 = Harness::new("one two three\n");
    h2.read_only = true;
    h2.keys("dw");
    h2.read_only = false;
    h2.key('i');
    h2.text("ok ");
    h2.esc();
    assert_eq!(h2.buffer.text(), "ok one two three\n");
    assert_eq!(h2.selection.head, 2);
    h2.key('.');
    assert_eq!(h2.buffer.text(), "okok  one two three\n");
}

#[test]
fn post_edit_carets_for_o_counted_r_dot_and_unicode_toggle_case() {
    let mut h1 = Harness::new("abc");
    h1.key('o');
    h1.text("def");
    h1.esc();
    assert_eq!(h1.buffer.text(), "abc\ndef");

    let mut h2 = Harness::new("😀😀😀😀\n");
    h2.keys("2ra");
    assert_eq!(h2.buffer.text(), "aa😀😀\n");
    assert_eq!(h2.selection.head, 1);
    h2.key('l');
    h2.key('.');
    assert_eq!(h2.buffer.text(), "aaaa\n");

    let mut h3 = Harness::new("İx\n");
    h3.key('~');
    assert_eq!(h3.buffer.text(), "i\u{307}x\n");
    assert_eq!(h3.selection.head, "i\u{307}".len());

    let mut h4 = Harness::new("İ\n");
    h4.key('~');
    assert_eq!(h4.buffer.text(), "i\u{307}\n");
    assert_eq!(h4.selection.head, 0);
}

#[test]
fn normal_word_motion_clamps_inside_last_word() {
    let mut h = Harness::new("alpha beta");
    h.key('w');
    assert_eq!(h.selection.head, 6);
    h.key('w');
    assert_eq!(h.selection.head, 9);
    assert!(h.buffer.is_grapheme_boundary(h.selection.head));

    let mut h2 = Harness::new("alpha €");
    h2.key('W');
    assert_eq!(h2.selection.head, 6);
    h2.key('W');
    assert_eq!(h2.selection.head, 6);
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
    assert_eq!(loaded.warnings.len(), 1);

    let bad = "[vim.maps.normal]\n\"<leader>z\" = \"no.such_cmd\"\n";
    assert_eq!(
        VimConfig::parse_toml(bad, Some(&cat)),
        Err(ConfigError::UnknownCommand("no.such_cmd".to_owned()))
    );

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

    h.key(' ');
    assert!(!h.engine.pending().is_empty());
    h.feed(Input::Timeout);
    assert!(h.engine.pending().is_empty());
}

#[test]
fn undo_and_redo_of_several_edits_put_the_caret_at_the_first_of_them() {
    let text = "one cat\ntwo cat\nsix cat\nend\n";
    let mut h = Harness::new(text);
    h.keys(":%s/cat/mouse/g");
    h.enter();
    let replaced = text.replace("cat", "mouse");
    assert_eq!(h.buffer.text(), replaced);
    for (key, expected) in [('u', text), ('r', &replaced)] {
        h.selection = Selection::caret(h.buffer.text().len() - 2);
        let applied = if key == 'u' { h.key(key) } else { h.ctrl(key) };
        assert_eq!(applied.len(), 1);
        assert_eq!(h.buffer.text(), expected);
        assert_eq!(h.selection, Selection::caret("one ".len()));
    }
}

const CRLF_NOTE: &str = "# Title\r\n€a $x+1$ [link](b.md)\r\n\r\n```\ncode\n```\n";

#[test]
fn undo_and_redo_put_the_caret_at_the_earliest_change() {
    let mut h = Harness::new(CRLF_NOTE);
    h.keys("lxw");
    assert_eq!(h.selection, Selection::caret("#Title\r\n".len()));
    h.key('u');
    assert_eq!(h.buffer.text(), CRLF_NOTE);
    assert_eq!(h.selection, Selection::caret(1));
    h.keys("ww");
    assert_eq!(h.selection, Selection::caret("# Title\r\n".len()));
    h.ctrl('r');
    assert_eq!(h.buffer.text(), CRLF_NOTE.replacen("# ", "#", 1));
    assert_eq!(h.selection, Selection::caret(1));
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
        let mut h = Harness::new(CRLF_NOTE);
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

        for _ in 0..4 {
            h.esc();
        }
        prop_assert_eq!(h.engine.mode(), Mode::Normal);
        prop_assert!(!h.engine.undo_session_open());
        prop_assert!(!h.buffer.is_session_open());
        prop_assert!(h.engine.pending().is_empty());
    }
}

#[test]
fn enter_visual_starts_visual_from_normal_visual_and_operator_pending_only() {
    let span = Selection {
        anchor: 6,
        head: 9,
        kind: anthology_text::SelectionKind::Exclusive,
    };
    let visual = |kind| Selection {
        kind: anthology_text::SelectionKind::Visual(kind),
        ..span
    };
    let mut h = Harness::new("alpha beta\ngamma\n");
    assert_eq!(
        h.engine.enter_visual(VisualKind::Char, span),
        Some(visual(VisualKind::Char))
    );
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert_eq!(
        h.engine.enter_visual(VisualKind::Line, span),
        Some(visual(VisualKind::Line))
    );
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Line));

    let mut h = Harness::new("alpha beta\ngamma\n");
    h.keys("2d");
    assert_eq!(h.engine.mode(), Mode::OperatorPending);
    h.selection = h
        .engine
        .enter_visual(VisualKind::Char, span)
        .expect("operator-pending accepts visual entry");
    assert_eq!(h.engine.mode(), Mode::Visual(VisualKind::Char));
    assert!(h.engine.pending().is_empty());
    h.key('d');
    assert_eq!(h.buffer.text(), "alpha \ngamma\n");
    assert_eq!(h.engine.mode(), Mode::Normal);

    for entry in ["i", ":", "/", "R"] {
        let mut h = Harness::new("alpha beta\n");
        h.keys(entry);
        let before = h.engine.mode();
        assert_eq!(
            h.engine.enter_visual(VisualKind::Char, span),
            None,
            "{entry}"
        );
        assert_eq!(h.engine.mode(), before, "{entry}");
    }

    let mut h = Harness::new("alpha beta\n");
    h.engine.set_confirm_state(Some(ConfirmState {
        pattern: "a".to_owned(),
        replacement: "b".to_owned(),
        ignore_case: false,
        remaining: vec![Range { start: 0, end: 1 }],
    }));
    assert_eq!(h.engine.enter_visual(VisualKind::Char, span), None);
    assert_eq!(h.engine.mode(), Mode::Normal);
}

#[test]
fn leave_visual_returns_to_normal_with_a_caret_only_from_visual() {
    for entry in ["v", "V", "vi"] {
        let mut h = Harness::new("alpha beta\n");
        h.keys(entry);
        assert!(matches!(h.engine.mode(), Mode::Visual(_)), "{entry}");
        assert_eq!(
            h.engine.leave_visual(4),
            Some(Selection::caret(4)),
            "{entry}"
        );
        assert_eq!(h.engine.mode(), Mode::Normal, "{entry}");
        assert!(h.engine.pending().is_empty(), "{entry}");
    }
    for entry in ["", "d", "i", "R", ":", "/"] {
        let mut h = Harness::new("alpha beta\n");
        h.keys(entry);
        let before = h.engine.mode();
        assert_eq!(h.engine.leave_visual(4), None, "{entry}");
        assert_eq!(h.engine.mode(), before, "{entry}");
    }
}

#[test]
fn esc_from_insert_and_replace_steps_back_one_cluster_for_all_aliases() {
    let exit_keys = [
        Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc"),
        Key::new(KeyCode::Char('['), Modifiers::CTRL).expect("ctrl-["),
        Key::new(KeyCode::Char('c'), Modifiers::CTRL).expect("ctrl-c"),
    ];
    let cases = [
        ("foo", 3, 2),
        ("foo", 2, 1),
        ("foo", 1, 0),
        ("foo", 0, 0),
        ("", 0, 0),
        ("a\n\nb", 2, 2),
        ("a\nb", 2, 2),
        ("日本", 6, 3),
        ("日本", 3, 0),
        ("e\u{0301}", 3, 0),
        ("ae\u{0301}", 4, 1),
        ("e\u{0301}x", 3, 0),
        ("ab\r\nc", 4, 4),
        ("ab\r\nc", 5, 4),
        ("ab\r\n", 4, 4),
        ("a\n日", 5, 2),
    ];

    for (text, start, expected) in cases {
        for exit in exit_keys {
            let mut hi = Harness::new(text);
            hi.selection = Selection::caret(start);
            hi.key('i');
            hi.selection = Selection::caret(start);
            hi.feed(Input::Key(exit));
            assert_eq!(hi.engine.mode(), Mode::Normal);
            assert_eq!(
                hi.selection.head, expected,
                "insert {text:?}@{start} {exit:?}"
            );

            let mut hr = Harness::new(text);
            hr.selection = Selection::caret(start);
            hr.key('R');
            hr.selection = Selection::caret(start);
            hr.feed(Input::Key(exit));
            assert_eq!(hr.engine.mode(), Mode::Normal);
            assert_eq!(
                hr.selection.head, expected,
                "replace {text:?}@{start} {exit:?}"
            );
        }
    }

    let mut ha = Harness::new("foo");
    ha.key('a');
    assert_eq!(ha.selection.head, 1);
    ha.esc();
    assert_eq!(ha.selection.head, 0);

    let Loaded::Editable(crlf) = TextBuffer::load(b"ab\r\nc".to_vec()) else {
        panic!("editable");
    };
    assert_eq!(anthology_vim::esc_land(&crlf, 3), 1);
    let Loaded::Editable(empty_crlf) = TextBuffer::load(b"\r\nc".to_vec()) else {
        panic!("editable");
    };
    assert_eq!(anthology_vim::esc_land(&empty_crlf, 1), 0);
}

#[test]
fn counted_insert_and_replace_sessions_repeat_on_all_esc_aliases() {
    let exit_keys = [
        Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc"),
        Key::new(KeyCode::Char('['), Modifiers::CTRL).expect("ctrl-["),
        Key::new(KeyCode::Char('c'), Modifiers::CTRL).expect("ctrl-c"),
    ];

    for exit in exit_keys {
        let mut h = Harness::new("");
        h.keys("3ix");
        h.feed(Input::Key(exit));
        assert_eq!(h.engine.mode(), Mode::Normal);
        assert_eq!(h.buffer.text(), "xxx", "{exit:?}");
        assert_eq!(h.selection.head, 2, "{exit:?}");
        h.key('u');
        assert_eq!(h.buffer.text(), "", "3i single undo {exit:?}");

        let mut hr = Harness::new("abcdefghij");
        hr.keys("3Rxy");
        hr.feed(Input::Key(exit));
        assert_eq!(hr.engine.mode(), Mode::Normal);
        assert_eq!(hr.buffer.text(), "xyxyxyghij", "{exit:?}");
        assert_eq!(hr.selection.head, 5, "{exit:?}");
        hr.key('u');
        assert_eq!(hr.buffer.text(), "abcdefghij", "3R single undo {exit:?}");
    }

    let mut ha = Harness::new("ab");
    ha.keys("3ax");
    ha.esc();
    assert_eq!(ha.buffer.text(), "axxxb");
    assert_eq!(ha.selection.head, 3);

    let mut h_cap_a = Harness::new("ab");
    h_cap_a.keys("3Ax");
    h_cap_a.esc();
    assert_eq!(h_cap_a.buffer.text(), "abxxx");
    assert_eq!(h_cap_a.selection.head, 4);

    let mut h_cap_i = Harness::new("  ab");
    h_cap_i.selection = Selection::caret(3);
    h_cap_i.keys("3Ix");
    h_cap_i.esc();
    assert_eq!(h_cap_i.buffer.text(), "  xxxab");
    assert_eq!(h_cap_i.selection.head, 4);

    let mut ho = Harness::new("hello");
    ho.keys("3ofoo");
    ho.esc();
    assert_eq!(ho.buffer.text(), "hello\nfoo\nfoo\nfoo");
    assert_eq!(ho.selection.head, 16);

    let mut h_cap_o = Harness::new("hello");
    h_cap_o.keys("3Ofoo");
    h_cap_o.esc();
    assert_eq!(h_cap_o.buffer.text(), "foo\nfoo\nfoo\nhello");
    assert_eq!(h_cap_o.selection.head, 10);

    let mut ho_empty = Harness::new("hello");
    ho_empty.keys("3o");
    ho_empty.esc();
    assert_eq!(ho_empty.buffer.text(), "hello\n\n\n");
    assert_eq!(ho_empty.selection.head, 8);

    let mut h_cap_o_empty = Harness::new("hello");
    h_cap_o_empty.keys("3O");
    h_cap_o_empty.esc();
    assert_eq!(h_cap_o_empty.buffer.text(), "\n\n\nhello");
    assert_eq!(h_cap_o_empty.selection.head, 2);

    let mut hr_short = Harness::new("abcd");
    hr_short.keys("3Rxy");
    hr_short.esc();
    assert_eq!(hr_short.buffer.text(), "xyxyxy");
    assert_eq!(hr_short.selection.head, 5);

    let mut hr_lf = Harness::new("abc\ndef");
    hr_lf.keys("3Rxy");
    hr_lf.esc();
    assert_eq!(hr_lf.buffer.text(), "xyxyxy\ndef");
    assert_eq!(hr_lf.selection.head, 5);

    let mut hr_crlf = Harness::new("abc\r\ndef");
    hr_crlf.keys("3Rxy");
    hr_crlf.esc();
    assert_eq!(hr_crlf.buffer.text(), "xyxyxy\r\ndef");
    assert_eq!(hr_crlf.selection.head, 5);

    let mut hr_unicode = Harness::new("日本abc");
    hr_unicode.keys("3R");
    hr_unicode.text("日");
    hr_unicode.esc();
    assert_eq!(hr_unicode.buffer.text(), "日日日bc");
    assert_eq!(hr_unicode.selection.head, 6);

    let bs = Key::new(KeyCode::Backspace, Modifiers::NONE).expect("bs");
    let mut hr_bs = Harness::new("abcdefghij");
    hr_bs.keys("3Rxy");
    hr_bs.feed(Input::Key(bs));
    hr_bs.key('z');
    hr_bs.esc();
    assert_eq!(hr_bs.buffer.text(), "xzxzxzghij");
    assert_eq!(hr_bs.selection.head, 5);

    let mut hr_bs_empty = Harness::new("abcdefghij");
    hr_bs_empty.keys("3Rx");
    hr_bs_empty.feed(Input::Key(bs));
    hr_bs_empty.esc();
    assert_eq!(hr_bs_empty.buffer.text(), "abcdefghij");
    assert_eq!(hr_bs_empty.selection.head, 0);
}

#[test]
fn pending_key_cancelled_at_level4_in_insert_keeps_caret() {
    let cfg = VimConfig::parse_toml(
        r#"
[vim.maps.insert]
jk = "<Esc>"
"#,
        None,
    )
    .expect("valid config")
    .config;
    let mut h = Harness::with_config("foo", cfg, &[]);
    h.key('a');
    assert_eq!(h.selection.head, 1);
    h.key('j');
    assert_eq!(h.engine.mode(), Mode::Insert);
    assert!(!h.engine.pending().is_empty());
    assert_eq!(h.selection.head, 1);

    h.esc();
    assert_eq!(h.engine.mode(), Mode::Insert);
    assert!(h.engine.pending().is_empty());
    assert_eq!(h.selection.head, 1);

    h.esc();
    assert_eq!(h.engine.mode(), Mode::Normal);
    assert_eq!(h.selection.head, 0);
}

#[test]
fn visual_dot_repeat_owner_cases_and_mouse_origin() {
    let mut h = Harness::new("abc def ghi");
    h.keys("ved");
    assert_eq!(h.buffer.text(), " def ghi");
    h.key('.');
    assert_eq!(h.buffer.text(), "f ghi");

    let mut h = Harness::new("abc def ghi");
    let sel = h
        .engine
        .enter_visual(
            VisualKind::Char,
            Selection {
                anchor: 0,
                head: 2,
                kind: anthology_text::SelectionKind::Exclusive,
            },
        )
        .expect("enter_visual");
    h.selection = sel;
    h.key('d');
    assert_eq!(h.buffer.text(), " def ghi");
    h.key('.');
    assert_eq!(h.buffer.text(), "f ghi");

    let mut h = Harness::new("a\nb\nc\nd\ne");
    h.keys("Vjd");
    assert_eq!(h.buffer.text(), "c\nd\ne");
    h.key('.');
    assert_eq!(h.buffer.text(), "e");

    let mut h = Harness::new("abcd\nefgh\nijkl\nmnop");
    h.selection = Selection::caret(1);
    h.keys("vj");
    h.key('d');
    assert_eq!(h.buffer.text(), "agh\nijkl\nmnop");
    h.selection = Selection::caret(1);
    h.key('.');
    assert_eq!(h.buffer.text(), "akl\nmnop");

    let mut h = Harness::new("abc def ghi");
    h.keys("vecXY");
    h.esc();
    assert_eq!(h.buffer.text(), "XY def ghi");
    h.selection = Selection::caret(3);
    h.key('.');
    assert_eq!(h.buffer.text(), "XY XY ghi");
    h.key('u');
    assert_eq!(h.buffer.text(), "XY def ghi");

    let mut h = Harness::new("abc def ghi");
    h.keys("vesXY");
    h.esc();
    assert_eq!(h.buffer.text(), "XY def ghi");
    h.selection = Selection::caret(3);
    h.key('.');
    assert_eq!(h.buffer.text(), "XY XY ghi");

    let mut h = Harness::new("a\nb\nc\nd");
    h.keys("Vj>");
    assert_eq!(h.buffer.text(), "  a\n  b\nc\nd");
    h.selection = Selection::caret(8);
    h.key('.');
    assert_eq!(h.buffer.text(), "  a\n  b\n  c\n  d");

    let mut h = Harness::new("  a\n  b\n  c\n  d");
    h.keys("Vj<");
    assert_eq!(h.buffer.text(), "a\nb\n  c\n  d");
    h.selection = Selection::caret(4);
    h.key('.');
    assert_eq!(h.buffer.text(), "a\nb\nc\nd");

    let mut h = Harness::new("abc def ghi");
    h.keys("vex");
    assert_eq!(h.buffer.text(), " def ghi");
    h.keys("3.");
    assert_eq!(h.buffer.text(), "f ghi");
}

#[test]
fn visual_dot_repeat_clamps_clusters_and_crlf() {
    let mut h = Harness::new("abcd\nefgh\nij\nmnop");
    h.selection = Selection::caret(1);
    h.keys("vj$$");
    h.key('d');
    assert_eq!(h.buffer.text(), "a\nij\nmnop");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "\nmnop");

    let mut h = Harness::new("abcd\nefgh\nijkl\nmnop");
    h.selection = Selection::caret(1);
    h.keys("vj");
    h.key('d');
    assert_eq!(h.buffer.text(), "agh\nijkl\nmnop");
    h.selection = Selection::caret(12);
    h.key('.');
    assert_eq!(h.buffer.text(), "agh\nijkl\nmno");

    let mut h = Harness::new("a\nb\nc");
    h.keys("Vjd");
    assert_eq!(h.buffer.text(), "c");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "");

    let mut h = Harness::new("日本\nab");
    h.keys("vl~");
    assert_eq!(h.buffer.text(), "日本\nab");
    h.selection = Selection::caret(7);
    h.key('.');
    assert_eq!(h.buffer.text(), "日本\nAB");

    let mut h = Harness::new("a\u{0301}b\u{0301}cd");
    h.keys("vld");
    assert_eq!(h.buffer.text(), "cd");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "");

    let mut h = Harness::new("ab\r\ncd\r\nef");
    h.keys("Vjd");
    assert_eq!(h.buffer.text(), "ef");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "");
}

#[test]
fn replace_session_backspace_counts_and_dot_repeat() {
    let bs = Key::new(KeyCode::Backspace, Modifiers::NONE).expect("bs");

    let mut h = Harness::new("abcdefghij");
    h.keys("Rxy");
    h.esc();
    assert_eq!(h.buffer.text(), "xycdefghij");
    h.selection = Selection::caret(4);
    h.key('.');
    assert_eq!(h.buffer.text(), "xycdxyghij");
    h.key('u');
    assert_eq!(h.buffer.text(), "xycdefghij");

    let mut h = Harness::new("abc");
    h.selection = Selection::caret(1);
    h.keys("Rxyz");
    h.esc();
    assert_eq!(h.buffer.text(), "axyz");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "xyzz");

    let mut h = Harness::new("abcdef");
    h.keys("Rxyz");
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.esc();
    assert_eq!(h.buffer.text(), "xbcdef");
    h.selection = Selection::caret(2);
    h.key('.');
    assert_eq!(h.buffer.text(), "xbxdef");

    let mut h = Harness::new("abcdef");
    h.selection = Selection::caret(1);
    h.keys("Rx");
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.key('q');
    h.esc();
    assert_eq!(h.buffer.text(), "aqcdef");

    let mut h = Harness::new("ab\ncd");
    h.selection = Selection::caret(1);
    h.keys("Rxyz");
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.esc();
    assert_eq!(h.buffer.text(), "ab\ncd");

    let mut h = Harness::new("abcdefghij");
    h.keys("Rxy");
    h.esc();
    assert_eq!(h.buffer.text(), "xycdefghij");
    h.selection = Selection::caret(3);
    h.keys("3.");
    assert_eq!(h.buffer.text(), "xycxyxyxyj");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "xyxyxyyxyj");

    let mut h = Harness::new("abcdefghij");
    h.keys("3Rxy");
    h.esc();
    assert_eq!(h.buffer.text(), "xyxyxyghij");
    h.selection = Selection::caret(6);
    h.key('.');
    assert_eq!(h.buffer.text(), "xyxyxyxyxyxy");

    let mut h = Harness::new("abcdefgh");
    h.keys("2Rxy");
    h.feed(Input::Key(bs));
    h.esc();
    assert_eq!(h.buffer.text(), "xxcdefgh");

    let mut h = Harness::new("日本語");
    h.keys("Rx");
    h.feed(Input::Key(bs));
    assert_eq!(h.buffer.text(), "日本語");
    h.key('x');
    h.esc();
    assert_eq!(h.buffer.text(), "x本語");
    h.selection = Selection::caret(1);
    h.key('.');
    assert_eq!(h.buffer.text(), "xx語");

    let mut h = Harness::new("abcd");
    h.key('x');
    assert_eq!(h.buffer.text(), "bcd");
    h.key('R');
    h.esc();
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "cd");

    let mut h = Harness::new("abcd");
    h.key('x');
    assert_eq!(h.buffer.text(), "bcd");
    h.keys("Rxy");
    h.feed(Input::Key(bs));
    h.feed(Input::Key(bs));
    h.esc();
    assert_eq!(h.buffer.text(), "bcd");
    h.selection = Selection::caret(0);
    h.key('.');
    assert_eq!(h.buffer.text(), "cd");
}
