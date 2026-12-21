use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::ops::Range;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use anthology_parse::{BlockKind, Document, ObjectKind, Span, parse};
use anthology_text::{Loaded, SelectUnit, Selection, SelectionKind, TextBuffer, VisualKind};
use anthology_vim::{
    BufferEffect, CommandCatalogue, CommandName, ConfirmState, Context, Effect, Engine, Input,
    JumpDirection, Key, KeyCode, LayoutQuery, Mode, Modifiers, NoteId, ObjectScope, StepOutcome,
    Viewport, VimConfig, VimEngine, VisualLine, esc_land, resolve_fenced_code,
    resolve_inline_object, resolve_section, structural_jump,
};
use unicode_properties::{EmojiStatus, UnicodeEmoji};

struct EmptyCatalogue;
impl CommandCatalogue for EmptyCatalogue {
    fn label(&self, _: &CommandName) -> Option<String> {
        None
    }
}

struct FlatLayout {
    len: usize,
}
impl LayoutQuery for FlatLayout {
    fn visual_line_at(&self, _: usize) -> VisualLine {
        VisualLine {
            start: 0,
            end: self.len,
        }
    }
    fn visual_line_above(&self, _: VisualLine) -> Option<VisualLine> {
        None
    }
    fn visual_line_below(&self, _: VisualLine) -> Option<VisualLine> {
        None
    }
    fn x_of(&self, offset: usize) -> f32 {
        offset as f32
    }
    fn offset_at_x(&self, _: VisualLine, x: f32) -> usize {
        (x.max(0.0) as usize).min(self.len)
    }
    fn viewport(&self) -> Viewport {
        let line = VisualLine {
            start: 0,
            end: self.len,
        };
        Viewport {
            first: line,
            last: line,
        }
    }
    fn revealed(&self) -> Vec<Range<usize>> {
        Vec::new()
    }
}

struct LeanOracle {
    child: std::process::Child,
    stdin: std::process::ChildStdin,
    stdout: BufReader<std::process::ChildStdout>,
}

impl LeanOracle {
    fn spawn() -> Self {
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        lake_build::lake_build(&lean_dir, &["anthology-vim-model"])
            .expect("lake builds anthology-vim-model");
        let mut child = Command::new(lean_dir.join(".lake/build/bin/anthology-vim-model"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn anthology-vim-model");
        let stdin = child.stdin.take().expect("stdin piped");
        let stdout = BufReader::new(child.stdout.take().expect("stdout piped"));
        Self {
            child,
            stdin,
            stdout,
        }
    }

    fn ask(&mut self, query: &str) -> String {
        writeln!(self.stdin, "{query}").expect("write to lean oracle");
        self.stdin.flush().expect("flush to lean oracle");
        let mut line = String::new();
        self.stdout
            .read_line(&mut line)
            .expect("read from lean oracle");
        line.trim_end_matches(['\r', '\n']).to_owned()
    }
}

impl Drop for LeanOracle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn mode_name(m: Mode) -> &'static str {
    match m {
        Mode::Normal => "normal",
        Mode::Insert => "insert",
        Mode::Visual(VisualKind::Char) => "vchar",
        Mode::Visual(VisualKind::Line) => "vline",
        Mode::Visual(VisualKind::Block { .. }) => "vblock",
        Mode::OperatorPending => "op",
        Mode::Replace => "replace",
        Mode::Search => "search",
        Mode::CommandLine => "cmd",
    }
}

fn make_ctx<'a>(
    buf: &'a TextBuffer,
    doc: &'a Document,
    sel: Selection,
    layout: &'a FlatLayout,
    cat: &'a EmptyCatalogue,
    diags: &'a [Span],
    read_only: bool,
) -> Context<'a> {
    Context {
        text: buf,
        document: doc,
        selection: sel,
        layout,
        commands: cat,
        diagnostics: diags,
        note: NoteId(1),
        read_only,
    }
}

fn drive_engine(
    engine: VimEngine,
    input: Input,
    buf: &mut TextBuffer,
    doc: &mut Document,
    sel: &mut Selection,
    read_only: bool,
) -> (VimEngine, Vec<Effect>, bool) {
    let layout = FlatLayout {
        len: buf.len_bytes(),
    };
    let cat = EmptyCatalogue;
    let ctx = make_ctx(buf, doc, *sel, &layout, &cat, &[], read_only);
    let StepOutcome {
        mut engine,
        effects,
        consumed,
    } = engine.step(input, &ctx);
    for effect in &effects {
        let applied = match effect {
            Effect::Buffer(BufferEffect::Replace(edits)) => buf
                .replace_ranges(edits)
                .expect("valid replace_ranges from engine"),
            Effect::Buffer(BufferEffect::OpenUndoSession) => {
                buf.open_session().expect("open undo session");
                Vec::new()
            }
            Effect::Buffer(BufferEffect::CloseUndoSession) => {
                buf.close_session().expect("close undo session");
                Vec::new()
            }
            Effect::Buffer(BufferEffect::Undo) => buf.undo().unwrap_or_default(),
            Effect::Buffer(BufferEffect::Redo) => buf.redo().unwrap_or_default(),
            Effect::Select(s) => {
                *sel = *s;
                Vec::new()
            }
            Effect::Scroll { .. } | Effect::Jump(_) | Effect::Run(_) => Vec::new(),
        };
        if !applied.is_empty() {
            *doc = parse(&buf.text());
            engine = engine.edited(&applied);
        }
    }
    (engine, effects, consumed)
}

fn verify_esc_stack(oracle: &mut LeanOracle) {
    let esc_keys = [
        ("esc", Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc")),
        (
            "ctrl_lb",
            Key::new(KeyCode::Char('['), Modifiers::CTRL).expect("ctrl-["),
        ),
        (
            "ctrl_c",
            Key::new(KeyCode::Char('c'), Modifiers::CTRL).expect("ctrl-c"),
        ),
    ];
    let modes = [
        ("normal", Mode::Normal),
        ("insert", Mode::Insert),
        ("vchar", Mode::Visual(VisualKind::Char)),
        ("vline", Mode::Visual(VisualKind::Line)),
        (
            "vblock",
            Mode::Visual(VisualKind::Block { to_line_end: false }),
        ),
        ("op", Mode::OperatorPending),
        ("replace", Mode::Replace),
        ("search", Mode::Search),
        ("cmd", Mode::CommandLine),
    ];

    for clear_search in [false, true] {
        for &(mode_str, target_mode) in &modes {
            for confirm in [false, true] {
                for pending in [false, true] {
                    if pending
                        && !matches!(
                            target_mode,
                            Mode::Normal | Mode::Visual(_) | Mode::OperatorPending
                        )
                    {
                        continue;
                    }

                    if target_mode == Mode::OperatorPending && !pending {
                        continue;
                    }
                    for search_hi in [false, true] {
                        for &(key_str, key) in &esc_keys {
                            let Loaded::Editable(mut buf) =
                                TextBuffer::load(b"hello world\n".to_vec())
                            else {
                                panic!("utf8");
                            };
                            let mut doc = parse(&buf.text());
                            let mut sel = Selection::caret(0);
                            let cfg = VimConfig {
                                clear_search_on_esc: clear_search,
                                ..VimConfig::default()
                            };
                            let mut eng = VimEngine::new(cfg);

                            match target_mode {
                                Mode::Normal => {}
                                Mode::Insert => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('i').expect("i")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::Visual(VisualKind::Char) => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('v').expect("v")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::Visual(VisualKind::Line) => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('V').expect("V")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::Visual(VisualKind::Block { .. }) => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(
                                            Key::new(KeyCode::Char('v'), Modifiers::CTRL)
                                                .expect("C-v"),
                                        ),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::OperatorPending => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('d').expect("d")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::Replace => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('R').expect("R")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::Search => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char('/').expect("/")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                                Mode::CommandLine => {
                                    (eng, _, _) = drive_engine(
                                        eng,
                                        Input::Key(Key::char(':').expect(":")),
                                        &mut buf,
                                        &mut doc,
                                        &mut sel,
                                        false,
                                    );
                                }
                            }
                            if pending && target_mode != Mode::OperatorPending {
                                (eng, _, _) = drive_engine(
                                    eng,
                                    Input::Key(Key::char('g').expect("g")),
                                    &mut buf,
                                    &mut doc,
                                    &mut sel,
                                    false,
                                );
                            }
                            if confirm {
                                eng.set_confirm_state(Some(ConfirmState {
                                    pattern: "hello".to_owned(),
                                    replacement: "hi".to_owned(),
                                    ignore_case: false,
                                    remaining: vec![Range { start: 0, end: 5 }],
                                }));
                            }
                            eng.set_search_highlight_active(search_hi);
                            let sess_open = eng.undo_session_open();

                            let query = format!(
                                "ESC {} {} {} {} {} {} {}",
                                usize::from(clear_search),
                                mode_str,
                                usize::from(confirm),
                                usize::from(pending),
                                usize::from(search_hi),
                                usize::from(sess_open),
                                key_str
                            );
                            let expected = oracle.ask(&query);

                            let (eng_after, effects, consumed) = drive_engine(
                                eng,
                                Input::Key(key),
                                &mut buf,
                                &mut doc,
                                &mut sel,
                                false,
                            );
                            let closed_eff = effects.iter().any(|e| {
                                matches!(e, Effect::Buffer(BufferEffect::CloseUndoSession))
                            });
                            let actual = format!(
                                "{} {} {} {} {} {} {}",
                                usize::from(consumed),
                                mode_name(eng_after.mode()),
                                usize::from(eng_after.confirm_active()),
                                usize::from(!eng_after.pending().is_empty()),
                                usize::from(eng_after.search_highlight_active()),
                                usize::from(eng_after.undo_session_open()),
                                usize::from(closed_eff)
                            );
                            assert_eq!(actual, expected, "ESC mismatch for {query}");
                        }
                    }
                }
            }
        }
    }
}

fn verify_selection_ranges(oracle: &mut LeanOracle) {
    let text = "€a\r\né\n";
    let lines_spec = "3+1|2,2|1,|0";
    let Loaded::Editable(buf) = TextBuffer::load(text.as_bytes().to_vec()) else {
        panic!("utf8");
    };
    let kinds = [
        ("excl", SelectionKind::Exclusive),
        ("vchar", SelectionKind::Visual(VisualKind::Char)),
        ("vline", SelectionKind::Visual(VisualKind::Line)),
        (
            "vblock0",
            SelectionKind::Visual(VisualKind::Block { to_line_end: false }),
        ),
        (
            "vblock1",
            SelectionKind::Visual(VisualKind::Block { to_line_end: true }),
        ),
    ];
    for &(kind_str, kind) in &kinds {
        for anchor in 0..=text.len() + 1 {
            for head in 0..=text.len() + 1 {
                let query = format!("SEL {lines_spec} {kind_str} {anchor} {head}");
                let expected = oracle.ask(&query);
                let sel = Selection { anchor, head, kind };
                let actual = match sel.ranges(&buf) {
                    Err(_) => "NONE".to_owned(),
                    Ok(rs) if rs.is_empty() => "OK".to_owned(),
                    Ok(rs) => {
                        let parts: Vec<String> = rs
                            .into_iter()
                            .map(|r| format!("{}:{}", r.start, r.end))
                            .collect();
                        format!("OK {}", parts.join(","))
                    }
                };
                assert_eq!(actual, expected, "SEL mismatch for {query}");
            }
        }
    }
}

fn verify_text_objects(oracle: &mut LeanOracle) {
    let md = "preamble\n# H1\n\n# H2\nsee $x+1$ and [lbl](a.md)\n\n```\ncode\n```\n";
    let Loaded::Editable(buf) = TextBuffer::load(md.as_bytes().to_vec()) else {
        panic!("utf8");
    };
    let doc = parse(md);

    let mut line_parts = Vec::new();
    for i in 0..buf.line_count() {
        let lr = buf.line_range(i).expect("line range");
        let cr = buf.line_content_range(i).expect("content range");
        let is_blank = buf.slice(cr).expect("slice").trim().is_empty();
        line_parts.push(format!("{}:{}:{}", lr.start, lr.end, usize::from(is_blank)));
    }
    let lines_spec = line_parts.join(",");

    let mut heading_parts = Vec::new();
    for block in doc.blocks() {
        if let BlockKind::Heading { level, .. } = block.kind() {
            heading_parts.push(format!(
                "{}:{}:{}",
                block.span().start,
                block.span().end,
                level
            ));
        }
    }
    let heads_spec = if heading_parts.is_empty() {
        "-".to_owned()
    } else {
        heading_parts.join(",")
    };

    let mut obj_parts = Vec::new();
    let mut seen: HashMap<(u8, usize, usize), ()> = HashMap::new();
    for (tag, kind) in [
        ("math", ObjectKind::Math),
        ("link", ObjectKind::Link),
        ("code", ObjectKind::FencedCode),
    ] {
        for off in 0..md.len() {
            if let Some(o) = doc.object_at(kind, off) {
                let k = (kind as u8, o.outer.start, o.outer.end);
                if seen.insert(k, ()).is_none() {
                    obj_parts.push(format!(
                        "{tag}:{}:{}:{}:{}",
                        o.outer.start, o.outer.end, o.inner.start, o.inner.end
                    ));
                }
            }
        }
    }
    let objs_spec = if obj_parts.is_empty() {
        "-".to_owned()
    } else {
        obj_parts.join(",")
    };

    for cursor in 0..md.len() {
        for query_kind in [
            "ih", "ah", "i$", "a$", "il", "al", "ic", "ac", "next_h", "prev_h",
        ] {
            let query = format!(
                "OBJ {} {lines_spec} {heads_spec} {objs_spec} {query_kind} {cursor}",
                md.len()
            );
            let expected = oracle.ask(&query);
            let actual = match query_kind {
                "ih" => show_opt_span(resolve_section(&buf, &doc, ObjectScope::Inner, cursor)),
                "ah" => show_opt_span(resolve_section(&buf, &doc, ObjectScope::Around, cursor)),
                "i$" => show_opt_span(resolve_inline_object(
                    &buf,
                    &doc,
                    ObjectKind::Math,
                    ObjectScope::Inner,
                    cursor,
                )),
                "a$" => show_opt_span(resolve_inline_object(
                    &buf,
                    &doc,
                    ObjectKind::Math,
                    ObjectScope::Around,
                    cursor,
                )),
                "il" => show_opt_span(resolve_inline_object(
                    &buf,
                    &doc,
                    ObjectKind::Link,
                    ObjectScope::Inner,
                    cursor,
                )),
                "al" => show_opt_span(resolve_inline_object(
                    &buf,
                    &doc,
                    ObjectKind::Link,
                    ObjectScope::Around,
                    cursor,
                )),
                "ic" => show_opt_span(resolve_fenced_code(&doc, ObjectScope::Inner, cursor)),
                "ac" => show_opt_span(resolve_fenced_code(&doc, ObjectScope::Around, cursor)),
                "next_h" => show_opt_pos(structural_jump(
                    &doc,
                    ObjectKind::Section,
                    JumpDirection::Next,
                    cursor,
                    1,
                )),
                "prev_h" => show_opt_pos(structural_jump(
                    &doc,
                    ObjectKind::Section,
                    JumpDirection::Prev,
                    cursor,
                    1,
                )),
                _ => unreachable!(),
            };
            assert_eq!(actual, expected, "OBJ mismatch for {query}");
        }
    }
}

fn show_opt_span(opt: Option<anthology_vim::ResolvedObject>) -> String {
    match opt {
        None => "NONE".to_owned(),
        Some(r) => format!("SPAN {}:{}", r.range.start, r.range.end),
    }
}

fn show_opt_pos(opt: Option<usize>) -> String {
    match opt {
        None => "NONE".to_owned(),
        Some(p) => format!("POS {p}"),
    }
}

fn verify_edit_and_dot_repeat(oracle: &mut LeanOracle) {
    let cases: &[(bool, &str, &[&str])] = &[
        (false, "ab", &["enter", "type:104,105", "picker:33", "exit"]),
        (false, "ab", &["enter", "exit"]),
        (
            false,
            "ab",
            &["enter", "type:120,121", "exit", "yank", "dot"],
        ),
        (false, "ab", &["enter", "type:120", "exit", "dot", "dot"]),
        (true, "ab", &["enter", "type:120", "exit", "dot"]),
    ];

    for &(read_only, init_str, actions) in cases {
        let init_bytes: Vec<String> = init_str.bytes().map(|b| b.to_string()).collect();
        let query = format!(
            "EDIT {} {} {}",
            usize::from(read_only),
            init_bytes.join(","),
            actions.join(" ")
        );
        let expected = oracle.ask(&query);

        let Loaded::Editable(mut buf) = TextBuffer::load(init_str.as_bytes().to_vec()) else {
            panic!("utf8");
        };
        let mut doc = parse(&buf.text());

        let mut sel = Selection::caret(buf.len_bytes());
        let mut eng = VimEngine::default();
        let mut undo_depth = 0usize;

        for &act in actions {
            match act {
                "enter" => {
                    let had_undo = buf.can_undo();
                    (eng, _, _) = drive_engine(
                        eng,
                        Input::Key(Key::char('A').expect("A")),
                        &mut buf,
                        &mut doc,
                        &mut sel,
                        read_only,
                    );
                    if !had_undo && buf.can_undo() {
                        undo_depth += 1;
                    }
                }
                "exit" => {
                    let was_dirty = buf.is_session_open();
                    let prev_text = buf.text();
                    let _ = prev_text;
                    let pre_rev = buf.revision();
                    let _ = pre_rev;
                    (eng, _, _) = drive_engine(
                        eng,
                        Input::Key(Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc")),
                        &mut buf,
                        &mut doc,
                        &mut sel,
                        read_only,
                    );
                    if was_dirty && buf.can_undo() {
                        undo_depth += 1;
                    }
                }
                "yank" => {
                    (eng, _, _) = drive_engine(
                        eng,
                        Input::Key(Key::char('Y').expect("Y")),
                        &mut buf,
                        &mut doc,
                        &mut sel,
                        read_only,
                    );
                }
                "motion" => {
                    (eng, _, _) = drive_engine(
                        eng,
                        Input::Key(Key::char('0').expect("0")),
                        &mut buf,
                        &mut doc,
                        &mut sel,
                        read_only,
                    );
                }
                "dot" => {
                    sel = Selection::caret(buf.len_bytes());
                    let prev_text = buf.text();
                    (eng, _, _) = drive_engine(
                        eng,
                        Input::Key(Key::char('.').expect(".")),
                        &mut buf,
                        &mut doc,
                        &mut sel,
                        read_only,
                    );
                    if buf.text() != prev_text {
                        undo_depth += 1;
                    }
                }
                other if other.starts_with("type:") || other.starts_with("picker:") => {
                    let payload = other.split_once(':').expect(":").1;
                    let bytes: Vec<u8> = payload
                        .split(',')
                        .map(|n| n.parse::<u8>().expect("u8"))
                        .collect();
                    let s = String::from_utf8(bytes).expect("utf8");
                    (eng, _, _) =
                        drive_engine(eng, Input::Text(s), &mut buf, &mut doc, &mut sel, read_only);
                }
                other => panic!("unknown action {other}"),
            }
        }

        let final_bytes: Vec<String> = buf.text().bytes().map(|b| b.to_string()).collect();
        let _ = buf.undo();
        let undo_bytes: Vec<String> = buf.text().bytes().map(|b| b.to_string()).collect();

        let actual = format!(
            "{} {} {} {} {}",
            mode_name(eng.mode()),
            usize::from(eng.undo_session_open()),
            undo_depth,
            final_bytes.join(","),
            undo_bytes.join(",")
        );
        assert_eq!(actual, expected, "EDIT mismatch for {query}");
    }
}

fn cluster_facts(cluster: &str) -> String {
    let first = cluster.chars().next().expect("a cluster is never empty");
    let later: Vec<char> = cluster.chars().skip(1).collect();
    let presentation = matches!(
        first.emoji_status(),
        EmojiStatus::EmojiPresentation
            | EmojiStatus::EmojiPresentationAndModifierBase
            | EmojiStatus::EmojiPresentationAndEmojiComponent
            | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
    );
    let mark = later
        .iter()
        .any(|&c| c == '\u{fe0f}' || c == '\u{20e3}' || ('\u{1f3fb}'..='\u{1f3ff}').contains(&c));
    let bits = [
        first.is_emoji_char(),
        presentation,
        mark,
        later.contains(&'\u{fe0e}'),
        first.is_alphanumeric() || first == '_',
        first.is_whitespace(),
    ];
    bits.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn classed_lines(buf: &TextBuffer) -> String {
    let text = buf.text();
    let lines: Vec<String> = (0..buf.line_count())
        .map(|line| {
            let whole = buf.line_range(line).expect("line in range");
            let content = buf.line_content_range(line).expect("line in range");
            let mut clusters = Vec::new();
            let mut at = content.start;
            while at < content.end {
                let next = buf
                    .next_grapheme_boundary(at)
                    .expect("boundary")
                    .expect("a boundary before the content end has a successor");
                clusters.push(format!("{}.{}", next - at, cluster_facts(&text[at..next])));
                at = next;
            }
            format!("{}|{}", clusters.join("+"), whole.end - content.end)
        })
        .collect();
    lines.join(",")
}

fn show_range(r: Result<Range<usize>, anthology_text::PositionError>) -> String {
    match r {
        Ok(r) => format!("OK {}:{}", r.start, r.end),
        Err(_) => "NONE".to_owned(),
    }
}

const UNIT_PIECES: &[&str] = &[
    "a",
    "_",
    "7",
    " ",
    ".",
    "\n",
    "\r\n",
    "\r",
    "e\u{301}",
    "\u{1f44d}\u{1f3fd}",
    "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}",
    "\u{1f1eb}\u{1f1f7}",
    "1\u{fe0f}\u{20e3}",
    "\u{2764}",
    "\u{2764}\u{fe0f}",
    "\u{1f600}\u{fe0e}",
];

fn unit_texts() -> Vec<String> {
    let mut texts = vec![String::new()];
    let mut frontier = vec![String::new()];
    for _ in 0..3 {
        frontier = frontier
            .iter()
            .flat_map(|prefix| {
                UNIT_PIECES
                    .iter()
                    .map(move |piece| format!("{prefix}{piece}"))
            })
            .collect();
        texts.extend(frontier.iter().cloned());
    }
    texts.extend(
        [
            "keep foo_bar, here\n",
            "@due(2026-12-05) #tag\r\n\r\nlast",
            "ok\u{1f44d}\u{1f3fd}\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}!go \u{1f1eb}\u{1f1f7}\n",
            "a1\u{fe0f}\u{20e3}#\u{fe0f}\u{20e3}b \u{a9}\u{a9}\u{fe0f} \u{261d}\u{1f3fd}x",
            "caf\u{e9} \u{65e5}\u{672c}  \t x\u{661}y\n\n",
        ]
        .map(str::to_owned),
    );
    texts
}

fn verify_units(oracle: &mut LeanOracle) {
    for text in unit_texts() {
        let Loaded::Editable(buf) = TextBuffer::load(text.as_bytes().to_vec()) else {
            panic!("utf8");
        };
        let lines = classed_lines(&buf);
        let mut words = Vec::new();
        for at in 0..=text.len() + 1 {
            let query = format!("WORD {lines} {at}");
            let word = buf.word_at(at);
            assert_eq!(
                show_range(word.clone()),
                oracle.ask(&query),
                "{query} {text:?}"
            );
            let query = format!("LINEU {lines} {at}");
            let line = buf.unit_at(at, SelectUnit::Line);
            assert_eq!(
                show_range(line.clone()),
                oracle.ask(&query),
                "{query} {text:?}"
            );
            words.extend(word);
            words.extend(line);
        }
        for origin in &words {
            for target in &words {
                verify_span(oracle, origin.clone(), target.clone());
            }
        }
    }
    for os in 0..4 {
        for oe in os..4 {
            for ts in 0..4 {
                for te in ts..4 {
                    verify_span(oracle, os..oe, ts..te);
                }
            }
        }
    }
}

fn verify_span(oracle: &mut LeanOracle, origin: Range<usize>, target: Range<usize>) {
    let query = format!(
        "SPAN {} {} {} {}",
        origin.start, origin.end, target.start, target.end
    );
    let s = Selection::spanning_units(origin, target);
    assert_eq!(s.kind, SelectionKind::Exclusive, "{query}");
    assert_eq!(
        format!("{} {}", s.anchor, s.head),
        oracle.ask(&query),
        "{query}"
    );
}

fn sel_kind_name(kind: SelectionKind) -> &'static str {
    match kind {
        SelectionKind::Exclusive => "excl",
        SelectionKind::Visual(VisualKind::Char) => "vchar",
        SelectionKind::Visual(VisualKind::Line) => "vline",
        SelectionKind::Visual(VisualKind::Block { .. }) => "vblock",
    }
}

fn show_visual(eng: &VimEngine, result: Option<Selection>) -> String {
    match result {
        None => "NONE".to_owned(),
        Some(sel) => format!(
            "OK {} {} {} {} {} {}",
            mode_name(eng.mode()),
            usize::from(!eng.pending().is_empty()),
            usize::from(eng.confirm_active()),
            sel.anchor,
            sel.head,
            sel_kind_name(sel.kind)
        ),
    }
}

fn engine_in(mode: &str, pending: bool, confirm: bool) -> VimEngine {
    let Loaded::Editable(mut buf) = TextBuffer::load(b"hello world\n".to_vec()) else {
        panic!("utf8");
    };
    let mut doc = parse(&buf.text());
    let mut sel = Selection::caret(0);
    let mut eng = VimEngine::new(VimConfig::default());
    let entry = match mode {
        "normal" => None,
        "insert" => Some(Key::char('i').expect("i")),
        "vchar" => Some(Key::char('v').expect("v")),
        "vline" => Some(Key::char('V').expect("V")),
        "vblock" => Some(Key::new(KeyCode::Char('v'), Modifiers::CTRL).expect("C-v")),
        "op" => Some(Key::char('d').expect("d")),
        "replace" => Some(Key::char('R').expect("R")),
        "search" => Some(Key::char('/').expect("/")),
        "cmd" => Some(Key::char(':').expect(":")),
        other => panic!("unknown mode {other}"),
    };
    if let Some(key) = entry {
        (eng, _, _) = drive_engine(eng, Input::Key(key), &mut buf, &mut doc, &mut sel, false);
    }
    if pending && mode != "op" {
        (eng, _, _) = drive_engine(
            eng,
            Input::Key(Key::char('g').expect("g")),
            &mut buf,
            &mut doc,
            &mut sel,
            false,
        );
    }
    if confirm {
        eng.set_confirm_state(Some(ConfirmState {
            pattern: "hello".to_owned(),
            replacement: "hi".to_owned(),
            ignore_case: false,
            remaining: vec![Range { start: 0, end: 5 }],
        }));
    }
    assert_eq!(mode_name(eng.mode()), mode, "{mode}");
    assert_eq!(!eng.pending().is_empty(), pending, "{mode}");
    eng
}

fn verify_visual_entry_and_exit(oracle: &mut LeanOracle) {
    let modes = [
        "normal", "insert", "vchar", "vline", "vblock", "op", "replace", "search", "cmd",
    ];
    let kinds = [
        ("char", VisualKind::Char),
        ("line", VisualKind::Line),
        ("block", VisualKind::Block { to_line_end: false }),
    ];
    for mode in modes {
        let pendings: &[bool] = match mode {
            "op" => &[true],
            "normal" | "vchar" | "vline" | "vblock" => &[false, true],
            _ => &[false],
        };
        for &pending in pendings {
            for confirm in [false, true] {
                for (kind_name, kind) in kinds {
                    for (anchor, head) in [(0, 0), (3, 7), (9, 2)] {
                        let mut eng = engine_in(mode, pending, confirm);
                        let query = format!(
                            "ENTERV {mode} {} {} {kind_name} {anchor} {head}",
                            usize::from(confirm),
                            usize::from(pending)
                        );
                        let sel = Selection {
                            anchor,
                            head,
                            kind: SelectionKind::Exclusive,
                        };
                        let result = eng.enter_visual(kind, sel);
                        assert_eq!(show_visual(&eng, result), oracle.ask(&query), "{query}");
                    }
                }
                for at in [0, 4, 11] {
                    let mut eng = engine_in(mode, pending, confirm);
                    let query = format!(
                        "LEAVEV {mode} {} {} {at}",
                        usize::from(confirm),
                        usize::from(pending)
                    );
                    let result = eng.leave_visual(at);
                    assert_eq!(show_visual(&eng, result), oracle.ask(&query), "{query}");
                }
            }
        }
    }
}

fn plain_lines(buf: &TextBuffer) -> String {
    let lines: Vec<String> = (0..buf.line_count())
        .map(|line| {
            let whole = buf.line_range(line).expect("line in range");
            let content = buf.line_content_range(line).expect("line in range");
            let mut widths = Vec::new();
            let mut at = content.start;
            while at < content.end {
                let next = buf
                    .next_grapheme_boundary(at)
                    .expect("boundary")
                    .expect("a boundary before the content end has a successor");
                widths.push((next - at).to_string());
                at = next;
            }
            format!("{}|{}", widths.join("+"), whole.end - content.end)
        })
        .collect();
    lines.join(",")
}

fn grapheme_boundaries(buf: &TextBuffer) -> Vec<usize> {
    std::iter::successors(Some(0), |&at| {
        buf.next_grapheme_boundary(at)
            .expect("a boundary has a next boundary query")
    })
    .collect()
}

fn loaded(text: &str) -> TextBuffer {
    let Loaded::Editable(buf) = TextBuffer::load(text.as_bytes().to_vec()) else {
        panic!("utf8");
    };
    buf
}

struct TypedOver {
    mode: &'static str,
    after: String,
    repeated: Option<String>,
}

fn type_over_and_repeat(text: &str, range: Range<usize>, replace: bool, caret: usize) -> TypedOver {
    let mut buf = loaded(text);
    let mut doc = parse(&buf.text());
    let mut sel = Selection::caret(range.start);
    let mut eng = VimEngine::new(VimConfig::default());
    let entry = if replace { 'R' } else { 'i' };
    (eng, _, _) = drive_engine(
        eng,
        Input::Key(Key::char(entry).expect("entry")),
        &mut buf,
        &mut doc,
        &mut sel,
        false,
    );
    eng.note_typed_over_selection(&buf, range.clone());
    let mode = mode_name(eng.mode());
    let applied = buf
        .replace_ranges(&[anthology_text::Edit::new(range.clone(), "")])
        .expect("a boundary range is replaceable");
    eng = eng.edited(&applied);
    doc = parse(&buf.text());
    sel = Selection::caret(range.start);
    for typed in ["X", "\u{e9}"] {
        (eng, _, _) = drive_engine(
            eng,
            Input::Text(typed.to_owned()),
            &mut buf,
            &mut doc,
            &mut sel,
            false,
        );
    }
    (eng, _, _) = drive_engine(
        eng,
        Input::Key(Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc")),
        &mut buf,
        &mut doc,
        &mut sel,
        false,
    );
    let after = buf.text();
    if caret > after.len() || !buf.is_grapheme_boundary(caret) {
        return TypedOver {
            mode,
            after,
            repeated: None,
        };
    }
    sel = Selection::caret(caret);
    (_, _, _) = drive_engine(
        eng,
        Input::Key(Key::char('.').expect(".")),
        &mut buf,
        &mut doc,
        &mut sel,
        false,
    );
    TypedOver {
        mode,
        after,
        repeated: Some(buf.text()),
    }
}

fn verify_extent_repeat(oracle: &mut LeanOracle) {
    let texts = [
        "keep word here\nkeep word here\n",
        "ab\r\ncd\n\nxyz",
        "e\u{301}x\nyy\nz",
        "aaaa bbbb\ncccc\nlast",
    ];
    let inserted = "X\u{e9}";
    for text in texts {
        let original = loaded(text);
        let spec = plain_lines(&original);
        let bounds = grapheme_boundaries(&original);
        for (ai, &a) in bounds.iter().enumerate() {
            for &b in &bounds[ai + 1..] {
                for replace in [false, true] {
                    let entry = if replace { "replace" } else { "insert" };
                    let typed =
                        oracle.ask(&format!("XTYPE {spec} {entry} {a} {b} {}", inserted.len()));
                    let mut parts = typed.split(' ');
                    let mode = parts.next().expect("mode");
                    let lines = parts.next().expect("lines");
                    let last = parts.next().expect("last clusters");
                    for caret in 0..=text.len() + 2 {
                        let run = type_over_and_repeat(text, a..b, replace, caret);
                        assert_eq!(run.mode, mode, "{text:?} {a}..{b} {entry}");
                        assert_eq!(
                            run.after,
                            format!("{}{inserted}{}", &text[..a], &text[b..]),
                            "{text:?} {a}..{b} {entry}"
                        );
                        let Some(repeated) = run.repeated else {
                            continue;
                        };
                        let after_spec = plain_lines(&loaded(&run.after));
                        let end: usize = oracle
                            .ask(&format!("XEND {after_spec} {lines} {last} {caret}"))
                            .parse()
                            .expect("an offset");
                        let expected =
                            format!("{}{inserted}{}", &run.after[..caret], &run.after[end..]);
                        assert_eq!(
                            repeated, expected,
                            "{text:?} {a}..{b} {entry} caret={caret}"
                        );
                    }
                }
            }
        }
    }
    let normal = oracle.ask("XTYPE 1+1|0 normal 0 1 1");
    let mut eng = VimEngine::new(VimConfig::default());
    eng.note_typed_over_selection(&loaded("ab"), 0..1);
    assert_eq!(normal, "NONE");
    assert_eq!(eng.mode(), Mode::Normal);
}

fn verify_esc_caret(oracle: &mut LeanOracle) {
    let land_texts = [
        "",
        "foo",
        "日本",
        "e\u{0301}",
        "ae\u{0301}x",
        "a\n\nb",
        "a\nb",
        "ab\r\nc",
        "\r\nc",
        "ab\r\n",
        "a\n日\r\ne\u{0301}",
    ];
    for text in land_texts {
        let buf = loaded(text);
        let spec = plain_lines(&buf);
        for t in 0..=text.len() {
            let expected: usize = oracle
                .ask(&format!("ESCLAND {spec} {t}"))
                .parse()
                .expect("esc_land offset");
            assert_eq!(esc_land(&buf, t), expected, "esc_land {text:?} t={t}");
        }
    }

    let exit_keys = [
        ("esc", Key::new(KeyCode::Esc, Modifiers::NONE).expect("esc")),
        (
            "ctrl_lb",
            Key::new(KeyCode::Char('['), Modifiers::CTRL).expect("ctrl-["),
        ),
        (
            "ctrl_c",
            Key::new(KeyCode::Char('c'), Modifiers::CTRL).expect("ctrl-c"),
        ),
    ];
    let session_texts = ["", "foo", "abcdefghij", "abc\ndef", "abc\r\ndef", "日本x"];
    let insert_typed = ["", "x", "xy", "日", "a\n"];
    let replace_typed = ["", "x", "xy", "日"];

    for text in session_texts {
        let base = loaded(text);
        let bounds = grapheme_boundaries(&base);
        for &start in &bounds {
            for (is_replace, typed_list) in [(false, &insert_typed[..]), (true, &replace_typed[..])]
            {
                let mode_str = if is_replace { "replace" } else { "insert" };
                for &typed in typed_list {
                    for count in 1..=3usize {
                        for &(key_str, exit_key) in &exit_keys {
                            let mut buf = loaded(text);
                            let mut doc = parse(&buf.text());
                            let mut sel = Selection::caret(start);
                            let mut eng = VimEngine::new(VimConfig::default());
                            if count > 1 {
                                let digit = char::from(b'0' + count as u8);
                                (eng, _, _) = drive_engine(
                                    eng,
                                    Input::Key(Key::char(digit).expect("digit")),
                                    &mut buf,
                                    &mut doc,
                                    &mut sel,
                                    false,
                                );
                            }
                            let entry_ch = if is_replace { 'R' } else { 'i' };
                            (eng, _, _) = drive_engine(
                                eng,
                                Input::Key(Key::char(entry_ch).expect("entry")),
                                &mut buf,
                                &mut doc,
                                &mut sel,
                                false,
                            );
                            if !typed.is_empty() {
                                (eng, _, _) = drive_engine(
                                    eng,
                                    Input::Text(typed.to_owned()),
                                    &mut buf,
                                    &mut doc,
                                    &mut sel,
                                    false,
                                );
                            }
                            let pre_caret = sel.head;
                            let query = format!(
                                "ESCEXIT 0 {mode_str} 0 0 0 1 {key_str} {pre_caret} {} {count}",
                                typed.len()
                            );
                            let answer = oracle.ask(&query);
                            let parts: Vec<&str> = answer.split(' ').collect();
                            assert_eq!(parts[0], "1", "{query}");
                            assert_eq!(parts[1], "normal", "{query}");
                            assert_eq!(parts[2], "0", "{query}");

                            let (eng, _, _) = drive_engine(
                                eng,
                                Input::Key(exit_key),
                                &mut buf,
                                &mut doc,
                                &mut sel,
                                false,
                            );
                            assert_eq!(eng.mode(), Mode::Normal, "{query}");

                            let target_idx = if parts[3] == "NONE" { 4 } else { 5 };
                            assert_eq!(parts[target_idx], "POS", "{query} => {answer}");
                            let target: usize =
                                parts[target_idx + 1].parse().expect("target offset");
                            let after_spec = plain_lines(&buf);
                            let expected_caret: usize = oracle
                                .ask(&format!("ESCLAND {after_spec} {target}"))
                                .parse()
                                .expect("expected caret");
                            assert_eq!(
                                sel.head, expected_caret,
                                "text={text:?} start={start} mode={mode_str} typed={typed:?} count={count} key={key_str}"
                            );
                        }
                    }
                }
            }
        }
    }

    let pending_answer = oracle.ask("ESCEXIT 0 insert 0 1 0 1 esc 2 1 3");
    assert_eq!(pending_answer, "1 insert 0 NONE NONE");
}

#[test]
#[ignore = "builds and queries the Lean anthology-vim-model"]
fn lean_vim_model_matches_rust() {
    let mut oracle = LeanOracle::spawn();
    verify_esc_stack(&mut oracle);
    verify_selection_ranges(&mut oracle);
    verify_text_objects(&mut oracle);
    verify_edit_and_dot_repeat(&mut oracle);
    verify_units(&mut oracle);
    verify_visual_entry_and_exit(&mut oracle);
    verify_extent_repeat(&mut oracle);
    verify_esc_caret(&mut oracle);
}
