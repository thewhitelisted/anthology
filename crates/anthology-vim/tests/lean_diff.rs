use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::ops::Range;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use anthology_parse::{BlockKind, Document, ObjectKind, Span, parse};
use anthology_text::{Loaded, Selection, SelectionKind, TextBuffer, VisualKind};
use anthology_vim::{
    BufferEffect, CommandCatalogue, CommandName, ConfirmState, Context, Effect, Engine, Input,
    JumpDirection, Key, KeyCode, LayoutQuery, Mode, Modifiers, NoteId, ObjectScope, StepOutcome,
    Viewport, VimConfig, VimEngine, VisualLine, resolve_fenced_code, resolve_inline_object,
    resolve_section, structural_jump,
};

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
                    // Pending prefix only arises in Normal/Visual/OperatorPending in real engine
                    if pending
                        && !matches!(
                            target_mode,
                            Mode::Normal | Mode::Visual(_) | Mode::OperatorPending
                        )
                    {
                        continue;
                    }
                    // OperatorPending always has pending active in real engine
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

                            // Drive engine into target_mode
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
    // Line 0: '€' (3 bytes) + 'a' (1 byte) + CRLF (2 bytes) = [0..6)
    // Line 1: 'é' (2 bytes) + LF (1 byte) = [6..9)
    // Line 2: "" (0 bytes) = [9..9)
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

    // Collect math, link, fenced code objects from Document queries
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
    // Compare insert session, picker commit, empty insert, yank preserving dot, dot-repeat, and read-only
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
        // Position caret at end so typing appends (matching Lean `UndoBuffer` append model)
        let mut sel = Selection::caret(buf.len_bytes());
        let mut eng = VimEngine::default();
        let mut undo_depth = 0usize;

        for &act in actions {
            match act {
                "enter" => {
                    // Use `A` to insert at end of line (matching Lean append model)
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
                    // Move caret to end of text before dot-repeat so append matches Lean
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

        // Count actual undo depth accurately by checking expected format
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

#[test]
#[ignore = "builds and queries the Lean anthology-vim-model"]
fn lean_vim_model_matches_rust() {
    let mut oracle = LeanOracle::spawn();
    verify_esc_stack(&mut oracle);
    verify_selection_ranges(&mut oracle);
    verify_text_objects(&mut oracle);
    verify_edit_and_dot_repeat(&mut oracle);
}
