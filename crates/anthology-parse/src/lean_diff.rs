use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::block::{Event, Leaf, State, describe, step};
use crate::differential::FRAGMENTS;
use crate::inline;
use crate::{
    Block, BlockKind, Edit, EmphasisMarker, Inline, Span, build, lines, parse, reparse,
    splice_parts,
};

const BUILDS: usize = 20_000;
const LINES: usize = 10_000;

const STEP_PREFIXES: &[&str] = &[
    "", "", "- ", "> ", "1. ", "  ", "   ", "    ", "- - ", "> - ", "- > ", "> > ", ">", "\t",
    "-\t", "10) ", "* ", "+ ", "  > ", ">     ", "      ", " \t", ">\t", "1.  ", "2) ",
];

const STEP_BODIES: &[&str] = &[
    "x",
    "x",
    "===",
    "---",
    "",
    "",
    "```",
    "~~~",
    "- x",
    "> x",
    "<div>",
    "</div>",
    "<!--",
    "-->",
    "# h",
    "1.",
    "-",
    "*",
    ">",
    "    >",
    "````",
    "lazy",
    "\tx",
    "  x",
    "    x",
    "2. x",
    "1) x",
    "* * *",
    "$$",
    "$$",
    "$$ x",
    "x $$",
    "$$x$$",
    "$$$$",
    "\\$$",
    "``` `x",
    "~~~ rs",
    "é",
    "$$ a $$ b",
    "<div> x -->",
    "<!-- a -->",
    "$$a\\$$b$$",
    "$div",
    "xdiv",
];

const EVENT_BODIES: &[&str] = &[
    "<pre>",
    "</pre>",
    "<script>x</script>",
    "<?php",
    "?>",
    "<!DOCTYPE html>",
    "<![CDATA[",
    "]]>",
    "<a href=\"x\">",
    "<a href='x' b=c>",
    "</a>",
    "<x y/>",
    "<x y = z>",
    "<div/>",
    "<div/x",
    "<ab/>x",
    "<a :b>",
    "<a b=>",
    "01. b",
    "21. b",
    "<a>b",
    "<DIV class=x>",
    "<textarea",
    "[a]: /u",
    "[a]:",
    "/u \"t\"",
    "\"t\"",
    "'t' x",
    "[a]: /u 't'",
    "[a]",
    "[a]: <u> (t)",
    "[a b]: (x(y)) \"t",
    "[a]: u\\)",
    "# h #",
    "## h ##  ",
    "###",
    "#  ",
    "# ",
    "## #",
    "#\t",
    "### ###  ",
    "#7",
    "```rs  ",
    "~~~~",
    "=",
    "- - -",
    "***",
    "_ _ _",
    "1) x",
    "   ```",
    "\t\tx",
    "é$$",
    "$$ é $$",
    "x ``` y",
    "$$ x $$ ",
    "x $$ y $$",
];

fn project(state: &State) -> String {
    let mut out = describe(state);
    if let Leaf::Paragraph(d) = state.leaf {
        out.push_str(&d.describe());
    }
    out
}

fn char_at(line: &str, byte: usize) -> String {
    line.get(..byte)
        .map_or_else(|| format!("?{byte}"), |p| p.chars().count().to_string())
}

fn show_event(line: &str, e: &Event) -> String {
    let c = |b: usize| char_at(line, b);
    match *e {
        Event::Close => "C".to_owned(),
        Event::Quote(a) => format!("Q:{}", c(a)),
        Event::List(p, o) => format!("L:{}:{}", c(p), u8::from(o)),
        Event::Item(p, a, e) => format!("I:{}:{}:{}", c(p), c(a), c(e)),
        Event::Para(a, l) => format!("P:{}:{}", c(a), c(l)),
        Event::ParaLine(a, l) => format!("PL:{}:{}", c(a), c(l)),
        Event::Setext(lv) => format!("S:{lv}"),
        Event::Atx(a, lv, s, e) => format!("A:{}:{lv}:{}:{}", c(a), c(s), c(e)),
        Event::Rule(a) => format!("R:{}", c(a)),
        Event::Fence(a, Some((s, e))) => format!("F:{}:{}:{}", c(a), c(s), c(e)),
        Event::Fence(a, None) => format!("F:{}:-", c(a)),
        Event::Code(s, l, _, sh) => format!("K:{}:{}:{}", c(s), c(l), u8::from(sh)),
        Event::Blank => "B".to_owned(),
        Event::FenceEnd => "FE".to_owned(),
        Event::Indented(s, l, _) => format!("IN:{}:{}", c(s), c(l)),
        Event::Math(a) => format!("M:{}", c(a)),
        Event::MathLine(s, e, _) => format!("ML:{}:{}", c(s), c(e)),
        Event::MathEnd(a) => format!("ME:{}", c(a)),
        Event::Html(a) => format!("H:{}", c(a)),
        Event::HtmlEnd => "HE".to_owned(),
    }
}

fn encode(tag: &str, lines: &[String]) -> String {
    let mut question = format!("{tag} {}", lines.len());
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            question.push_str(" 10");
        }
        for ch in line.chars() {
            write!(question, " {}", u32::from(ch)).expect("writing to a String");
        }
    }
    question
}

fn event_case(rng: &mut Rng) -> Case {
    let lines: Vec<String> = (0..1 + rng.below(10))
        .map(|_| {
            let body = if rng.below(2) == 0 {
                EVENT_BODIES[rng.below(EVENT_BODIES.len())]
            } else {
                STEP_BODIES[rng.below(STEP_BODIES.len())]
            };
            format!("{}{body}", STEP_PREFIXES[rng.below(STEP_PREFIXES.len())])
        })
        .collect();
    events_case(lines)
}

const FIXED_LINES: &[&[&str]] = &[
    &["> a", "10) b"],
    &["> a", "lazy", "<a href=\"x\">", " 10) [b]:", "==="],
];

fn fixed_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for lines in FIXED_LINES {
        let lines: Vec<String> = lines.iter().map(|l| (*l).to_owned()).collect();
        cases.push(Case {
            question: state_question(&lines),
            expected: state_trace(&lines),
            label: format!("{lines:?}"),
        });
        cases.push(events_case(lines));
    }
    cases
}

fn events_case(lines: Vec<String>) -> Case {
    let mut state = State::default();
    let mut shown = Vec::new();
    for line in &lines {
        let (next, events) = step(&state, line);
        let evs: Vec<String> = events.iter().map(|e| show_event(line, e)).collect();
        shown.push(format!("{}={}", project(&next), evs.join(",")));
        state = next;
    }
    Case {
        question: encode("E", &lines),
        expected: shown.join(" "),
        label: format!("{lines:?}"),
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

struct Case {
    question: String,
    expected: String,
    label: String,
}

fn step_case(rng: &mut Rng) -> Case {
    let lines: Vec<String> = (0..1 + rng.below(10))
        .map(|_| {
            format!(
                "{}{}",
                STEP_PREFIXES[rng.below(STEP_PREFIXES.len())],
                STEP_BODIES[rng.below(STEP_BODIES.len())]
            )
        })
        .collect();
    Case {
        question: state_question(&lines),
        expected: state_trace(&lines),
        label: format!("{lines:?}"),
    }
}

fn spans(blocks: &[crate::Block]) -> String {
    blocks
        .iter()
        .map(|b| format!("{} {}", b.span().start, b.span().end))
        .collect::<Vec<_>>()
        .join(" ")
}

fn boundaries(text: &str) -> Vec<usize> {
    text.char_indices()
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect()
}

fn fragment_text(rng: &mut Rng) -> String {
    (0..rng.below(30))
        .map(|_| FRAGMENTS[rng.below(FRAGMENTS.len())])
        .collect::<String>()
        + &"$$\nx\n".repeat(rng.below(2))
}

fn splice_case(rng: &mut Rng) -> Option<Case> {
    let old = fragment_text(rng);
    let bounds = boundaries(&old);
    let a = bounds[rng.below(bounds.len())];
    let b = bounds[rng.below(bounds.len())];
    let (start, old_end) = (a.min(b), a.max(b));
    let insert = ["", "a", "\n", "$$", "> ", "- ", "```\n", "\n\n"][rng.below(8)];
    let new = format!("{}{insert}{}", &old[..start], &old[old_end..]);
    let edit = Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let previous = parse(&old);
    let parts = splice_parts(&previous, &new, edit)?;
    let result = reparse(&previous, &new, edit).ok()?.document.blocks();
    let old_blocks = previous.blocks();
    let mut question = format!(
        "S {} {} {} {} {} {}",
        edit.new_end,
        edit.old_end,
        parts.keep,
        u8::from(parts.resume.is_some()),
        parts.resume.unwrap_or(0),
        old_blocks.len()
    );
    for b in &old_blocks {
        write!(question, " {} {}", b.span().start, b.span().end).expect("writing to a String");
    }
    write!(question, " {}", parts.fresh.len()).expect("writing to a String");
    for s in &parts.fresh {
        write!(question, " {} {}", s.start, s.end).expect("writing to a String");
    }
    Some(Case {
        question,
        expected: format!("blocks {}", spans(&result)),
        label: format!("{old:?} -> {new:?}"),
    })
}

fn tag(kind: &BlockKind) -> String {
    match kind {
        BlockKind::Heading { level, .. } => format!("h{level}"),
        BlockKind::Paragraph => "p".to_owned(),
        BlockKind::BlockQuote => "q".to_owned(),
        BlockKind::List { ordered } => format!("l{}", u8::from(*ordered)),
        BlockKind::ListItem(_) => "i".to_owned(),
        BlockKind::FencedCode { .. } => "f".to_owned(),
        BlockKind::IndentedCode { .. } => "c".to_owned(),
        BlockKind::DisplayMath { closed, .. } => format!("m{}", u8::from(*closed)),
        BlockKind::ThematicBreak => "r".to_owned(),
        BlockKind::Html => "H".to_owned(),
        BlockKind::LinkDefinitions => "d".to_owned(),
        BlockKind::Frontmatter(_) => "F".to_owned(),
    }
}

fn tree(text: &str, block: &Block) -> String {
    enum Frame {
        Open(usize),
        Sep,
        Close,
    }
    let mut out = String::new();
    let mut stack = vec![Frame::Open(0)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Sep => out.push(' '),
            Frame::Close => out.push(')'),
            Frame::Open(idx) => {
                let node = &block[idx];
                write!(
                    out,
                    "{}:{}:{}",
                    tag(&node.kind),
                    char_at(text, node.span.start),
                    char_at(text, node.span.end)
                )
                .expect("writing to a String");
                let children: Vec<usize> = block.children(idx).collect();
                if !children.is_empty() {
                    out.push('(');
                    stack.push(Frame::Close);
                    for (i, &c) in children.iter().enumerate().rev() {
                        stack.push(Frame::Open(c));
                        if i > 0 {
                            stack.push(Frame::Sep);
                        }
                    }
                }
            }
        }
    }
    out
}

const DEEP: &[&str] = &["> ", "- ", "1. ", ">", "* "];

fn build_text(rng: &mut Rng) -> String {
    let mut text = fragment_text(rng);
    if rng.below(8) == 0 {
        let prefix = DEEP[rng.below(DEEP.len())].repeat(60 + rng.below(10));
        let bounds = boundaries(&text);
        let at = bounds[rng.below(bounds.len())];
        let tail = ["x\n", "x", "\n", "```\n", "$$\n", "- a\n  b\n"][rng.below(6)];
        text = format!("{}{prefix}{tail}{}", &text[..at], &text[at..]);
    }
    text
}

fn build_case(rng: &mut Rng) -> Case {
    let text = build_text(rng);
    let blocks = build::run(&text, 0, |_| false).blocks;
    let mut question = format!("B {}", text.chars().count());
    for ch in text.chars() {
        write!(question, " {}", u32::from(ch)).expect("writing to a String");
    }
    let trees: Vec<String> = blocks.iter().map(|t| tree(&text, &t.block)).collect();
    Case {
        question,
        expected: format!("tree {}", trees.join(" ")),
        label: format!("{text:?}"),
    }
}

fn char_spans(text: &str) -> String {
    lines::lines(text, 0, text.len())
        .map(|(a, b)| format!("{} {}", char_at(text, a), char_at(text, b)))
        .collect::<Vec<_>>()
        .join(" ")
}

fn codes(text: &str) -> String {
    let mut out = text.chars().count().to_string();
    for ch in text.chars() {
        write!(out, " {}", u32::from(ch)).expect("writing to a String");
    }
    out
}

const EDIT_TEXTS: &[&str] = &["", "\n", "\r", "\r\n", "a", "\n\n", "é\r\n"];

fn edit_text(rng: &mut Rng) -> String {
    match rng.below(4) {
        0 => String::new(),
        1 => (0..1 + rng.below(6))
            .map(|_| ["a", "\n", "\r", "\r\n", "é", " "][rng.below(6)])
            .collect(),
        _ => fragment_text(rng),
    }
}

fn line_case(rng: &mut Rng) -> Case {
    let text = edit_text(rng);
    Case {
        question: format!("N {}", codes(&text)),
        expected: format!("lines {}", char_spans(&text)),
        label: format!("{text:?}"),
    }
}

fn edit_bounds(rng: &mut Rng, old: &str) -> (usize, usize) {
    let bounds = boundaries(old);
    let pick = |rng: &mut Rng| bounds[rng.below(bounds.len())];
    let crlf: Vec<usize> = old.match_indices("\r\n").map(|(i, _)| i + 1).collect();
    let newlines: Vec<usize> = old.match_indices('\n').map(|(i, _)| i).collect();
    match rng.below(5) {
        0 if !crlf.is_empty() => {
            let at = crlf[rng.below(crlf.len())];
            (at, at)
        }
        1 if !newlines.is_empty() => {
            let at = newlines[rng.below(newlines.len())];
            (at, at + 1)
        }
        2 => (old.len(), old.len()),
        _ => {
            let (a, b) = (pick(rng), pick(rng));
            (a.min(b), a.max(b))
        }
    }
}

fn edit_case(rng: &mut Rng) -> Case {
    let old = edit_text(rng);
    let (start, old_end) = edit_bounds(rng, &old);
    let insert = EDIT_TEXTS[rng.below(EDIT_TEXTS.len())];
    let new = format!("{}{insert}{}", &old[..start], &old[old_end..]);
    Case {
        question: format!(
            "G {} {} {} {}",
            codes(&old),
            char_at(&old, start),
            char_at(&old, old_end),
            codes(insert)
        ),
        expected: format!("edit {} | {}", char_spans(&old), char_spans(&new)),
        label: format!("{old:?} [{start}..{old_end}] -> {insert:?}"),
    }
}

fn document_case(rng: &mut Rng) -> Case {
    let text = fragment_text(rng);
    let doc = parse(&text);
    let mut question = format!("D {}", text.len());
    for b in doc.blocks() {
        write!(question, " {} {}", b.span().start, b.span().end).expect("writing to a String");
    }
    let gaps: Vec<String> = doc
        .gaps()
        .iter()
        .map(|g| format!("{} {}", g.start, g.end))
        .collect();
    Case {
        question,
        expected: format!("gaps {}", gaps.join(" ")),
        label: format!("{text:?}"),
    }
}

pub(crate) fn build_model() -> PathBuf {
    let lean_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean");
    lake_build::lake_build(&lean_dir, &[]).expect("lake builds the models");
    lean_dir.join(".lake/build/bin/anthology-parse-model")
}

pub(crate) fn ask_with(model: &PathBuf, questions: &[String]) -> Vec<String> {
    let mut child = Command::new(model)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the Lean model starts");
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let input: String = questions.iter().map(|q| format!("{q}\n")).collect();
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(input.as_bytes())
            .expect("the Lean model reads its input");
    });
    let stdout = child.stdout.take().expect("stdout is piped");
    let answers: Vec<String> = BufReader::new(stdout)
        .lines()
        .map(|l| l.expect("the Lean model writes lines"))
        .collect();
    writer.join().expect("the writer thread finishes");
    assert!(child.wait().expect("the Lean model exits").success());
    answers
}

fn ask_model(questions: &[String]) -> Vec<String> {
    ask_with(&build_model(), questions)
}

pub(crate) fn state_question(lines: &[String]) -> String {
    encode("T", lines)
}

pub(crate) fn state_trace(lines: &[String]) -> String {
    let mut state = State::default();
    let mut states = vec![project(&state)];
    for line in lines {
        state = step(&state, line).0;
        states.push(project(&state));
    }
    states.join(" ")
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_model_matches_rust() {
    let mut rng = Rng(test_knobs::generator_seed(0x5eed_1234_abcd_0001));
    let mut cases = fixed_cases();
    for _ in 0..test_knobs::scaled(20_000) {
        cases.push(step_case(&mut rng));
    }
    let mut splices = 0;
    let wanted_splices = test_knobs::scaled(4000);
    while splices < wanted_splices {
        if let Some(case) = splice_case(&mut rng) {
            cases.push(case);
            splices += 1;
        }
    }
    for _ in 0..test_knobs::scaled(2000) {
        cases.push(document_case(&mut rng));
    }
    for _ in 0..test_knobs::scaled(20_000) {
        cases.push(event_case(&mut rng));
    }
    for _ in 0..test_knobs::scaled(BUILDS) {
        cases.push(build_case(&mut rng));
    }
    for _ in 0..test_knobs::scaled(LINES) {
        cases.push(line_case(&mut rng));
        cases.push(edit_case(&mut rng));
    }
    cases.extend(fixed_inline_cases());
    cases.extend(class_cases());
    for _ in 0..test_knobs::scaled(4000) {
        cases.push(inline_case(&mut rng));
    }
    let questions: Vec<String> = cases.iter().map(|c| c.question.clone()).collect();
    let answers = ask_model(&questions);
    assert_eq!(answers.len(), cases.len());
    for (case, answer) in cases.iter().zip(&answers) {
        assert_eq!(
            answer.trim_end(),
            case.expected.trim_end(),
            "{}\n{}",
            case.label,
            case.question
        );
    }
    let steps = cases.iter().filter(|c| c.question.starts_with('T')).count();
    let events = cases.iter().filter(|c| c.question.starts_with('E')).count();
    let builds = cases.iter().filter(|c| c.question.starts_with('B')).count();
    let splits = cases.iter().filter(|c| c.question.starts_with('N')).count();
    let edits = cases.iter().filter(|c| c.question.starts_with('G')).count();
    let inlines = cases.iter().filter(|c| c.question.starts_with('I')).count();
    let classes = cases.iter().filter(|c| c.question.starts_with('C')).count();
    let stopped = cases
        .iter()
        .filter(|c| c.question.starts_with("S ") && c.question.split(' ').nth(4) == Some("1"))
        .count();
    println!(
        "{} cases agree: {steps} step traces, {events} event traces, {builds} block trees, {splits} line splits, {edits} line edits, {splices} splices ({stopped} converged), {inlines} inline scans, {classes} class probes, {} documents",
        cases.len(),
        cases.len() - steps - events - builds - splits - edits - splices - inlines - classes
    );
}

const INLINE_PARTS: &[&str] = &[
    "*",
    "**",
    "***",
    "_",
    "__",
    "___",
    "a",
    "b",
    "1",
    " ",
    "(",
    ")",
    "[",
    "]",
    "![",
    "](u)",
    "\\*",
    "\\_",
    "`",
    "``",
    "$",
    "$$",
    "#tag",
    "#a_b",
    "!high",
    "@due(x)",
    "<a>",
    "<https://x.io>",
    "~~",
    "—",
    "é",
    "€",
    "→",
    "😀",
    "ª",
    "²",
    "々",
    "\u{0B}",
    "\u{85}",
    "\u{2028}",
    "\u{A0}",
    "\"",
    ".",
    ",",
    "#x_",
    "!high_",
    "[a](u \"t\")",
    "[a](*b*)",
    "<a@b.c>",
    "<a.b-c@d-e.f>",
    "<a*@b.c>",
    "@",
    "-",
    "<a@",
    ".c>",
    "](b\u{A0}c)",
    "](<b>\u{A0}\"t\")",
    "<a\u{A0}b>",
    "<h:a\u{A0}b>",
    "\t",
];

fn inline_case_for(text: &str, tokens: bool) -> Case {
    let chars: Vec<char> = text.chars().collect();
    let mut question = format!("I {} {}", usize::from(tokens), chars.len());
    for ch in &chars {
        write!(question, " {}", u32::from(*ch)).expect("writing to a String does not fail");
    }
    let found = inline::scan(text, &[Span::new(0, text.len())], tokens);
    let mut expected = String::from("inlines");
    let to_char = |byte: usize| text[..byte].chars().count();
    for item in &found {
        let target = match item {
            Inline::Link { target, .. } => Some(*target),
            _ => None,
        };
        let (kind, span, content, marker) = match item {
            Inline::Code { span, content } => ("code", *span, content.span, "-"),
            Inline::Math { span, content, .. } => ("math", *span, content.span, "-"),
            Inline::Link { span, label, .. } => ("link", *span, *label, "-"),
            Inline::Autolink { span, target } => ("autolink", *span, *target, "-"),
            Inline::EmailAutolink { span, address } => ("email", *span, *address, "-"),
            Inline::Html { span } => ("html", *span, *span, "-"),
            Inline::Tag { span, name, .. } => ("tag", *span, *name, "-"),
            Inline::TaskToken { span, arg, .. } => ("token", *span, *arg, "-"),
            Inline::Priority { span, .. } => ("prio", *span, *span, "-"),
            Inline::Emphasis {
                span,
                content,
                marker,
            } => (
                "em",
                *span,
                *content,
                match marker {
                    EmphasisMarker::Star => "*",
                    EmphasisMarker::Underscore => "_",
                },
            ),
            Inline::Strong {
                span,
                content,
                marker,
            } => (
                "strong",
                *span,
                *content,
                match marker {
                    EmphasisMarker::Star => "*",
                    EmphasisMarker::Underscore => "_",
                },
            ),
        };
        write!(
            expected,
            " {kind} {} {} {} {} {marker}",
            to_char(span.start),
            to_char(span.end),
            to_char(content.start),
            to_char(content.end),
        )
        .expect("writing to a String does not fail");
        if let Some(target) = target {
            write!(
                expected,
                " {} {}",
                to_char(target.start),
                to_char(target.end)
            )
            .expect("writing to a String does not fail");
        }
    }
    Case {
        label: format!("inline tokens={tokens} text={text:?}"),
        question,
        expected,
    }
}

fn fixed_inline_cases() -> Vec<Case> {
    let inputs = [
        "*a*",
        "**a**",
        "***a***",
        "_a_",
        "__a__",
        "___a___",
        "a*b*c",
        "foo_bar_baz",
        "* a *",
        "foo***bar**baz",
        "\\*a*",
        "\\_a_",
        "`*a*`",
        "$a*b*c$",
        "*`a`*",
        "*$x$*",
        "[*a*](b)",
        "[*a](b) c*",
        "*[a](b)*",
        "*a _b* c_",
        "**",
        "~~a~~",
        "#foo_bar_",
        "*#tag*",
        "**#urgent**",
        "_#note_",
        "__#note__",
        "**!high**",
        "_!high_",
        "**@due(2026-01-01)**",
        "a*#b*",
        "foo#bar",
        "**a**#tag",
        "*a* *b*",
        "(_a_)",
        "—*a*—",
        "_see #foo_",
        "#__init__",
        "_a_ #__init__",
        "_a_ #foo_",
        "__see #foo__",
        "*see #foo_*",
        "_see #foo_ bar_",
        "_x !high_",
        "!high_",
        "_x [ #foo_](u)",
        "_x [ #foo_ y",
        "#a-_*b*",
        "[a](*b*)",
        "[a](u \"*t*\")",
        "€*a*€",
        "→*a*→",
        "😀*a*😀",
        "ª*a*ª",
        "²_a_²",
        "々_a_々",
        "a\u{0B}*b*",
        "*a*\u{85}",
        "*\u{2028}a*",
        "*\u{A0}a*",
        "#a²",
        "#々",
        "\"*a*\"",
        ".*a*.",
        "*a <b*@c.de>",
        "<foo@bar.example.com>",
        "<a.b!#$%&'*+/=?^_`{|}~-@c-d.e>",
        "<*a*@b.c>*",
        "*<a@b.c>*",
        "_<a_@b.c>_",
        "<a@b>",
        "<@b.c>",
        "<a@-b.c>",
        "<a@b-.c>",
        "<a@b.>",
        "<a@.b>",
        "<a@b..c>",
        "<a@b_c.d>",
        "<a b@c.d>",
        "<a@b.c",
        "<a\\@b.c>",
        "<http://a@b.c>",
        "<a@b.c>>",
        "\\<a@b.c>",
        "`<a@b.c>`",
        "[<a@b.c>](u)",
        "[a](b\u{A0}c)",
        "[a](\u{A0}b)",
        "[a](b\u{A0}\"t\")",
        "[a](<b>\u{A0}\"t\")",
        "[a](<b\u{A0}c>)",
        "[a](b \"t\u{A0}\")",
        "[a](b\u{2003}c)",
        "[a](b\u{85}c)",
        "[a](b\tc)",
        "[a](b\t\"t\")",
        "[a](b c)",
        "[a](<b c>)",
        "[a]( b )",
        "[a](b(c\u{A0}d))",
        "<h:a\u{A0}b>",
        "<h:a b>",
        "<a\u{A0}x=y>",
        "<a x=y\u{A0}z>",
        "<a x=y>",
    ];
    let labels = [62, 63, 64].map(|n| format!("<a@{}.c> <a@c.{}>", "b".repeat(n), "d".repeat(n)));
    let mut out = Vec::new();
    for text in inputs
        .iter()
        .copied()
        .chain(labels.iter().map(String::as_str))
    {
        out.push(inline_case_for(text, true));
        out.push(inline_case_for(text, false));
    }
    out
}

fn inline_case(rng: &mut Rng) -> Case {
    let len = rng.below(18);
    let mut text = String::new();
    for _ in 0..len {
        text.push_str(INLINE_PARTS[rng.below(INLINE_PARTS.len())]);
    }
    let tokens = rng.below(2) == 1;
    inline_case_for(&text, tokens)
}

fn run_checker(model: &std::path::Path, args: &[&str], input: &str) -> String {
    let checker = model.with_file_name("anthology-parse-check");
    let mut child = Command::new(checker)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the T2b checker starts");
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let input = input.to_owned();
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(input.as_bytes())
            .expect("the T2b checker reads its input");
    });
    let output = child.wait_with_output().expect("the T2b checker exits");
    writer.join().expect("the writer thread finishes");
    let report = String::from_utf8(output.stdout).expect("the T2b checker writes UTF-8");
    assert!(output.status.success(), "{args:?}\n{report}");
    report
}

const CHECK_TEMPLATES: usize = 38;

fn escape(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('\t', "\\t")
}

fn check_depth(var: Result<String, std::env::VarError>) -> u32 {
    match var {
        Err(std::env::VarError::NotPresent) => 4,
        Ok(v) => match v.parse() {
            Ok(0) => panic!(
                "ANTHOLOGY_CHECK_DEPTH=0 would enumerate a single document of depth 0; it is 1 or more"
            ),
            Ok(depth) => depth,
            Err(e) => panic!("ANTHOLOGY_CHECK_DEPTH={v:?} is not a depth: {e}"),
        },
        Err(e) => panic!("ANTHOLOGY_CHECK_DEPTH is not a depth: {e}"),
    }
}

#[test]
fn the_check_depth_is_4_unless_set_and_never_0() {
    assert_eq!(check_depth(Err(std::env::VarError::NotPresent)), 4);
    assert_eq!(check_depth(Ok("1".to_owned())), 1);
    assert_eq!(check_depth(Ok("6".to_owned())), 6);
    for (value, message) in [
        (
            Ok("0".to_owned()),
            "ANTHOLOGY_CHECK_DEPTH=0 would enumerate a single document of depth 0; it is 1 or more",
        ),
        (
            Ok("four".to_owned()),
            "ANTHOLOGY_CHECK_DEPTH=\"four\" is not a depth: invalid digit found in string",
        ),
    ] {
        let refused = std::panic::catch_unwind(|| check_depth(value));
        let payload = refused.expect_err(message);
        assert_eq!(
            payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied()),
            Some(message)
        );
    }
}

#[test]
#[ignore = "a bounded check of the T2b rules deferred to #36 (kind, cover, line alignment, containers, leaves); needs the Lean toolchain; run with --ignored"]
fn t2b_checker_accepts_the_spec_examples_and_enumerated_documents_and_catches_every_wrong_builder()
{
    let model = build_model();
    let examples = crate::conformance::spec_examples();
    let input: String = examples.iter().map(|e| escape(e) + "\n").collect();
    assert_eq!(examples.len(), 652);
    let spec = run_checker(&model, &["spec"], &input);
    assert!(spec.contains("total 652 fails 0"), "{spec}");
    test_knobs::check();
    let depth = check_depth(std::env::var("ANTHOLOGY_CHECK_DEPTH"));
    let documents: usize = (0..=depth).map(|k| CHECK_TEMPLATES.pow(k)).sum();
    let enumerated = run_checker(&model, &["enum", &depth.to_string()], "");
    assert!(
        enumerated.contains(&format!("total {documents} fails 0")),
        "{enumerated}"
    );
    let wrong = run_checker(&model, &["wrong"], "");
    assert!(wrong.contains("wrong builders not caught 0"), "{wrong}");
    println!("{spec}{enumerated}{wrong}");
}

const UNICODE_TABLES: &str = "AnthologyParse/InlineUnicode.lean";

type Class = (&'static str, fn(char) -> bool);

fn unicode_classes() -> [Class; 4] {
    [
        ("punctRanges", inline::is_cm_punct),
        ("spaceRanges", |c| {
            inline::is_cm_whitespace(c) && !matches!(c, '\t' | '\n' | '\x0C' | '\r')
        }),
        ("letterRanges", inline::is_letter),
        ("markDigitRanges", inline::is_mark_or_digit),
    ]
}

fn ranges_above_ascii(class: fn(char) -> bool) -> Vec<(u32, u32)> {
    let mut out: Vec<(u32, u32)> = Vec::new();
    for ch in (128..=u32::from(char::MAX)).filter_map(char::from_u32) {
        if !class(ch) {
            continue;
        }
        let n = u32::from(ch);
        match out.last_mut() {
            Some(last) if last.1 + 1 == n => last.1 = n,
            _ => out.push((n, n)),
        }
    }
    out
}

fn unicode_tables_lean() -> String {
    let mut text = String::from("namespace AnthologyParse.Inline\n");
    for (name, class) in unicode_classes() {
        let ranges = ranges_above_ascii(class);
        write!(text, "\ndef {name} : List (Nat × Nat) := [").expect("writing to a String");
        for (k, (lo, hi)) in ranges.iter().enumerate() {
            let sep = if k == 0 { "" } else { "," };
            let gap = if k % 8 == 0 { "\n  " } else { " " };
            write!(text, "{sep}{gap}({lo}, {hi})").expect("writing to a String");
        }
        text.push_str("\n]\n");
    }
    text.push_str("\nend AnthologyParse.Inline\n");
    text
}

fn class_bits(ch: char) -> String {
    let bits = [
        inline::is_cm_whitespace(ch),
        inline::is_cm_punct(ch),
        inline::is_letter(ch),
        inline::is_tag_char(ch),
    ];
    bits.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn class_probe_points() -> Vec<u32> {
    let mut points: Vec<u32> = (0..0x300).collect();
    for (_, class) in unicode_classes() {
        for (lo, hi) in ranges_above_ascii(class) {
            points.extend([lo.saturating_sub(1), lo, hi, hi + 1]);
        }
    }
    points.extend([0x0B, 0x85, 0x2028, 0x2029, 0xFEFF, 0x1F600, 0x10FFFF]);
    points.sort_unstable();
    points.dedup();
    points.retain(|&n| char::from_u32(n).is_some());
    points
}

fn class_cases() -> Vec<Case> {
    class_probe_points()
        .chunks(200)
        .map(|chunk| {
            let mut question = String::from("C");
            let mut expected = String::from("classes");
            for &n in chunk {
                let ch = char::from_u32(n).expect("probe points are chars");
                write!(question, " {n}").expect("writing to a String");
                write!(expected, " {}", class_bits(ch)).expect("writing to a String");
            }
            Case {
                label: format!("character classes from {}", chunk[0]),
                question,
                expected,
            }
        })
        .collect()
}

#[test]
fn the_lean_unicode_tables_are_generated_from_the_rust_classes() {
    for ch in (0u8..128).map(char::from) {
        assert_eq!(inline::is_cm_punct(ch), ch.is_ascii_punctuation(), "{ch:?}");
        assert_eq!(
            inline::is_cm_whitespace(ch),
            matches!(ch, '\t' | '\n' | '\x0C' | '\r' | ' '),
            "{ch:?}"
        );
        assert_eq!(inline::is_letter(ch), ch.is_ascii_alphabetic(), "{ch:?}");
        assert_eq!(inline::is_mark_or_digit(ch), ch.is_ascii_digit(), "{ch:?}");
    }
    let path = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean")
        .join(UNICODE_TABLES);
    let expected = unicode_tables_lean();
    let found = std::fs::read_to_string(&path).unwrap_or_default();
    if found != expected {
        let fresh = std::env::temp_dir().join("InlineUnicode.lean");
        std::fs::write(&fresh, &expected).expect("the temporary directory is writable");
        panic!(
            "lean/{UNICODE_TABLES} is stale; the tables generated from the Rust classes are in {}",
            fresh.display()
        );
    }
}
