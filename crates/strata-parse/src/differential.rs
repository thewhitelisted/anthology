use std::collections::BTreeMap;
use std::fmt::Write as _;

use proptest::prelude::*;

use crate::model::{Block, BlockKind};
use crate::{frontmatter, oracle, parse};

pub(crate) const FRAGMENTS: &[&str] = &[
    "$",
    "\\",
    "`",
    "```",
    "~~~",
    "---",
    "- ",
    "- [ ] ",
    "1. ",
    "2) ",
    "> ",
    ">",
    "<?",
    "?>",
    "?",
    "<div>",
    "[a]: /u",
    "\"t\"",
    "#",
    "# ",
    "a",
    "b c",
    "    ",
    "\t",
    " ",
    "\n",
    "\n",
    "\n",
    "\n\n",
    "\r\n",
    "\r",
    "é",
    "===",
    "- - ",
    "> - ",
    "- > ",
    "   ",
    "[b]:\n",
    "[b]:\n/u\n",
    "[b]: /u\n\"t\"\n",
    "[b]:\n/u\n'multi\nline'\n",
    "[b\nc]: /u\n",
    "1.\n",
    "-\n",
    "*\n",
    "    >\n",
    "===\n",
    "---\n",
    "lazy\n",
    "> a\nlazy\n",
    "- a\nlazy\n",
    "<script>",
    "</script>",
    "<pre>",
    "</pre>",
    "<style>",
    "</style>",
    "<textarea>",
    "</textarea>",
    "<!--",
    "-->",
    "<![CDATA[",
    "]]>",
    "<!X",
    "</div>",
    "<table>",
    "<a href=\"x\">",
    "<x-y>",
    "````",
    "~~~~",
    "``` x\n",
    "-\t",
    "10) ",
    "* ",
    "    - ",
    "  > ",
    "+ ",
    "***",
    "_ _ _",
    "0. ",
    "<a\n",
    "[c]: <u v> 't'\n",
    "(t)",
    "[d]: /u (t\n",
    "&amp;",
    "\\[e]: /u\n",
];

pub(crate) const PREFIXES: &[&str] = &[
    "", "", "- ", "> ", "1. ", "  ", "   ", "    ", "- - ", "> - ", "- > ", "> > ", ">", "\t",
    "-\t", "10) ", "* ", "+ ", "  > ", ">     ", "      ", " \t", ">\t", "- \t", "1.  ",
];

pub(crate) const BODIES: &[&str] = &[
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
    "[a]: /u",
    "?>",
    "# h",
    "[b]:",
    "[b]: /u",
    "/u",
    "\"t\"",
    "'multi",
    "line'",
    "(t)",
    "[b",
    "c]: /u",
    "1.",
    "-",
    "*",
    ">",
    "    >",
    "</div>",
    "<pre>",
    "</pre>",
    "<script>",
    "</script>",
    "<!--",
    "-->",
    "<?",
    "<![CDATA[",
    "]]>",
    "<!X",
    "<x-y>",
    "````",
    "lazy",
    "\tx",
    "  x",
    "    x",
    "2. x",
    "1) x",
    "* * *",
    "<a b=\"c\">",
    "</a>",
    "~~~ rs",
    "``` `x",
];

pub(crate) fn strip(blocks: &[Block]) -> Vec<Block> {
    blocks
        .iter()
        .map(|b| Block {
            span: b.span,
            kind: b.kind.clone(),
            children: strip(&b.children),
            inlines: Vec::new(),
        })
        .collect()
}

fn tree(out: &mut String, blocks: &[Block], depth: usize, text: &str) {
    for b in blocks {
        let kind = match &b.kind {
            BlockKind::Heading { level, content } => {
                format!("h{level} {:?} {:?}", content.span, content.lines)
            }
            BlockKind::FencedCode { info, content } => {
                format!("fence {info:?} {:?} {:?}", content.span, content.lines)
            }
            BlockKind::IndentedCode { content } => {
                format!("indented {:?} {:?}", content.span, content.lines)
            }
            BlockKind::ListItem(item) => {
                format!("item d{} {:?} {:?}", item.depth, item.marker, item.task)
            }
            other => format!("{other:?}"),
        };
        let slice = b.span.slice(text).unwrap_or("?");
        writeln!(out, "{}{kind} {:?} {slice:?}", "  ".repeat(depth), b.span)
            .expect("writing to a String does not fail");
        tree(out, &b.children, depth + 1, text);
    }
}

pub(crate) fn show(text: &str, blocks: &[Block]) -> String {
    let mut out = String::new();
    tree(&mut out, blocks, 0, text);
    out
}

fn lone_cr(text: &str) -> bool {
    let b = text.as_bytes();
    b.iter()
        .enumerate()
        .any(|(i, &c)| c == b'\r' && b.get(i + 1) != Some(&b'\n'))
}

fn fence_closer_then_tab(text: &str) -> bool {
    text.split(['\n', '\r']).any(|line| {
        let body = line.trim_start_matches([' ', '>']);
        let rest = body.trim_start_matches('`');
        let rest = if rest.len() == body.len() {
            body.trim_start_matches('~')
        } else {
            rest
        };
        body.len() - rest.len() >= 3 && rest.contains('\t') && rest.trim().is_empty()
    })
}

fn wide_indent_markers(line: &str, need_tab: bool) -> Vec<usize> {
    let mut found = Vec::new();
    let mut col = 0;
    let mut run_start = 0;
    let mut tab = false;
    let mut after_marker = false;
    for (i, c) in line.char_indices() {
        match c {
            ' ' => col += 1,
            '\t' => {
                tab = true;
                col += 4 - col % 4;
            }
            '>' => {
                let need = if after_marker { 5 } else { 4 };
                if col - run_start >= need && (tab || !need_tab) {
                    found.push(i);
                }
                col += 1;
                run_start = col;
                tab = false;
                after_marker = true;
            }
            _ => break,
        }
    }
    found
}

fn tab_indented_quote(text: &str) -> bool {
    text.split(['\n', '\r'])
        .any(|line| !wide_indent_markers(line, true).is_empty())
}

fn raw_html(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    ["<pre", "<script", "<style", "<textarea"]
        .iter()
        .any(|t| lower.contains(t))
}

fn only_markers(text: &str, a: usize, b: usize) -> bool {
    text.get(a.min(b)..a.max(b))
        .is_some_and(|s| s.bytes().all(|c| c.is_ascii_whitespace() || c == b'>'))
}

fn empty_item(block: &Block) -> bool {
    matches!(block.kind, BlockKind::ListItem(_)) && block.children.is_empty()
}

fn loose_end(block: &Block) -> bool {
    empty_item(block) || matches!(block.kind, BlockKind::Html)
}

fn blank_lines_between(text: &str, from: usize, to: usize) -> bool {
    let b = text.as_bytes();
    from < to
        && to <= b.len()
        && (from == 0 || b[from - 1] == b'\n')
        && (to == b.len() || b[to - 1] == b'\n')
        && b[from..to]
            .iter()
            .all(|&c| matches!(c, b' ' | b'\t' | b'\r' | b'\n'))
}

pub(crate) const TRAILING_BLANKS: &str = "TB: pulldown ends an item or list over the trailing blank lines after its last content line (CommonMark defines no source positions; user ruling R2)";

pub(crate) fn trailing_blank_ends(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|(a, b)| {
            a.kind == b.kind
                && a.span.start == b.span.start
                && (a.span.end == b.span.end
                    || (matches!(a.kind, BlockKind::List { .. } | BlockKind::ListItem(_))
                        && blank_lines_between(text, a.span.end, b.span.end)))
                && trailing_blank_ends(text, &a.children, &b.children)
        })
}

fn definition_paragraphs(text: &str, blocks: &[Block], out: &mut Vec<crate::Span>) {
    for b in blocks {
        if matches!(b.kind, BlockKind::Paragraph | BlockKind::Heading { .. })
            && b.span
                .slice(text)
                .is_some_and(|s| s.trim_start().starts_with('[') && s.contains("]:"))
        {
            out.push(b.span);
        }
        definition_paragraphs(text, &b.children, out);
    }
}

fn without_paragraphs_in(blocks: &[Block], spans: &[crate::Span]) -> Vec<Block> {
    blocks
        .iter()
        .filter(|b| {
            !(matches!(
                b.kind,
                BlockKind::Paragraph | BlockKind::Heading { .. } | BlockKind::ThematicBreak
            ) && spans
                .iter()
                .any(|s| s.start <= b.span.start && b.span.end <= s.end))
        })
        .map(|b| Block {
            span: b.span,
            kind: b.kind.clone(),
            children: without_paragraphs_in(&b.children, spans),
            inlines: Vec::new(),
        })
        .collect()
}

fn lazy_line_completes_definition(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    let mut spans = Vec::new();
    definition_paragraphs(text, theirs, &mut spans);
    let ours = without_paragraphs_in(ours, &spans);
    let theirs = without_paragraphs_in(theirs, &spans);
    let comrak = crate::conformance::comrak_verdict_with(text, false);
    (!spans.is_empty()
        && (ours == theirs || same_up_to_span_quirks(text, &ours, &theirs))
        && !matches!(comrak, Verdict::Mismatch(_)))
        || (lazy_setext_destination(text) && matches!(comrak, Verdict::Agree))
}

fn partial_tab_start(text: &str, ours: usize, theirs: usize) -> bool {
    let run_end = text.get(theirs..).map_or(theirs, |r| {
        theirs + r.len() - r.trim_start_matches([' ', '\t']).len()
    });
    theirs < ours && ours <= run_end && text.get(theirs..run_end).is_some_and(|s| s.contains('\t'))
}

fn same_up_to_span_quirks(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|(a, b)| {
            let loose = loose_end(a) || a.children.last().is_some_and(loose_end);
            same_up_to_line_quirks(text, &a.kind, &b.kind)
                && (a.span.start == b.span.start
                    || partial_tab_start(text, a.span.start, b.span.start))
                && (a.span.end == b.span.end
                    || (loose && only_markers(text, a.span.end, b.span.end)))
                && same_up_to_span_quirks(text, &a.children, &b.children)
        })
}

fn marker_garbled(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let bad = match &b.kind {
            BlockKind::ListItem(item) => item.marker.slice(text).is_none_or(|m| {
                let body = m.trim_end_matches(['.', ')']);
                !(matches!(m, "-" | "+" | "*")
                    || (!body.is_empty() && body.bytes().all(|c| c.is_ascii_digit())))
            }),
            _ => false,
        };
        bad || marker_garbled(text, &b.children)
    })
}

fn content_lines(kind: &BlockKind) -> Option<&[crate::Span]> {
    match kind {
        BlockKind::Heading { content, .. }
        | BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content }
        | BlockKind::DisplayMath { content, .. } => Some(&content.lines),
        _ => None,
    }
}

fn with_lines(kind: &BlockKind, lines: &[crate::Span]) -> BlockKind {
    let mut kind = kind.clone();
    match &mut kind {
        BlockKind::Heading { content, .. }
        | BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content }
        | BlockKind::DisplayMath { content, .. } => content.lines = lines.to_vec(),
        _ => {}
    }
    kind
}

fn indented_marker_segment(text: &str, ours: crate::Span, theirs: crate::Span) -> bool {
    let line_start = crate::lines::line_start(text, ours.start);
    let after = ours.start + 1;
    let after = if text.as_bytes().get(after) == Some(&b' ') {
        after + 1
    } else {
        after
    };
    text.as_bytes().get(ours.start) == Some(&b'>')
        && wide_indent_markers(&text[line_start..], false).contains(&(ours.start - line_start))
        && theirs.start == after.min(ours.end)
        && theirs.end == ours.end
}

fn final_tab_line(text: &str, kind: &BlockKind, line: crate::Span) -> bool {
    let whole = &text[crate::lines::line_start(text, line.start)..];
    matches!(kind, BlockKind::FencedCode { .. })
        && line.end == text.len()
        && whole.contains('\t')
        && whole.bytes().all(|c| c == b' ' || c == b'\t')
}

fn same_up_to_line_quirks(text: &str, ours: &BlockKind, theirs: &BlockKind) -> bool {
    match (content_lines(ours), content_lines(theirs)) {
        (Some(x), Some(y)) => {
            let x = match x.split_last() {
                Some((last, rest))
                    if x.len() == y.len() + 1 && final_tab_line(text, ours, *last) =>
                {
                    rest
                }
                _ => x,
            };
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|(l, m)| l == m || indented_marker_segment(text, *l, *m))
                && with_lines(ours, y) == *theirs
        }
        _ => ours == theirs,
    }
}

fn lazy_setext_destination(text: &str) -> bool {
    let lines: Vec<&str> = text.split('\n').collect();
    lines.windows(2).any(|w| {
        let next = w[1]
            .trim_start_matches([' ', '\t', '>', '-', '*', '+'])
            .trim();
        w[0].trim_end().ends_with("]:")
            && !next.is_empty()
            && (next.bytes().all(|c| c == b'=') || next.bytes().all(|c| c == b'-'))
    })
}

pub(crate) const HAND_CHECKED: &[&str] = &[
    "- \t[b]:\n===\n      -\n<x-y>\n",
    "> a\nlazy\n<a href=\"x\">\r\n -\t[b]:\n===\n",
    "- \t[b]:\n===\n      -\n<x-y>\nx\n",
    "> a\nlazy\n<a href=\"x\">\r\n 10) [b]:\n===\n",
    "- \t[b]:\n===\n      -\n<x-y>\n===\n",
    "> a\nlazy\n<a href=\"x\">\r\n\n-\t[b]:\n===\n",
    ">\n\n- a\nlazy\n<x-y>\r\n>>  > 10) [b]:\n===\n    lazy\n    <div>    >\n    >\n&amp;",
    "\\[e]: /u\n>[b]:\n/u\n[b]:\n===\n<x-y>\r\n-->> a\nlazy\n[a]: /u",
    "$-\n\t?>]]>-\n<a\n(t)-\tlazy\n---0. \n\n*\n\t[b]:\n===\n\n\n    >\n> - lazy\n[b\nc]: /u\n> - > </div>```> -     >\n    \n\n  > *\n",
    "b c---``` x\n- > \r\n> a\nlazy\n</style> \"t\"</pre>[b]:\n/u\n'multi\nline'\n      >     >\n  > ---\n>\n\n[b\nc]: /u\n[c]: <u v> 't'\n\n\\[e]: /u\n]]>~~~~~~~- > #&amp;- - [b]:\n/u\n    >\n> - <!--<table>[b]:\n/u\n'multi\nline'\n> - ",
    "---\n-\n0. <a\n\\[e]: /u\n===\n0. [b]:\n===\n <a href=\"x\">\r\n\\[e]: /u\n```&amp;<![CDATA[~~~~",
    ">[b]:\n===\n  > ===\n   </script>\n> > (t)\n- \t\n    x\n-\t<!--\n- > [a]: /u\n- \t<![CDATA[\n-\tc]: /u\n",
    "- > <a b=\"c\">\n10) ```\n  > x\n10) \tx\n> [b]:\n===\n>\t-\n\t[b]: /u\n10) ===\n</script>\n  * * *\n- - x\n> - 2. x\n",
    "- ~~~\n>\t[b]:\n===\n1. ?>\n\n    (t)\n  <a b=\"c\">\n     x\n   ]]>\n\t===\n* \tx\n>\n* * *\n",
    "-\t\tx\n    [a]: /u\n> > *\n> [b]:\n===\n> -\n(t)\n   \"t\"\n><div>\n> - \tx\n* \n",
    "10) x\n1. \"t\"\n> -->\n1. ]]>\nline'\n- - [b]:\n===\n\t===\n</script>\n> - line'\n* \n",
    "(t)\n  *\n- \t[b]:\n===\n      -\n<x-y>\n1. *\n>```\n  > -->\n\t<div>\n````\n> /u\n",
    ">[b]: /u\n  'multi\n>     ]]>\n  ===\n>     line'\n10) <?\n",
    "- > 'multi\n- [b]: /u\n- \t[a]: /u\n      'multi\n  ===\nline'\n- - 2. x\n-\t*\n\t(t)\n- > ]]>\n",
    "- > [b]: /u\n  'multi\n\t===\n  line'\n> ===\n- - ~~~ rs\n>c]: /u\n> - * * *\n10) [b\n  > <a b=\"c\">\n1.  -\n> > 1) x\n- - line'\n",
    "1. -\n-\t[b]:\n    [b]:\n    'multi\n \t    x\n   ===\n \tline'\n-\t>\n-\t\"t\"\n",
    "\t</a>\n+ <x-y>\n> [b]:\n>     ```\n>\t'multi\n===\n  line'\n- > ?>\n> >\n1. /u\n  'multi\n>     x\n- \tc]: /u\n* \"t\"\n> > - x\n",
    "    </a>\n-\tx\n1.  >\n>[b]: /u\n>'multi\n   ===\n>     \tx\n        x\n>\tline'\n  line'\n  # h\n   ```\n",
    "    [b\n* [b]: /u\n> > [a]: /u\n   'multi\n   ===\n\t<x-y>\nline'\n    ]]>\n \t<![CDATA[\n10) <div>\n1. ]]>\n10)   x\n10) [b]:\n",
];

pub(crate) const HAND_CHECKED_CLASS: &str = "hand-checked against spec 0.31.2: the exact tree and its LD/GT/PT/FT/T7/EI/DI family are pinned in exhaustive::SPEC_TREES";

const WHOLE_TEXT_SKIPS: &[&str] = &[
    FRONTMATTER,
    HAND_CHECKED_CLASS,
    "pulldown: lone CR line endings",
    "pulldown: type-1 HTML ends only at its own end tag",
    "pulldown: space then tab before > read as a quote",
    "pulldown: closing fence followed by a tab kept as content",
    "comrak: a raw-tag end tag starts an HTML block",
    "comrak: an empty item keeps a whitespace-only line",
];

pub(crate) fn cases() -> u32 {
    std::env::var("STRATA_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4000)
}

pub(crate) enum Verdict {
    Agree,
    Diverge(&'static str),
    Mismatch(String),
}

pub(crate) const FRONTMATTER: &str = "frontmatter is not CommonMark";

pub(crate) fn pulldown_verdict(text: &str) -> Verdict {
    if frontmatter::locate(text).is_some() {
        return Verdict::Diverge(FRONTMATTER);
    }
    let ours = strip(&parse(text).blocks());
    let theirs = oracle::blocks(text);
    if ours == theirs {
        return Verdict::Agree;
    }
    let class = if HAND_CHECKED.contains(&text) {
        HAND_CHECKED_CLASS
    } else if lone_cr(text) {
        "pulldown: lone CR line endings"
    } else if raw_html(text) {
        "pulldown: type-1 HTML ends only at its own end tag"
    } else if tab_indented_quote(text) {
        "pulldown: space then tab before > read as a quote"
    } else if fence_closer_then_tab(text) {
        "pulldown: closing fence followed by a tab kept as content"
    } else if same_up_to_span_quirks(text, &ours, &theirs) {
        "pulldown: span ends over trailing blank lines, starts before a partial tab, a final tab-only fence line dropped, or a > after 4 columns read as a quote marker"
    } else if marker_garbled(text, &theirs) {
        "pulldown: garbled list marker after a quote and tab"
    } else if lazy_line_completes_definition(text, &ours, &theirs) {
        "pulldown: lazy setext-like line not taken as a definition destination"
    } else if trailing_blank_ends(text, &ours, &theirs) {
        TRAILING_BLANKS
    } else {
        return Verdict::Mismatch(format!(
            "{text:?}\nours:\n{}pulldown:\n{}",
            show(text, &ours),
            show(text, &theirs)
        ));
    };
    Verdict::Diverge(class)
}

pub(crate) fn pulldown_mismatch(text: &str) -> Option<String> {
    if text.contains("$$") {
        return None;
    }
    match pulldown_verdict(text) {
        Verdict::Mismatch(m) => Some(m),
        Verdict::Diverge(ours) => {
            if let Verdict::Diverge(theirs) = crate::conformance::comrak_verdict(text)
                && !WHOLE_TEXT_SKIPS.contains(&ours)
                && !WHOLE_TEXT_SKIPS.contains(&theirs)
            {
                eprintln!("both oracles disagree with us: {text:?} [{ours}] [{theirs}]");
            }
            None
        }
        Verdict::Agree => None,
    }
}

fn container_mix() -> impl Strategy<Value = String> {
    prop::collection::vec(
        (prop::sample::select(PREFIXES), prop::sample::select(BODIES)),
        1..16,
    )
    .prop_map(|lines| {
        lines
            .iter()
            .map(|(prefix, body)| format!("{prefix}{body}\n"))
            .collect()
    })
}

fn fragments() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(FRAGMENTS), 0..40).prop_map(|p| p.concat())
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[test]
fn survey() {
    let Ok(count) = std::env::var("STRATA_SURVEY") else {
        return;
    };
    let count: usize = count.parse().unwrap_or(10_000);
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut found: Vec<String> = Vec::new();
    for _ in 0..count {
        let text: String = if rng.below(2) == 0 {
            (0..1 + rng.below(8))
                .map(|_| {
                    format!(
                        "{}{}\n",
                        PREFIXES[rng.below(PREFIXES.len())],
                        BODIES[rng.below(BODIES.len())]
                    )
                })
                .collect::<String>()
        } else {
            (0..rng.below(20))
                .map(|_| FRAGMENTS[rng.below(FRAGMENTS.len())])
                .collect()
        };
        if let Some(m) = pulldown_mismatch(&text) {
            found.push(m);
        }
    }
    found.sort_by_key(String::len);
    println!("{} mismatches", found.len());
    for m in found.iter().take(12) {
        println!("{m}");
    }
}

#[test]
fn explore() {
    if let Ok(text) = std::env::var("STRATA_EXPLORE") {
        let text = text.replace("\\n", "\n").replace("\\t", "\t");
        let ours = strip(&parse(&text).blocks());
        println!("ours:\n{}", show(&text, &ours));
        println!("pulldown:\n{}", show(&text, &oracle::blocks(&text)));
        match crate::conformance::comrak_verdict(&text) {
            Verdict::Agree => println!("comrak agrees"),
            Verdict::Diverge(class) => println!("comrak diverges: {class}"),
            Verdict::Mismatch(m) => println!("comrak differs: {m}"),
        }
    }
}

fn soak_config() -> ProptestConfig {
    ProptestConfig {
        cases: cases(),
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

fn label(kind: &BlockKind) -> String {
    match kind {
        BlockKind::Heading { level, .. } => format!("h{level}"),
        BlockKind::List { ordered } => {
            format!("List({})", if *ordered { "o" } else { "b" })
        }
        BlockKind::ListItem(_) => "item".to_owned(),
        BlockKind::FencedCode { .. } => "fence".to_owned(),
        BlockKind::IndentedCode { .. } => "indented".to_owned(),
        BlockKind::DisplayMath { .. } => "math".to_owned(),
        BlockKind::Frontmatter(_) => "frontmatter".to_owned(),
        other => format!("{other:?}"),
    }
}

fn shape(blocks: &[Block]) -> String {
    blocks
        .iter()
        .map(|b| {
            let kind = label(&b.kind);
            if b.children.is_empty() {
                kind
            } else {
                format!("{kind}[{}]", shape(&b.children))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn first_difference(ours: &[Block], theirs: &[Block], path: &str) -> String {
    for (a, b) in ours.iter().zip(theirs) {
        if a == b {
            continue;
        }
        let kind = label(&a.kind);
        if kind != label(&b.kind) {
            return format!(
                "{path}ours {} | pulldown {}",
                shape(std::slice::from_ref(a)),
                shape(std::slice::from_ref(b))
            );
        }
        if a.children != b.children {
            return first_difference(&a.children, &b.children, &format!("{path}{kind} > "));
        }
        return format!("{path}{kind}: same kind, span or content lines differ");
    }
    let n = ours.len().min(theirs.len());
    let rest = |blocks: &[Block]| {
        if blocks.is_empty() {
            "(nothing)".to_owned()
        } else {
            shape(blocks)
        }
    };
    format!(
        "{path}ours {} | pulldown {}",
        rest(&ours[n..]),
        rest(&theirs[n..])
    )
}

fn with_end(blocks: &[Block], path: &[usize], end: usize) -> Vec<Block> {
    let mut blocks = blocks.to_vec();
    let mut node = &mut blocks[path[0]];
    for &i in &path[1..] {
        node = &mut node.children[i];
    }
    node.span.end = end;
    blocks
}

#[test]
fn the_trailing_blank_family_accepts_only_item_and_list_ends_over_whole_blank_lines() {
    let text = "- a\n\n  \n\nb\n";
    let ours = strip(&parse(text).blocks());
    assert_eq!(
        show(text, &ours),
        "List { ordered: false } Span { start: 0, end: 4 } \"- a\\n\"\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 4 } \"- a\\n\"\n    Paragraph Span { start: 2, end: 4 } \"a\\n\"\nParagraph Span { start: 9, end: 11 } \"b\\n\"\n"
    );
    let both = |end: usize| with_end(&with_end(&ours, &[0], end), &[0, 0], end);
    assert!(trailing_blank_ends(text, &ours, &ours));
    for end in [5, 8, 9] {
        assert!(trailing_blank_ends(text, &ours, &both(end)), "{end}");
        assert!(
            trailing_blank_ends(text, &ours, &with_end(&ours, &[0], end)),
            "{end}"
        );
        assert!(
            trailing_blank_ends(text, &ours, &with_end(&ours, &[0, 0], end)),
            "{end}"
        );
    }
    for end in [3, 6, 7, 10, 11] {
        assert!(!trailing_blank_ends(text, &ours, &both(end)), "{end}");
    }
    assert!(!trailing_blank_ends(text, &both(9), &ours));
    assert!(!trailing_blank_ends(
        text,
        &ours,
        &with_end(&ours, &[0, 0, 0], 5)
    ));
    assert!(!trailing_blank_ends(
        text,
        &ours,
        &with_end(&ours, &[1], 12)
    ));
    let mut moved = both(5);
    moved[0].children[0].span.start = 1;
    assert!(!trailing_blank_ends(text, &ours, &moved));
    let mut ordered = both(5);
    ordered[0].kind = BlockKind::List { ordered: true };
    assert!(!trailing_blank_ends(text, &ours, &ordered));
    assert!(!trailing_blank_ends(text, &ours, &both(5)[..1]));
    assert!(!trailing_blank_ends(text, &ours[..1], &both(5)));
    let quoted = "> - a\n>\n";
    let ours = strip(&parse(quoted).blocks());
    let theirs = with_end(&with_end(&ours, &[0, 0], 8), &[0, 0, 0], 8);
    assert!(!trailing_blank_ends(quoted, &ours, &theirs));
    assert!(matches!(
        pulldown_verdict("- a\n\nb\n"),
        Verdict::Diverge(TRAILING_BLANKS)
    ));
}

#[test]
fn the_gate_signature_names_the_first_differing_subtree() {
    let signature =
        |text: &str| first_difference(&strip(&parse(text).blocks()), &oracle::blocks(text), "");
    assert_eq!(
        signature(">[b]: /u\n  'multi\n>     ]]>\n  ===\n>     line'\n10) <?\n"),
        "BlockQuote > ours (nothing) | pulldown Paragraph"
    );
    assert_eq!(
        signature("- > [b]: /u\n  'multi\n\t===\n  line'\n> ===\n"),
        "List(b) > item > BlockQuote > ours (nothing) | pulldown Paragraph"
    );
    assert_eq!(
        signature(
            "---\n-\n0. <a\n\\[e]: /u\n===\n0. [b]:\n===\n <a href=\"x\">\r\n\\[e]: /u\n```&amp;<![CDATA[~~~~"
        ),
        "List(o) > item > Paragraph: same kind, span or content lines differ"
    );
    assert_eq!(
        signature("> [b]:\n===\n> -\n(t)\n"),
        "BlockQuote > ours Paragraph | pulldown h2"
    );
}

fn collect_disagreements(
    strategy: impl Strategy<Value = String>,
) -> (usize, BTreeMap<String, (usize, String)>) {
    let found = std::cell::RefCell::new((0, BTreeMap::new()));
    let mut runner = proptest::test_runner::TestRunner::new(soak_config());
    runner
        .run(&strategy, |text| {
            if pulldown_mismatch(&text).is_some() {
                let ours = strip(&parse(&text).blocks());
                let theirs = oracle::blocks(&text);
                let mut found = found.borrow_mut();
                found.0 += 1;
                let entry = found
                    .1
                    .entry(first_difference(&ours, &theirs, ""))
                    .or_insert((0, text.clone()));
                entry.0 += 1;
                if text.len() < entry.1.len() {
                    entry.1 = text;
                }
            }
            Ok(())
        })
        .expect("the collector accepts every case");
    found.into_inner()
}

fn report(name: &str, (total, groups): (usize, BTreeMap<String, (usize, String)>)) {
    println!(
        "{name}: {total} unrecognised texts in {} signatures",
        groups.len()
    );
    for (signature, (count, example)) in &groups {
        println!(
            "  {count} x {signature}\n    e.g. {example:?}\n    ours {}\n    pulldown {}",
            shape(&strip(&parse(example).blocks())),
            shape(&oracle::blocks(example))
        );
    }
}

#[test]
#[ignore = "the pulldown soak gate; run in release with STRATA_CASES and PROPTEST_RNG_SEED"]
fn soak_gate_collects_every_unrecognised_disagreement_on_container_mixes() {
    report("container mixes", collect_disagreements(container_mix()));
}

#[test]
#[ignore = "the pulldown soak gate; run in release with STRATA_CASES and PROPTEST_RNG_SEED"]
fn soak_gate_collects_every_unrecognised_disagreement_on_fragments() {
    report("fragments", collect_disagreements(fragments()));
}

proptest! {
    #![proptest_config(ProptestConfig { cases: crate::differential::cases(), failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn block_structure_matches_pulldown_on_container_mixes(text in container_mix()) {
        if let Some(m) = pulldown_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }

    #[test]
    fn block_structure_matches_pulldown_on_fragments(text in fragments()) {
        if let Some(m) = pulldown_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }
}
