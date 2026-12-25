use std::collections::BTreeMap;
use std::fmt::Write as _;

use proptest::prelude::*;

use crate::model::{Block as FlatBlock, BlockKind, Content, LineSpan, Span};
use crate::oracle::OracleBlock as Block;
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

fn zero_leftover(content: &mut Content) {
    for line in &mut content.lines {
        line.leftover = 0;
    }
}

fn flat_to_oracle(block: &FlatBlock, clear_leftover: bool) -> Block {
    let n = block.len();
    let mut children_of: Vec<Vec<Block>> = (0..n).map(|_| Vec::new()).collect();
    for idx in (0..n).rev() {
        let node = &block[idx];
        let mut kind = node.kind.clone();
        if clear_leftover {
            match &mut kind {
                BlockKind::Heading { content, .. }
                | BlockKind::FencedCode { content, .. }
                | BlockKind::IndentedCode { content }
                | BlockKind::DisplayMath { content, .. } => zero_leftover(content),
                _ => {}
            }
        }
        let mut kids = std::mem::take(&mut children_of[idx]);
        kids.reverse();
        let built = Block {
            span: node.span,
            kind,
            children: kids,
        };
        if let Some(p) = node.parent {
            children_of[p].push(built);
        } else {
            return built;
        }
    }
    unreachable!("flat block is non-empty")
}

pub(crate) fn strip(blocks: &[FlatBlock]) -> Vec<Block> {
    blocks.iter().map(|b| flat_to_oracle(b, false)).collect()
}

pub(crate) fn strip_for_oracle(blocks: &[FlatBlock]) -> Vec<Block> {
    blocks.iter().map(|b| flat_to_oracle(b, true)).collect()
}

fn show_lines(lines: &[LineSpan]) -> String {
    let items: Vec<String> = lines
        .iter()
        .map(|l| {
            if l.leftover == 0 {
                format!("{:?}", Span::new(l.start, l.end))
            } else {
                format!("{l:?}")
            }
        })
        .collect();
    format!("[{}]", items.join(", "))
}

fn tree(out: &mut String, blocks: &[Block], depth: usize, text: &str) {
    for b in blocks {
        let kind = match &b.kind {
            BlockKind::Heading { level, content } => {
                format!("h{level} {:?} {}", content.span, show_lines(&content.lines))
            }
            BlockKind::FencedCode { info, content } => {
                format!(
                    "fence {info:?} {:?} {}",
                    content.span,
                    show_lines(&content.lines)
                )
            }
            BlockKind::IndentedCode { content } => {
                format!("indented {:?} {}", content.span, show_lines(&content.lines))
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

fn list_or_item(kind: &BlockKind) -> bool {
    matches!(kind, BlockKind::List { .. } | BlockKind::ListItem(_))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Anc {
    Quote,
    Item {
        width: usize,
        opened: usize,
        content: usize,
    },
}

fn char_end(col: usize, c: u8) -> usize {
    if c == b'\t' {
        col + 4 - col % 4
    } else {
        col + 1
    }
}

fn walk(line: &[u8], ls: usize, outer: &[Anc]) -> (usize, usize, usize) {
    let (mut i, mut col, mut ccol) = (0, 0, 0);
    for (k, a) in outer.iter().enumerate() {
        match *a {
            Anc::Quote => {
                let (mut j, mut c) = (i, ccol);
                while j < line.len() && matches!(line[j], b' ' | b'\t') {
                    c = char_end(c, line[j]);
                    j += 1;
                }
                if j == line.len() || line[j] != b'>' || c - col > 3 {
                    return (i, col, k);
                }
                i = j + 1;
                col = c + 1;
                ccol = col;
                if i < line.len() && line[i] == b' ' {
                    i += 1;
                    col += 1;
                    ccol = col;
                } else if i < line.len() && line[i] == b'\t' {
                    col += 1;
                }
            }
            Anc::Item {
                opened, content, ..
            } if opened == ls => {
                while ccol < content && i < line.len() {
                    ccol = char_end(ccol, line[i]);
                    i += 1;
                }
                col = content;
            }
            Anc::Item { width, .. } => {
                let target = col + width;
                while col < target && i < line.len() && matches!(line[i], b' ' | b'\t') {
                    let end = char_end(ccol, line[i]);
                    if end <= target {
                        col = end;
                        ccol = end;
                        i += 1;
                    } else {
                        col = target;
                    }
                }
                if col < target {
                    return (i, col, k);
                }
            }
        }
    }
    (i, col, outer.len())
}

fn whitespace(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .all(|&c| matches!(c, b' ' | b'\t' | b'\r' | b'\n'))
}

fn blank_under(text: &str, from: usize, to: usize, outer: &[Anc]) -> bool {
    let line = &text.as_bytes()[from..to];
    let (i, _, _) = walk(line, from, outer);
    whitespace(&line[i..])
}

fn blank_at_depth(text: &str, from: usize, to: usize, outer: &[Anc]) -> bool {
    let line = &text.as_bytes()[from..to];
    let (i, _, reached) = walk(line, from, outer);
    whitespace(&line[i..]) && !outer[reached..].contains(&Anc::Quote)
}

fn item_anc(text: &str, marker: crate::Span, outer: &[Anc]) -> Anc {
    let ls = crate::lines::line_start(text, marker.start);
    let line = &text.as_bytes()[ls..crate::lines::next_line_start(text, marker.start)];
    let (_, prefix, _) = walk(line, ls, outer);
    let col_of = |at: usize| line[..at].iter().fold(0, |c, &x| char_end(c, x));
    let mut j = marker.end - ls;
    let after = col_of(j);
    let mut c = after;
    while j < line.len() && matches!(line[j], b' ' | b'\t') {
        c = char_end(c, line[j]);
        j += 1;
    }
    let content = if whitespace(&line[j..]) || c - after >= 5 {
        after + 1
    } else {
        c
    };
    Anc::Item {
        width: content.saturating_sub(prefix),
        opened: ls,
        content,
    }
}

fn inner(text: &str, kind: &BlockKind, outer: &[Anc]) -> Vec<Anc> {
    let mut inner = outer.to_vec();
    match kind {
        BlockKind::BlockQuote => inner.push(Anc::Quote),
        BlockKind::ListItem(item) => inner.push(item_anc(text, item.marker, outer)),
        _ => {}
    }
    inner
}

fn trimmed_end(text: &str, start: usize, end: usize, outer: &[Anc], floor: usize) -> usize {
    let mut end = end;
    while end > start {
        let from = crate::lines::line_start(text, end - 1);
        let to = crate::lines::next_line_start(text, end - 1);
        if from <= start || from < floor || !blank_under(text, from, to, outer) {
            break;
        }
        end = from;
    }
    end
}

fn child_floor(text: &str, end: usize, outer: &[Anc]) -> usize {
    let from = crate::lines::line_start(text, end);
    let to = crate::lines::next_line_start(text, from);
    if from < end && end < to && blank_at_depth(text, from, to, outer) {
        from
    } else {
        end
    }
}

fn floor(text: &str, children: &[Block], outer: &[Anc]) -> usize {
    children
        .iter()
        .map(|c| child_floor(text, c.span.end, outer))
        .max()
        .unwrap_or(0)
}

fn trim_ends(text: &str, blocks: &[Block], outer: &[Anc]) -> Vec<Block> {
    blocks
        .iter()
        .map(|b| {
            let children = trim_ends(text, &b.children, &inner(text, &b.kind, outer));
            let end = if list_or_item(&b.kind) {
                trimmed_end(
                    text,
                    b.span.start,
                    b.span.end,
                    outer,
                    floor(text, &children, outer),
                )
            } else {
                b.span.end
            };
            Block {
                span: crate::Span::new(b.span.start, end),
                kind: b.kind.clone(),
                children,
            }
        })
        .collect()
}

fn whole_blank_lines(text: &str, from: usize, end: usize, outer: &[Anc]) -> bool {
    let to = if crate::lines::line_start(text, end) == end {
        end
    } else {
        crate::lines::next_line_start(text, end - 1)
    };
    let mut at = from;
    while at < to {
        if crate::lines::line_start(text, at) != at {
            return false;
        }
        let next = crate::lines::next_line_start(text, at);
        if next > to || !blank_under(text, at, next, outer) {
            return false;
        }
        at = next;
    }
    true
}

fn check_trimmed_end(
    text: &str,
    start: usize,
    end: usize,
    trimmed: usize,
    outer: &[Anc],
    floor: usize,
) -> Result<(), String> {
    if trimmed == end {
        return Ok(());
    }
    if trimmed > end
        || trimmed <= start
        || trimmed < floor
        || !whole_blank_lines(text, trimmed, end, outer)
    {
        return Err(format!(
            "end {end} became {trimmed} (start {start}, floor {floor}, containers {outer:?})"
        ));
    }
    Ok(())
}

fn check_trimmed(
    text: &str,
    before: &[Block],
    after: &[Block],
    outer: &[Anc],
) -> Result<(), String> {
    if before.len() != after.len() {
        return Err(format!("{} blocks became {}", before.len(), after.len()));
    }
    for (b, a) in before.iter().zip(after) {
        if a.kind != b.kind || a.span.start != b.span.start {
            return Err(format!(
                "{:?} at {:?} changed beyond its end",
                b.kind, b.span
            ));
        }
        if a.span.end != b.span.end && !list_or_item(&b.kind) {
            return Err(format!("{:?} at {:?} lost its end", b.kind, b.span));
        }
        check_trimmed_end(
            text,
            b.span.start,
            b.span.end,
            a.span.end,
            outer,
            floor(text, &a.children, outer),
        )
        .map_err(|e| format!("{:?}: {e}", b.kind))?;
        check_trimmed(text, &b.children, &a.children, &inner(text, &b.kind, outer))?;
    }
    Ok(())
}

pub(crate) fn oracle_with_trimmed_ends(text: &str, blocks: &[Block]) -> Vec<Block> {
    let trimmed = trim_ends(text, blocks, &[]);
    if let Err(broken) = check_trimmed(text, blocks, &trimmed, &[]) {
        panic!("the trailing-blank conversion broke a guardrail on {text:?}: {broken}");
    }
    trimmed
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

fn content_lines(kind: &BlockKind) -> Option<&[LineSpan]> {
    match kind {
        BlockKind::Heading { content, .. }
        | BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content }
        | BlockKind::DisplayMath { content, .. } => Some(&content.lines),
        _ => None,
    }
}

fn with_lines(kind: &BlockKind, lines: &[LineSpan]) -> BlockKind {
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

fn indented_marker_segment(text: &str, ours: LineSpan, theirs: LineSpan) -> bool {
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

fn final_tab_line(text: &str, kind: &BlockKind, line: LineSpan) -> bool {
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

fn case_count(var: Result<String, std::env::VarError>, unset: u32) -> u32 {
    match var {
        Err(std::env::VarError::NotPresent) => unset,
        Ok(v) => match v.parse() {
            Ok(0) => panic!("ANTHOLOGY_CASES=0 would run no cases; it is 1 or more"),
            Ok(cases) => cases,
            Err(e) => panic!("ANTHOLOGY_CASES={v:?} is not a case count: {e}"),
        },
        Err(e) => panic!("ANTHOLOGY_CASES is not a case count: {e}"),
    }
}

pub(crate) fn cases() -> u32 {
    let unset =
        u32::try_from(test_knobs::scaled(4000)).expect("ANTHOLOGY_SCALE keeps 4000 cases in u32");
    case_count(std::env::var("ANTHOLOGY_CASES"), unset)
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
    let ours = strip_for_oracle(&parse(text).blocks());
    let theirs = oracle_with_trimmed_ends(text, &oracle::blocks(text));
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
    let Some(count) = test_knobs::value::<usize>("ANTHOLOGY_SURVEY") else {
        return;
    };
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
    if let Some(text) = test_knobs::text("ANTHOLOGY_EXPLORE") {
        let text = text.replace("\\n", "\n").replace("\\t", "\t");
        let ours = strip(&parse(&text).blocks());
        println!("ours:\n{}", show(&text, &ours));
        println!("pulldown:\n{}", show(&text, &oracle::blocks(&text)));
        println!(
            "pulldown with trimmed ends:\n{}",
            show(
                &text,
                &oracle_with_trimmed_ends(&text, &oracle::blocks(&text))
            )
        );
        match crate::conformance::comrak_verdict(&text) {
            Verdict::Agree => println!("comrak agrees"),
            Verdict::Diverge(class) => println!("comrak diverges: {class}"),
            Verdict::Mismatch(m) => println!("comrak differs: {m}"),
        }
    }
}

fn parse_seed(var: Result<String, std::env::VarError>) -> u64 {
    match var {
        Ok(v) => v
            .parse()
            .unwrap_or_else(|e| panic!("PROPTEST_RNG_SEED={v:?} is not a u64 seed: {e}")),
        Err(std::env::VarError::NotPresent) => {
            panic!("PROPTEST_RNG_SEED must be set to a u64 seed")
        }
        Err(e) => panic!("PROPTEST_RNG_SEED is not a u64 seed: {e}"),
    }
}

fn soak_config(seed: u64) -> ProptestConfig {
    ProptestConfig {
        cases: cases(),
        failure_persistence: None,
        rng_seed: proptest::test_runner::RngSeed::Fixed(seed),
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

fn list_ends(blocks: &[Block], end: usize) -> Vec<Block> {
    blocks
        .iter()
        .map(|b| Block {
            span: if list_or_item(&b.kind) {
                crate::Span::new(b.span.start, end)
            } else {
                b.span
            },
            kind: b.kind.clone(),
            children: list_ends(&b.children, end),
        })
        .collect()
}

fn trimmed_list_ends(text: &str, end: usize) -> Vec<Block> {
    let ours = strip_for_oracle(&parse(text).blocks());
    oracle_with_trimmed_ends(text, &list_ends(&ours, end))
}

#[test]
fn the_conversion_trims_item_and_list_ends_only_over_blank_lines_at_the_item_quote_depth() {
    let text = "- a\n\n  \n\nb\n";
    let ours = strip_for_oracle(&parse(text).blocks());
    assert_eq!(
        show(text, &ours),
        "List { ordered: false } Span { start: 0, end: 4 } \"- a\\n\"\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 4 } \"- a\\n\"\n    Paragraph Span { start: 2, end: 4 } \"a\\n\"\nParagraph Span { start: 9, end: 11 } \"b\\n\"\n"
    );
    for end in [4, 5, 8, 9] {
        assert_eq!(
            oracle_with_trimmed_ends(text, &list_ends(&ours, end)),
            ours,
            "{end}"
        );
    }
    for (text, end, kept) in [
        ("> - a\n>\n", 8, 6),
        ("> - a\n> \t \n>\n", 13, 6),
        ("> > - a\n> >\n>  >  \n", 19, 8),
        ("> > - a\n>\n", 10, 8),
        ("- a\r\n\r\n", 7, 5),
        ("- a\n \t\n", 7, 4),
        ("- a\n\n", 5, 4),
        ("- a\n>\n", 6, 6),
        ("> - a\n>>\n", 9, 9),
        ("> - a\n> >\n", 10, 10),
        ("> - a\n> x\n", 10, 10),
        ("> - a\n>\nb\n", 10, 10),
        ("> - a\n    >\n", 12, 12),
        ("> - 10) [b]:\n    >\n", 19, 19),
        ("- a\nb\n", 6, 6),
        ("- a\n\nb\n", 7, 7),
        ("- a\n  b\n\n", 9, 8),
    ] {
        let ours = strip_for_oracle(&parse(text).blocks());
        let converted = trimmed_list_ends(text, end);
        assert_eq!(converted, list_ends(&ours, kept), "{text:?} {end}");
    }
}

#[test]
fn the_conversion_never_touches_other_kinds_starts_or_child_ends() {
    let text = "- a\n\n  \n\nb\n";
    let ours = strip_for_oracle(&parse(text).blocks());
    let mut paragraph = list_ends(&ours, 9);
    paragraph[0].children[0].children[0].span.end = 5;
    let converted = oracle_with_trimmed_ends(text, &paragraph);
    assert_eq!(converted[0].children[0].children[0].span.end, 5);
    assert_eq!(converted[0].children[0].span.end, 5);
    assert_eq!(converted[0].span.end, 5);
    let quote = "> a\n>\n\n";
    let theirs = strip(&parse(quote).blocks());
    let mut long = theirs.clone();
    long[0].span.end = 7;
    long[0].children[0].span.end = 7;
    assert_eq!(oracle_with_trimmed_ends(quote, &long), long);
    let starts = |blocks: &[Block]| {
        let mut out = Vec::new();
        let mut stack: Vec<&Block> = blocks.iter().collect();
        while let Some(b) = stack.pop() {
            out.push(b.span.start);
            stack.extend(&b.children);
        }
        out
    };
    let nested = "- - a\n\n  \n";
    let theirs = list_ends(&strip(&parse(nested).blocks()), 10);
    let converted = oracle_with_trimmed_ends(nested, &theirs);
    assert_eq!(starts(&converted), starts(&theirs));
    assert_eq!(converted, list_ends(&theirs, 6));
}

#[test]
fn a_line_is_blank_only_after_its_containers_markers_and_indentation() {
    use Anc::Quote;
    let item = |width| Anc::Item {
        width,
        opened: usize::MAX,
        content: 0,
    };
    let cases: Vec<(&str, Vec<Anc>, bool)> = vec![
        ("\n", vec![], true),
        (" \t \r\n", vec![], true),
        (">\n", vec![], false),
        (">\n", vec![Quote], true),
        ("   >  \n", vec![Quote], true),
        ("    >\n", vec![Quote], false),
        ("\t>\n", vec![Quote], false),
        (" \t>\n", vec![Quote], false),
        ("> >\n", vec![Quote], false),
        ("> >\n", vec![Quote, Quote], true),
        (">>\n", vec![Quote, Quote], true),
        (">    >\n", vec![Quote, Quote], true),
        (">     >\n", vec![Quote, Quote], false),
        (">\t>\n", vec![Quote, Quote], true),
        (">\t   >\n", vec![Quote, Quote], false),
        ("> > >\n", vec![Quote, Quote], false),
        ("> x\n", vec![Quote], false),
        (">\n", vec![Quote, Quote, Quote], true),
        ("x", vec![], false),
        ("    >\n", vec![item(2), Quote], true),
        ("     >\n", vec![item(2), Quote], true),
        ("      >\n", vec![item(2), Quote], false),
        ("\t>\n", vec![item(2), Quote], true),
        ("    >\n", vec![Quote, item(2)], false),
        ("  >\n", vec![Quote, item(2)], true),
        (">   >\n", vec![Quote, item(2), Quote], true),
        (" >\n", vec![item(2), Quote], false),
        ("   \n", vec![item(4)], true),
        ("  x\n", vec![item(4)], false),
        ("    x\n", vec![item(4)], false),
        ("  ", vec![item(4)], true),
        ("  ", vec![Quote], true),
        (">", vec![Quote], true),
        (">\t >\n", vec![Quote, Quote], true),
        (">\t  >\n", vec![Quote, Quote], false),
    ];
    for (line, outer, blank) in cases {
        assert_eq!(
            blank_under(line, 0, line.len(), &outer),
            blank,
            "{line:?} {outer:?}"
        );
    }
}

#[test]
fn an_item_width_runs_from_its_containers_to_its_content_column() {
    use Anc::Quote;
    let width = |text: &str, marker: (usize, usize), outer: &[Anc]| match item_anc(
        text,
        crate::Span::new(marker.0, marker.1),
        outer,
    ) {
        Anc::Item { width, .. } => width,
        Anc::Quote => usize::MAX,
    };
    assert_eq!(width("- a\n", (0, 1), &[]), 2);
    assert_eq!(width("-   a\n", (0, 1), &[]), 4);
    assert_eq!(width("-    a\n", (0, 1), &[]), 5);
    assert_eq!(width("-     a\n", (0, 1), &[]), 2);
    assert_eq!(width("-\n", (0, 1), &[]), 2);
    assert_eq!(width("  10) a\n", (2, 5), &[]), 6);
    assert_eq!(width("> - a\n", (2, 3), &[Quote]), 2);
    assert_eq!(width(">  - a\n", (3, 4), &[Quote]), 3);
    let outer = item_anc("- - a\n", crate::Span::new(0, 1), &[]);
    assert_eq!(
        outer,
        Anc::Item {
            width: 2,
            opened: 0,
            content: 2
        }
    );
    assert_eq!(width("- - a\n", (2, 3), &[outer]), 2);
    let quoted = "- > - x\n";
    let first = item_anc(quoted, crate::Span::new(0, 1), &[]);
    assert_eq!(width(quoted, (4, 5), &[first, Quote]), 2);
    assert_eq!(width("-\ta\n", (0, 1), &[]), 4);
    let opened = Anc::Item {
        width: 2,
        opened: 0,
        content: 2,
    };
    assert_eq!(walk(b"-", 0, &[opened]), (1, 2, 1));
}

#[test]
fn trimming_stops_at_the_start_line_and_at_the_floor() {
    assert_eq!(trimmed_end(">\n>\n", 0, 4, &[Anc::Quote], 0), 2);
    assert_eq!(trimmed_end("  \n\n", 0, 4, &[], 0), 3);
    assert_eq!(trimmed_end("- a\n\n\n", 0, 6, &[], 5), 5);
    assert_eq!(trimmed_end("- a\n\n\n", 0, 6, &[], 6), 6);
    assert_eq!(trimmed_end("- a\n\n\n", 0, 6, &[], 0), 4);
    assert_eq!(trimmed_end("- a\n  ", 0, 6, &[], 0), 4);
    assert_eq!(trimmed_end("- a\n  b", 0, 6, &[], 0), 6);
    assert_eq!(trimmed_end("- a\n>\n", 0, 5, &[Anc::Quote], 0), 4);
    assert_eq!(trimmed_end("", 0, 0, &[], 0), 0);
}

#[test]
fn a_child_end_strictly_inside_a_line_blank_at_the_parent_depth_floors_at_that_line_start() {
    let fence = "- ```\n\n\n";
    assert_eq!(child_floor(fence, 8, &[]), 8);
    assert_eq!(
        oracle_with_trimmed_ends(fence, &oracle::blocks(fence)),
        list_ends(&strip(&parse(fence).blocks()), 8)
    );
    let html = "* </a>\n   \n";
    for (end, floor) in [(7, 7), (8, 7), (9, 7), (10, 7), (11, 11)] {
        assert_eq!(child_floor(html, end, &[]), floor, "{end}");
    }
    let converted = oracle_with_trimmed_ends(html, &oracle::blocks(html));
    assert_eq!(converted[0].span.end, 7);
    assert_eq!(converted[0].children[0].span.end, 7);
    assert_eq!(converted[0].children[0].children[0].span.end, 9);
    assert_eq!(child_floor("- a\n  b\n", 6, &[]), 6);
    assert_eq!(child_floor("- a\n  b\n  \n", 7, &[]), 7);
    for (end, floor) in [(5, 5), (7, 5), (8, 5), (9, 9)] {
        assert_eq!(child_floor("- a\r\n  \r\n", end, &[]), floor, "{end}");
    }
    assert_eq!(child_floor("* </a>\n   ", 10, &[]), 10);
    assert_eq!(child_floor("* </a>\n   ", 9, &[]), 7);
    let child_end = |text: &str, child: usize, end: usize| {
        let mut theirs = list_ends(&strip(&parse(text).blocks()), end);
        let mut node = &mut theirs[0].children[0];
        while list_or_item(&node.kind) {
            node = &mut node.children[0];
        }
        node.span.end = child;
        theirs
    };
    let mid = |text: &str, child: usize, end: usize| {
        let converted = oracle_with_trimmed_ends(text, &child_end(text, child, end));
        (converted[0].span.end, converted[0].children[0].span.end)
    };
    assert_eq!(mid("* </a>\n   \n", 9, 11), (7, 7));
    assert_eq!(mid("* </a>\n   \n", 11, 11), (11, 11));
    assert_eq!(mid("- </a>\n  >  \n", 10, 13), (13, 13));
    assert_eq!(mid("- </a>\n  x  \n", 10, 13), (13, 13));
    let quoted = |text: &str, child: usize, end: usize| {
        let mut theirs = strip(&parse(text).blocks());
        theirs[0].children = list_ends(&theirs[0].children, end);
        theirs[0].children[0].children[0].children[0].span.end = child;
        let converted = oracle_with_trimmed_ends(text, &theirs);
        (
            converted[0].children[0].span.end,
            converted[0].children[0].children[0].span.end,
        )
    };
    assert_eq!(quoted("> - </a>\n>  \n", 11, 13), (9, 9));
    assert_eq!(quoted("> - </a>\n   \n", 11, 13), (13, 13));
    assert_eq!(quoted("> - </a>\n   \n", 9, 13), (9, 9));
    assert!(blank_under("> - </a>\n   \n", 9, 13, &[Anc::Quote]));
    assert!(!blank_at_depth("> - </a>\n   \n", 9, 13, &[Anc::Quote]));
    let item = Anc::Item {
        width: 2,
        opened: usize::MAX,
        content: 0,
    };
    for (line, outer, blank) in [
        ("\n", vec![], true),
        ("  \n", vec![item], true),
        ("\n", vec![item], true),
        ("\n", vec![item, Anc::Quote], false),
        ("  >\n", vec![item, Anc::Quote], true),
        (">\n", vec![Anc::Quote, Anc::Quote], false),
        ("> >\n", vec![Anc::Quote, Anc::Quote], true),
        ("> x\n", vec![Anc::Quote], false),
    ] {
        assert_eq!(
            blank_at_depth(line, 0, line.len(), &outer),
            blank,
            "{line:?} {outer:?}"
        );
    }
}

#[test]
fn the_guardrail_check_rejects_every_change_the_conversion_must_not_make() {
    let text = "- a\n\n  \n\nb\n";
    let ours = strip_for_oracle(&parse(text).blocks());
    let long = list_ends(&ours, 9);
    assert!(check_trimmed(text, &long, &ours, &[]).is_ok());
    assert!(check_trimmed(text, &ours, &long, &[]).is_err());
    assert!(check_trimmed(text, &long, &list_ends(&ours, 3), &[]).is_err());
    assert!(check_trimmed(text, &long, &list_ends(&ours, 6), &[]).is_err());
    assert!(check_trimmed(text, &long, &list_ends(&ours, 0), &[]).is_err());
    let mut moved = ours.clone();
    moved[0].children[0].span.start = 1;
    assert!(check_trimmed(text, &long, &moved, &[]).is_err());
    let mut kind = ours.clone();
    kind[0].kind = BlockKind::List { ordered: true };
    assert!(check_trimmed(text, &long, &kind, &[]).is_err());
    let mut paragraph = long.clone();
    paragraph[1].span.end = 10;
    assert!(check_trimmed(text, &long, &paragraph, &[]).is_err());
    let mut below_child = long.clone();
    below_child[0].children[0].children[0].span.end = 5;
    let mut trimmed = below_child.clone();
    trimmed[0].span.end = 4;
    trimmed[0].children[0].span.end = 4;
    assert!(check_trimmed(text, &below_child, &trimmed, &[]).is_err());
    assert!(check_trimmed(text, &long, &ours[..1], &[]).is_err());
    let html = "* </a>\n   \n";
    let mut partial = list_ends(&strip(&parse(html).blocks()), 11);
    partial[0].children[0].children[0].span.end = 9;
    let mut lowered = list_ends(&partial, 7);
    lowered[0].children[0].children[0].span.end = 9;
    assert!(check_trimmed(html, &partial, &lowered, &[]).is_ok());
    let mut boundary = partial.clone();
    boundary[0].children[0].children[0].span.end = 11;
    let mut below = lowered.clone();
    below[0].children[0].children[0].span.end = 11;
    assert!(check_trimmed(html, &boundary, &below, &[]).is_err());
    let quoted = "> - </a>\n   \n";
    let mut theirs = strip(&parse(quoted).blocks());
    theirs[0].children = list_ends(&theirs[0].children, 13);
    theirs[0].children[0].children[0].children[0].span.end = 11;
    let mut cut = theirs.clone();
    cut[0].children = list_ends(&cut[0].children, 9);
    cut[0].children[0].children[0].children[0].span.end = 11;
    assert!(check_trimmed(quoted, &theirs, &cut, &[]).is_err());
    let quoted = "> - a\n>\n";
    let theirs = list_ends(&strip(&parse(quoted).blocks()), 8);
    let ours = list_ends(&theirs, 6);
    assert!(check_trimmed(quoted, &theirs, &ours, &[]).is_ok());
    assert!(check_trimmed(quoted, &theirs[0].children, &ours[0].children, &[]).is_err());
    assert!(
        check_trimmed(
            quoted,
            &theirs[0].children,
            &ours[0].children,
            &[Anc::Quote]
        )
        .is_ok()
    );
    assert!(check_trimmed_end("- a\n  \n", 0, 6, 4, &[], 0).is_ok());
    assert!(check_trimmed_end("- a\n  b\n", 0, 6, 4, &[], 0).is_err());
    assert!(check_trimmed_end("- a\n  \n", 0, 6, 4, &[], 5).is_err());
    assert!(check_trimmed_end("- a\n  \n", 0, 6, 7, &[], 0).is_err());
    assert!(check_trimmed_end("- a\n  \n", 4, 6, 4, &[], 0).is_err());
    assert!(check_trimmed_end("- a\n  \n", 0, 6, 5, &[], 0).is_err());
    assert!(check_trimmed_end("- a\n  \nb\n", 0, 6, 4, &[], 0).is_ok());
}

#[test]
fn pulldown_trailing_blank_ends_agree_after_the_conversion() {
    for text in [
        "- a\n\nb\n",
        ">>- one\n>>\n  >  > two\n",
        "> - 1.\n  >\n",
        "- > - x\n    >\n",
    ] {
        assert!(matches!(pulldown_verdict(text), Verdict::Agree), "{text:?}");
    }
}

#[test]
fn the_gate_signature_names_the_first_differing_subtree() {
    let signature = |text: &str| {
        first_difference(
            &strip(&parse(text).blocks()),
            &oracle_with_trimmed_ends(text, &oracle::blocks(text)),
            "",
        )
    };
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

#[derive(Debug, PartialEq, Eq)]
struct Disagreements {
    ran: u32,
    total: usize,
    groups: BTreeMap<String, (usize, String)>,
}

impl Disagreements {
    fn record(&mut self, signature: String, text: String) {
        self.total += 1;
        let entry = self.groups.entry(signature).or_insert((0, text.clone()));
        entry.0 += 1;
        if text.len() < entry.1.len() {
            entry.1 = text;
        }
    }
}

fn collect_disagreements(
    seed: u64,
    strategy: impl Strategy<Value = String>,
    unrecognised: impl Fn(&str) -> bool,
) -> Disagreements {
    let found = std::cell::RefCell::new(Disagreements {
        ran: 0,
        total: 0,
        groups: BTreeMap::new(),
    });
    let mut runner = proptest::test_runner::TestRunner::new(soak_config(seed));
    runner
        .run(&strategy, |text| {
            let mut found = found.borrow_mut();
            found.ran += 1;
            if unrecognised(&text) {
                let ours = strip(&parse(&text).blocks());
                let theirs = oracle_with_trimmed_ends(&text, &oracle::blocks(&text));
                found.record(first_difference(&ours, &theirs, ""), text);
            }
            Ok(())
        })
        .expect("the collector accepts every case");
    found.into_inner()
}

fn gate(name: &str, requested: u32, seed: u64, found: &Disagreements) -> String {
    let mut report = format!(
        "{name} (seed {seed}): {} cases run of {requested} requested, {} unrecognised texts in {} signatures\n",
        found.ran,
        found.total,
        found.groups.len()
    );
    for (signature, (count, example)) in &found.groups {
        writeln!(
            report,
            "  {count} x {signature}\n    e.g. {example:?}\n    ours {}\n    pulldown {}",
            shape(&strip(&parse(example).blocks())),
            shape(&oracle_with_trimmed_ends(example, &oracle::blocks(example)))
        )
        .expect("writing to a String does not fail");
    }
    if found.ran != requested || found.total != 0 {
        panic!("{report}");
    }
    report
}

fn soak_gate(name: &str, seed: u64, strategy: impl Strategy<Value = String>) -> String {
    let found = collect_disagreements(seed, strategy, |text| pulldown_mismatch(text).is_some());
    gate(name, cases(), seed, &found)
}

#[test]
#[ignore = "the pulldown soak gate; run in release with ANTHOLOGY_CASES and PROPTEST_RNG_SEED"]
fn soak_gate_collects_every_unrecognised_disagreement_on_container_mixes() {
    let seed = parse_seed(std::env::var("PROPTEST_RNG_SEED"));
    print!("{}", soak_gate("container mixes", seed, container_mix()));
}

#[test]
#[ignore = "the pulldown soak gate; run in release with ANTHOLOGY_CASES and PROPTEST_RNG_SEED"]
fn soak_gate_collects_every_unrecognised_disagreement_on_fragments() {
    let seed = parse_seed(std::env::var("PROPTEST_RNG_SEED"));
    print!("{}", soak_gate("fragments", seed, fragments()));
}

#[test]
fn the_case_count_is_anthology_cases_or_4000_when_unset() {
    assert_eq!(case_count(Err(std::env::VarError::NotPresent), 4000), 4000);
    assert_eq!(case_count(Ok("160000000".to_owned()), 4000), 160_000_000);
    assert_eq!(case_count(Ok("1".to_owned()), 4000), 1);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_CASES=\"1.6e8\" is not a case count")]
fn a_case_count_in_float_notation_fails_loudly() {
    case_count(Ok("1.6e8".to_owned()), 4000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_CASES=0 would run no cases; it is 1 or more")]
fn a_case_count_of_zero_fails_loudly() {
    case_count(Ok("0".to_owned()), 4000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_CASES=\"\" is not a case count")]
fn an_empty_case_count_fails_loudly() {
    case_count(Ok(String::new()), 4000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_CASES=\"5000000000\" is not a case count")]
fn a_case_count_beyond_u32_fails_loudly() {
    case_count(Ok("5000000000".to_owned()), 4000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_CASES is not a case count")]
fn a_non_unicode_case_count_fails_loudly() {
    case_count(Err(std::env::VarError::NotUnicode("x".into())), 4000);
}

#[test]
fn a_valid_gate_seed_parses_as_u64() {
    assert_eq!(parse_seed(Ok("0".to_owned())), 0);
    assert_eq!(parse_seed(Ok("20261202".to_owned())), 20_261_202);
    assert_eq!(parse_seed(Ok(u64::MAX.to_string())), u64::MAX);
}

#[test]
#[should_panic(expected = "PROPTEST_RNG_SEED must be set to a u64 seed")]
fn an_unset_gate_seed_fails_loudly() {
    parse_seed(Err(std::env::VarError::NotPresent));
}

#[test]
#[should_panic(expected = "PROPTEST_RNG_SEED=\"2026-12-02\" is not a u64 seed")]
fn a_dashed_gate_seed_fails_loudly() {
    parse_seed(Ok("2026-12-02".to_owned()));
}

#[test]
#[should_panic(expected = "PROPTEST_RNG_SEED=\"\" is not a u64 seed")]
fn an_empty_gate_seed_fails_loudly() {
    parse_seed(Ok(String::new()));
}

#[test]
#[should_panic(expected = "PROPTEST_RNG_SEED=\"18446744073709551616\" is not a u64 seed")]
fn a_gate_seed_beyond_u64_fails_loudly() {
    parse_seed(Ok("18446744073709551616".to_owned()));
}

#[test]
#[should_panic(expected = "PROPTEST_RNG_SEED is not a u64 seed")]
fn a_non_unicode_gate_seed_fails_loudly() {
    parse_seed(Err(std::env::VarError::NotUnicode("x".into())));
}

#[test]
fn the_soak_runner_runs_exactly_the_requested_cases_without_persistence() {
    assert_eq!(soak_config(42).cases, cases());
    assert!(soak_config(42).failure_persistence.is_none());
    assert_eq!(
        soak_config(42).rng_seed,
        proptest::test_runner::RngSeed::Fixed(42)
    );
    assert_eq!(
        soak_config(43).rng_seed,
        proptest::test_runner::RngSeed::Fixed(43)
    );
    let found = collect_disagreements(42, Just("a\n".to_owned()), |text| {
        pulldown_mismatch(text).is_some()
    });
    assert_eq!(
        found,
        Disagreements {
            ran: cases(),
            total: 0,
            groups: BTreeMap::new(),
        }
    );
}

#[test]
fn the_soak_gate_reports_every_requested_case_run_on_agreeing_text() {
    assert_eq!(
        soak_gate("probe", 20_261_202, Just("a\n".to_owned())),
        format!(
            "probe (seed 20261202): {0} cases run of {0} requested, 0 unrecognised texts in 0 signatures\n",
            cases()
        )
    );
}

#[test]
fn the_collector_counts_every_unrecognised_text_and_keeps_the_shortest_example() {
    let flagged = std::cell::Cell::new(0);
    let found = collect_disagreements(
        20_261_202,
        prop::sample::select(vec![
            "> xx\n".to_owned(),
            "> x\n".to_owned(),
            "a\n".to_owned(),
        ]),
        |text| {
            let hit = text.starts_with('>');
            flagged.set(flagged.get() + usize::from(hit));
            hit
        },
    );
    assert_eq!(found.ran, cases());
    assert!(0 < flagged.get() && flagged.get() < cases() as usize);
    assert_eq!(found.total, flagged.get());
    assert_eq!(
        found.groups,
        BTreeMap::from([(
            "ours (nothing) | pulldown (nothing)".to_owned(),
            (flagged.get(), "> x\n".to_owned())
        )])
    );
    let again = collect_disagreements(
        20_261_202,
        prop::sample::select(vec![
            "> xx\n".to_owned(),
            "> x\n".to_owned(),
            "a\n".to_owned(),
        ]),
        |text| text.starts_with('>'),
    );
    assert_eq!(again, found);
}

#[test]
fn a_group_counts_every_text_and_keeps_its_first_shortest_example() {
    let mut found = Disagreements {
        ran: 0,
        total: 0,
        groups: BTreeMap::new(),
    };
    for (signature, text) in [
        ("s", "> xx\n"),
        ("s", "> x\n"),
        ("t", "a\n"),
        ("s", "> y\n"),
        ("s", "> yyy\n"),
    ] {
        found.record(signature.to_owned(), text.to_owned());
    }
    assert_eq!(found.total, 5);
    assert_eq!(
        found.groups,
        BTreeMap::from([
            ("s".to_owned(), (4, "> x\n".to_owned())),
            ("t".to_owned(), (1, "a\n".to_owned())),
        ])
    );
}

#[test]
fn the_gate_passes_with_every_case_run_and_nothing_unrecognised() {
    let found = Disagreements {
        ran: 7,
        total: 0,
        groups: BTreeMap::new(),
    };
    assert_eq!(
        gate("probe", 7, 20_261_202, &found),
        "probe (seed 20261202): 7 cases run of 7 requested, 0 unrecognised texts in 0 signatures\n"
    );
}

#[test]
#[should_panic(
    expected = "probe (seed 20261202): 7 cases run of 7 requested, 2 unrecognised texts in 1 signatures\n  2 x sig\n    e.g. \"> - a\\n\"\n    ours BlockQuote[List(b)[item[Paragraph]]]\n    pulldown BlockQuote[List(b)[item[Paragraph]]]\n"
)]
fn the_gate_fails_with_the_report_on_an_unrecognised_text() {
    let found = Disagreements {
        ran: 7,
        total: 2,
        groups: BTreeMap::from([("sig".to_owned(), (2, "> - a\n".to_owned()))]),
    };
    gate("probe", 7, 20_261_202, &found);
}

#[test]
#[should_panic(
    expected = "probe (seed 20261202): 6 cases run of 7 requested, 0 unrecognised texts in 0 signatures"
)]
fn the_gate_fails_when_fewer_cases_ran_than_requested() {
    let found = Disagreements {
        ran: 6,
        total: 0,
        groups: BTreeMap::new(),
    };
    gate("probe", 7, 20_261_202, &found);
}

#[test]
#[should_panic(expected = "probe (seed 20261202): 8 cases run of 7 requested")]
fn the_gate_fails_when_more_cases_ran_than_requested() {
    let found = Disagreements {
        ran: 8,
        total: 0,
        groups: BTreeMap::new(),
    };
    gate("probe", 7, 20_261_202, &found);
}

proptest! {
    #![proptest_config(test_knobs::exactly(crate::differential::cases()))]

    #[test]
    fn the_conversion_is_idempotent_on_pulldown_trees(text in prop_oneof![container_mix(), fragments()]) {
        let once = oracle_with_trimmed_ends(&text, &oracle::blocks(&text));
        prop_assert_eq!(oracle_with_trimmed_ends(&text, &once), once);
    }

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
