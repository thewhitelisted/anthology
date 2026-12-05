use proptest::prelude::*;

use crate::differential::{BODIES, FRONTMATTER, PREFIXES, Verdict, show, strip};
use crate::model::{Block, BlockKind};
use crate::{frontmatter, oracle, parse};

#[derive(Debug, PartialEq, Eq)]
enum Shape {
    Paragraph,
    Heading(u8),
    Quote,
    List(bool),
    Item,
    Code,
    Html,
    Rule,
    Math(bool),
}

#[derive(Debug, PartialEq, Eq)]
struct Skeleton {
    shape: Shape,
    start: usize,
    last_line: usize,
    math: Option<String>,
    children: Vec<Skeleton>,
}

struct Lines {
    starts: Vec<usize>,
}

impl Lines {
    fn new(text: &str) -> Self {
        let mut starts = vec![0];
        let mut pos = 0;
        while pos < text.len() {
            pos = crate::lines::next_line_start(text, pos);
            starts.push(pos);
        }
        Self { starts }
    }

    fn line_of(&self, byte: usize) -> usize {
        self.starts
            .partition_point(|&s| s <= byte)
            .saturating_sub(1)
    }

    fn byte(&self, line: usize, column: usize) -> usize {
        self.starts
            .get(line.saturating_sub(1))
            .copied()
            .unwrap_or(0)
            + column.saturating_sub(1)
    }
}

fn first_text(text: &str, start: usize, end: usize) -> usize {
    let b = text.as_bytes();
    (start..end.min(b.len()))
        .find(|&i| !b[i].is_ascii_whitespace())
        .unwrap_or(start)
}

fn last_text_line(text: &str, lines: &Lines, start: usize, end: usize) -> usize {
    let b = text.as_bytes();
    let last = (start..end.min(b.len()))
        .rev()
        .find(|&i| !b[i].is_ascii_whitespace() && b[i] != b'>')
        .unwrap_or(start);
    lines.line_of(last)
}

fn math_text(content: &str) -> String {
    content
        .trim()
        .lines()
        .map(str::trim_start)
        .collect::<Vec<_>>()
        .join("\n")
}

fn our_skeleton(text: &str, lines: &Lines, blocks: &[Block]) -> Vec<Skeleton> {
    blocks
        .iter()
        .filter_map(|b| {
            let (shape, math) = match &b.kind {
                BlockKind::Paragraph => (Shape::Paragraph, None),
                BlockKind::Heading { level, .. } => (Shape::Heading(*level), None),
                BlockKind::BlockQuote => (Shape::Quote, None),
                BlockKind::List { ordered } => (Shape::List(*ordered), None),
                BlockKind::ListItem(_) => (Shape::Item, None),
                BlockKind::FencedCode { .. } | BlockKind::IndentedCode { .. } => {
                    (Shape::Code, None)
                }
                BlockKind::Html => (Shape::Html, None),
                BlockKind::ThematicBreak => (Shape::Rule, None),
                BlockKind::DisplayMath { content, closed } => (
                    Shape::Math(*closed),
                    Some(math_text(&content.text(text).unwrap_or_default())),
                ),
                BlockKind::LinkDefinitions
                | BlockKind::Frontmatter(_)
                | BlockKind::NestingLimit => return None,
            };
            Some(Skeleton {
                shape,
                start: first_text(text, b.span.start, b.span.end),
                last_line: last_text_line(text, lines, b.span.start, b.span.end),
                math,
                children: our_skeleton(text, lines, &b.children),
            })
        })
        .collect()
}

fn comrak_skeleton<'a>(
    text: &str,
    lines: &Lines,
    node: &'a comrak::nodes::AstNode<'a>,
    outer: &[crate::differential::Anc],
) -> Vec<(Skeleton, usize)> {
    use comrak::nodes::{ListType, NodeValue};
    node.children()
        .filter_map(|child| {
            let data = child.data();
            let (shape, math) = match &data.value {
                NodeValue::Paragraph => (Shape::Paragraph, None),
                NodeValue::Heading(h) => (Shape::Heading(h.level), None),
                NodeValue::BlockQuote => (Shape::Quote, None),
                NodeValue::List(l) => (Shape::List(l.list_type == ListType::Ordered), None),
                NodeValue::Item(_) => (Shape::Item, None),
                NodeValue::CodeBlock(_) => (Shape::Code, None),
                NodeValue::HtmlBlock(_) => (Shape::Html, None),
                NodeValue::ThematicBreak(_) => (Shape::Rule, None),
                NodeValue::MathBlock(m) => (Shape::Math(m.closed), Some(math_text(&m.literal))),
                _ => return None,
            };
            let pos = data.sourcepos;
            let start = lines.byte(pos.start.line, pos.start.column);
            let end = (lines.byte(pos.end.line, pos.end.column) + 1).max(start + 1);
            let mut inner = outer.to_vec();
            if shape == Shape::Quote {
                inner.push(crate::differential::Anc::Quote);
            } else if shape == Shape::Item {
                let marker = crate::differential::marker_at(text, start);
                inner.push(crate::differential::item_anc(text, marker, outer));
            }
            let children = comrak_skeleton(text, lines, child, &inner);
            let end = if matches!(shape, Shape::List(_) | Shape::Item) {
                let floor = children
                    .iter()
                    .map(|c| crate::differential::child_floor(text, c.1, outer))
                    .max()
                    .unwrap_or(0);
                let trimmed = crate::differential::trimmed_end(text, start, end, outer, floor);
                if !outer.is_empty() && trimmed != end {
                    panic!(
                        "comrak ended a nested {shape:?} {start}..{end} over trailing blank lines from {trimmed} in {text:?} (containers {outer:?}); the conversion trims comrak's top-level lists and items only"
                    );
                }
                if let Err(broken) = crate::differential::check_trimmed_end(
                    text, start, end, trimmed, outer, floor,
                ) {
                    panic!("the trailing-blank conversion broke a guardrail on {text:?}: comrak {broken}");
                }
                trimmed
            } else {
                end
            };
            Some((
                Skeleton {
                    shape,
                    start: first_text(text, start, end),
                    last_line: last_text_line(text, lines, start, end),
                    math,
                    children: children.into_iter().map(|c| c.0).collect(),
                },
                end,
            ))
        })
        .collect()
}

fn spaces_after_empty_item(text: &str) -> bool {
    let lines: Vec<&str> = text.split('\n').collect();
    lines.windows(2).any(|w| {
        let marker = w[0]
            .trim_end()
            .rsplit([' ', '\t', '>'])
            .next()
            .unwrap_or("");
        let is_marker = matches!(marker, "-" | "+" | "*")
            || (marker.len() > 1
                && marker.ends_with(['.', ')'])
                && marker[..marker.len() - 1]
                    .bytes()
                    .all(|c| c.is_ascii_digit()));
        let rest = match w[1].rfind('>') {
            Some(q) => {
                let rest = &w[1][q + 1..];
                rest.strip_prefix(' ').unwrap_or(rest)
            }
            None => w[1],
        };
        is_marker && !rest.is_empty() && rest.trim().is_empty()
    })
}

fn definitions_only_item(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let first_end = crate::lines::next_line_start(text, b.span.start);
        let opens_with_definition = match &b.kind {
            BlockKind::ListItem(item) => text
                .get(item.marker.end..first_end)
                .is_some_and(|l| l.trim_start().starts_with('[') && l.contains("]:")),
            _ => false,
        };
        let two_blank_lines = b.span.slice(text).is_some_and(|s| {
            let lines: Vec<&str> = s.strip_suffix('\n').unwrap_or(s).split('\n').collect();
            lines
                .windows(2)
                .any(|w| w[0].trim().is_empty() && w[1].trim().is_empty())
        });
        (opens_with_definition
            && b.children.first().is_none_or(|c| c.span.start >= first_end)
            && two_blank_lines)
            || definitions_only_item(text, &b.children)
    })
}

fn raw_end_tag(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    ["</pre", "</script", "</style", "</textarea"]
        .iter()
        .any(|t| lower.contains(t))
}

fn same_but_last_lines(ours: &[Skeleton], theirs: &[Skeleton]) -> bool {
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|(a, b)| {
            a.shape == b.shape
                && a.start == b.start
                && a.math == b.math
                && same_but_last_lines(&a.children, &b.children)
        })
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .filter(|&s| s < text.len())
        .collect()
}

fn after_markers(text: &str, start: usize) -> &str {
    let line = &text[start..];
    let line = &line[..line.find('\n').unwrap_or(line.len())];
    line.trim_start_matches([' ', '\t', '>'])
}

fn has_tag_line(text: &str) -> bool {
    line_starts(text).iter().any(|&s| {
        let rest = after_markers(text, s);
        rest.starts_with('<')
            && crate::scan::html_start(rest.as_bytes(), 0, true) == Some(crate::scan::Html::Tag)
    })
}

fn consumed_in_container(blocks: &[Block], at: usize) -> bool {
    blocks.iter().any(|b| {
        let container = matches!(b.kind, BlockKind::BlockQuote | BlockKind::ListItem(_));
        b.span.start < at
            && at < b.span.end
            && if b
                .children
                .iter()
                .any(|c| c.span.start <= at && at < c.span.end)
            {
                consumed_in_container(&b.children, at)
            } else {
                container
            }
    })
}

fn tag_line_inside_paragraph(text: &str, blocks: &[Block]) -> bool {
    let starts = line_starts(text);
    fn paragraphs(blocks: &[Block], out: &mut Vec<crate::Span>) {
        for b in blocks {
            if matches!(b.kind, BlockKind::Paragraph) {
                out.push(b.span);
            }
            paragraphs(&b.children, out);
        }
    }
    let mut spans = Vec::new();
    paragraphs(blocks, &mut spans);
    starts.iter().any(|&s| {
        let rest = after_markers(text, s);
        let line_end = text[s..].find('\n').map_or(text.len(), |i| s + i);
        let at = line_end - rest.len();
        rest.starts_with('<')
            && crate::scan::html_start(rest.as_bytes(), 0, true) == Some(crate::scan::Html::Tag)
            && (spans.iter().any(|p| p.start <= at && s < p.end)
                || consumed_in_container(blocks, at))
    })
}

fn rule_after_definitions(text: &str, blocks: &[Block]) -> bool {
    let starts = line_starts(text);
    blocks.iter().enumerate().any(|(k, b)| {
        let here = matches!(b.kind, BlockKind::ThematicBreak)
            && starts
                .iter()
                .rposition(|&s| s < b.span.start)
                .is_some_and(|i| {
                    let prev = starts[i];
                    !after_markers(text, prev).trim().is_empty()
                        && (k == 0
                            || matches!(blocks[k - 1].kind, BlockKind::LinkDefinitions)
                            || blocks[k - 1].span.end <= prev)
                });
        here || rule_after_definitions(text, &b.children)
    })
}

fn opener_with_content(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let here = match &b.kind {
            BlockKind::DisplayMath { content, .. } => content.lines.first().is_some_and(|l| {
                text.get(b.span.start..l.start)
                    .is_some_and(|before| !before.contains('\n'))
                    && l.slice(text).is_some_and(|s| !s.trim().is_empty())
            }),
            _ => false,
        };
        here || opener_with_content(text, &b.children)
    })
}

fn closer_after_text(text: &str, blocks: &[Block]) -> bool {
    blocks.iter().any(|b| {
        let here = match &b.kind {
            BlockKind::DisplayMath {
                content,
                closed: true,
            } => content
                .lines
                .last()
                .and_then(|l| text.get(l.end..))
                .is_some_and(|rest| rest.trim_start_matches(' ').starts_with("$$")),
            _ => false,
        };
        here || closer_after_text(text, &b.children)
    })
}

pub(crate) fn comrak_verdict(text: &str) -> Verdict {
    comrak_verdict_with(text, true)
}

pub(crate) fn comrak_verdict_with(text: &str, consult_pulldown: bool) -> Verdict {
    if frontmatter::locate(text).is_some() {
        return Verdict::Diverge(FRONTMATTER);
    }
    let blocks = parse(text).blocks();
    let lines = Lines::new(text);
    let ours = our_skeleton(text, &lines, &blocks);
    let arena = comrak::Arena::new();
    let mut options = comrak::Options::default();
    options.extension.math_dollars = true;
    options.extension.math_dollars_block = true;
    let root = comrak::parse_document(&arena, text, &options);
    let theirs: Vec<Skeleton> = comrak_skeleton(text, &lines, root, &[])
        .into_iter()
        .map(|c| c.0)
        .collect();
    if ours == theirs {
        return Verdict::Agree;
    }
    let class = if crate::differential::HAND_CHECKED.contains(&text) {
        crate::differential::HAND_CHECKED_CLASS
    } else if opener_with_content(text, &blocks) {
        "S1: text after the opening $$ is math content"
    } else if closer_after_text(text, &blocks) {
        "S2: a $$ ending a line with text before it closes math"
    } else if raw_end_tag(text) {
        "comrak: a raw-tag end tag starts an HTML block"
    } else if spaces_after_empty_item(text) {
        "comrak: an empty item keeps a whitespace-only line"
    } else if text.contains("]:") && same_but_last_lines(&ours, &theirs) {
        "comrak: a container's end position skips its trailing link definitions"
    } else if tag_line_inside_paragraph(text, &blocks)
        || (has_tag_line(text)
            && !text.contains("$$")
            && consult_pulldown
            && matches!(crate::differential::pulldown_verdict(text), Verdict::Agree))
    {
        "comrak: a type-7 HTML line interrupts a lazy paragraph"
    } else if definitions_only_item(text, &blocks) {
        "cmark: an item whose content was only link definitions ends at its second blank line (its firstChild check for spec 0.31.2 rule 3, spec.txt:4579 and :4628; rule 1 at :4113 keeps the item)"
    } else if rule_after_definitions(text, &blocks) {
        "cmark: a setext-like line after definitions stays paragraph text"
    } else {
        return Verdict::Mismatch(format!("{text:?}\nours:\n{ours:#?}\ncomrak:\n{theirs:#?}"));
    };
    Verdict::Diverge(class)
}

pub(crate) fn comrak_mismatch(text: &str) -> Option<String> {
    match comrak_verdict(text) {
        Verdict::Mismatch(m) => Some(m),
        Verdict::Agree | Verdict::Diverge(_) => None,
    }
}

const TYPE_7: &[&str] = &["<x-y>", "<a b=\"c\">", "</a>"];

const MATH_PREFIXES: &[&str] = &["", "", "", "- ", "> ", "  ", "1. ", "> > ", "- > ", "   "];

fn math_mix() -> impl Strategy<Value = String> {
    prop::collection::vec(
        (
            prop::sample::select(PREFIXES),
            prop::sample::select(MATH_PREFIXES),
            prop::sample::select(
                BODIES
                    .iter()
                    .copied()
                    .filter(|b| !b.contains('[') && !b.contains("]:") && !TYPE_7.contains(b))
                    .collect::<Vec<_>>(),
            ),
            0usize..3,
        ),
        1..16,
    )
    .prop_map(|lines| {
        lines
            .iter()
            .map(|(prefix, math_prefix, body, pick)| {
                if *pick == 0 {
                    format!("{math_prefix}$$\n")
                } else {
                    format!("{prefix}{body}\n")
                }
            })
            .collect()
    })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: crate::differential::cases(), failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn math_blocks_match_comrak_on_container_mixes(text in math_mix()) {
        if let Some(m) = comrak_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }
}

fn decode(file: &str) -> Vec<String> {
    file.lines()
        .map(|line| {
            let mut out = String::new();
            let mut chars = line.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('r') => out.push('\r'),
                        Some(other) => out.push(other),
                        None => out.push('\\'),
                    }
                } else {
                    out.push(c);
                }
            }
            out
        })
        .collect()
}

pub(crate) fn spec_examples() -> Vec<String> {
    decode(include_str!("../tests/data/commonmark-0.31.2-examples.txt"))
}

pub(crate) const CONTENT_DEVIATIONS: &[(&str, &[&str])] = &[
    ("- foo\n\n\t\tbar\n", &["  bar"]),
    (">\t\tfoo\n", &["  foo"]),
    ("-\t\tfoo\n", &["  foo"]),
    (" ````[b]:\n\t", &["   "]),
    (
        "-\t\tx\n    [a]: /u\n> > *\n> [b]:\n===\n> -\n(t)\n   \"t\"\n><div>\n> - \tx\n* \n",
        &["  x"],
    ),
];

pub(crate) fn code_lines(blocks: &[Block], text: &str) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for b in blocks {
        if let BlockKind::FencedCode { content, .. } | BlockKind::IndentedCode { content } = &b.kind
        {
            out.push(
                content
                    .lines
                    .iter()
                    .map(|l| l.slice(text).unwrap_or("?").to_owned())
                    .collect(),
            );
        }
        out.extend(code_lines(&b.children, text));
    }
    out
}

fn headings(blocks: &[Block], text: &str, out: &mut Vec<String>) {
    for b in blocks {
        if let BlockKind::Heading { content, .. } = &b.kind {
            out.push(content.text(text).unwrap_or_default());
        }
        headings(&b.children, text, out);
    }
}

fn unescape_html(s: &str) -> String {
    s.replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&amp;", "&")
}

fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn spec_code_blocks(html: &str) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut rest = html;
    while let Some(i) = rest.find("<pre><code") {
        let after = &rest[i..];
        let inner = &after[after.find('>').expect("pre tag ends") + 1..];
        let inner = &inner[inner.find('>').expect("code tag ends") + 1..];
        let end = inner.find("</code></pre>").expect("code block closes");
        let body = unescape_html(&inner[..end]);
        out.push(
            body.strip_suffix('\n')
                .map_or(Vec::new(), |b| b.split('\n').map(str::to_owned).collect()),
        );
        rest = &inner[end..];
    }
    out
}

fn spec_headings(html: &str) -> Vec<String> {
    let mut found = Vec::new();
    for level in 1..=6 {
        let (open, close) = (format!("<h{level}>"), format!("</h{level}>"));
        let mut from = 0;
        while let Some(k) = html[from..].find(&open) {
            let start = from + k + open.len();
            let len = html[start..].find(&close).expect("heading closes");
            found.push((start, html[start..start + len].to_owned()));
            from = start + len;
        }
    }
    found.sort();
    found.into_iter().map(|(_, h)| h).collect()
}

fn without_inline_syntax(text: &str) -> bool {
    !text.contains(['\\', '`', '*', '_', '[', ']', '!', '<', '&'])
        && text
            .split('\n')
            .rev()
            .skip(1)
            .all(|line| !line.ends_with("  "))
}

fn rendered_text(text: &str) -> String {
    let lines: Vec<&str> = text
        .split('\n')
        .map(|l| l.trim_matches([' ', '\t']))
        .collect();
    escape_html(&lines.join("\n"))
}

#[test]
fn commonmark_spec_examples_match_the_spec_leaf_content() {
    let examples = spec_examples();
    let html = decode(include_str!("../tests/data/commonmark-0.31.2-html.txt"));
    assert_eq!(html.len(), examples.len());
    let mut failures = Vec::new();
    let mut deviations_seen = 0;
    let (mut code, mut heads, mut heads_skipped, mut paras, mut paras_skipped) = (0, 0, 0, 0, 0);
    for (i, (text, html)) in examples.iter().zip(&html).enumerate() {
        let n = i + 1;
        if frontmatter::locate(text).is_some() {
            continue;
        }
        crate::build::PARAGRAPH_TEXTS.with(|t| t.borrow_mut().clear());
        let blocks = parse(text).blocks();
        let paragraphs = crate::build::PARAGRAPH_TEXTS.with(|t| t.take());
        let ours = code_lines(&blocks, text);
        let spec = spec_code_blocks(html);
        if let Some((_, want)) = CONTENT_DEVIATIONS.iter().find(|(t, _)| t == text) {
            deviations_seen += 1;
            if spec != [want.iter().map(|l| (*l).to_owned()).collect::<Vec<_>>()] {
                failures.push(format!(
                    "example {n}: the listed spec text is not the spec's: {spec:?}"
                ));
            }
            if ours == spec {
                failures.push(format!(
                    "example {n}: code content now matches the spec; drop it from CONTENT_DEVIATIONS"
                ));
            }
        } else if ours != spec {
            failures.push(format!(
                "example {n}: {text:?}\n  ours {ours:?}\n  spec {spec:?}"
            ));
        }
        code += spec.len();
        let mut ours_heads = Vec::new();
        headings(&blocks, text, &mut ours_heads);
        let spec_heads = spec_headings(html);
        if ours_heads.len() != spec_heads.len() {
            failures.push(format!(
                "example {n}: {} headings, the spec has {}",
                ours_heads.len(),
                spec_heads.len()
            ));
        }
        for (ours, spec) in ours_heads.iter().zip(&spec_heads) {
            if !without_inline_syntax(ours) {
                heads_skipped += 1;
            } else {
                heads += 1;
                if rendered_text(ours) != *spec {
                    failures.push(format!(
                        "example {n}: heading {ours:?}, the spec renders {spec:?}"
                    ));
                }
            }
        }
        for p in &paragraphs {
            if !without_inline_syntax(p) {
                paras_skipped += 1;
                continue;
            }
            paras += 1;
            let body = rendered_text(p.trim_end());
            let found = ['>', '\n'].iter().any(|before| {
                html.contains(&format!("{before}{body}<"))
                    || html.contains(&format!("{before}{body}\n<"))
            });
            if !found {
                failures.push(format!("example {n}: paragraph {p:?} is not in {html:?}"));
            }
        }
    }
    if deviations_seen != 3 {
        failures.push(format!(
            "{deviations_seen} of the 3 spec deviations were seen"
        ));
    }
    println!(
        "leaf content: {code} code blocks exact; {heads} headings compared, {heads_skipped} skipped for inline syntax; {paras} paragraphs compared, {paras_skipped} skipped for inline syntax"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn commonmark_spec_examples_match_pulldown_block_structure() {
    let examples = spec_examples();
    assert_eq!(examples.len(), 652);
    let mut failures = Vec::new();
    for (i, text) in examples.iter().enumerate() {
        if frontmatter::locate(text).is_some() {
            continue;
        }
        let ours = strip(&parse(text).blocks());
        let theirs = crate::differential::oracle_with_trimmed_ends(text, &oracle::blocks(text));
        if ours != theirs {
            failures.push(format!(
                "example {}: {text:?}\nours:\n{}pulldown:\n{}",
                i + 1,
                show(text, &ours),
                show(text, &theirs)
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} examples differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

struct Fake(
    comrak::nodes::NodeValue,
    (usize, usize, usize, usize),
    Vec<Fake>,
);

fn fake_node<'a>(arena: &'a comrak::Arena<'a>, fake: &Fake) -> &'a comrak::nodes::AstNode<'a> {
    let node: &'a comrak::nodes::AstNode<'a> = arena.alloc(comrak::nodes::AstNode::from(
        comrak::nodes::Ast::new_with_sourcepos(fake.0.clone(), fake.1.into()),
    ));
    for child in &fake.2 {
        node.append(fake_node(arena, child));
    }
    node
}

fn fake_skeleton(text: &str, blocks: Vec<Fake>) -> Vec<(Skeleton, usize)> {
    let arena = comrak::Arena::new();
    let root = fake_node(
        &arena,
        &Fake(comrak::nodes::NodeValue::Document, (1, 1, 1, 1), blocks),
    );
    comrak_skeleton(text, &Lines::new(text), root, &[])
}

fn bullets(pos: (usize, usize, usize, usize), items: Vec<Fake>) -> Fake {
    Fake(
        comrak::nodes::NodeValue::List(comrak::nodes::NodeList::bullet(b'-', true)),
        pos,
        items,
    )
}

fn item(pos: (usize, usize, usize, usize), children: Vec<Fake>) -> Fake {
    Fake(
        comrak::nodes::NodeValue::Item(comrak::nodes::NodeList::bullet(b'-', true)),
        pos,
        children,
    )
}

fn quote(pos: (usize, usize, usize, usize), children: Vec<Fake>) -> Fake {
    Fake(comrak::nodes::NodeValue::BlockQuote, pos, children)
}

fn para(line: usize, column: usize) -> Fake {
    Fake(
        comrak::nodes::NodeValue::Paragraph,
        (line, column, line, column),
        Vec::new(),
    )
}

fn quoted_list(list_end: (usize, usize)) -> Vec<Fake> {
    vec![quote(
        (1, 1, 2, 1),
        vec![bullets(
            (1, 3, list_end.0, list_end.1),
            vec![item((1, 3, 1, 5), vec![para(1, 5)])],
        )],
    )]
}

fn wide_second_item(inner_end: (usize, usize)) -> Vec<Fake> {
    vec![Fake(
        comrak::nodes::NodeValue::List(comrak::nodes::NodeList::ordered(
            1,
            comrak::nodes::ListDelimType::Period,
            true,
        )),
        (1, 1, 3, 9),
        vec![
            item((1, 1, 1, 4), vec![para(1, 4)]),
            item(
                (2, 1, 3, 9),
                vec![quote(
                    (2, 9, 3, 9),
                    vec![bullets(
                        (2, 11, inner_end.0, inner_end.1),
                        vec![item((2, 11, inner_end.0, inner_end.1), vec![para(2, 13)])],
                    )],
                )],
            ),
        ],
    )]
}

const QUOTED_LIST: &str = "> - a\n>\n";
const WIDE_SECOND_ITEM: &str = "1. a\n100000. > - b\n        >\n";

#[test]
fn comrak_lists_and_items_inside_containers_ending_on_their_content_pass_through_unchanged() {
    let quoted = fake_skeleton(QUOTED_LIST, quoted_list((1, 5)));
    assert_eq!(quoted.len(), 1);
    assert_eq!(quoted[0].1, 7);
    assert_eq!(quoted[0].0.children[0].shape, Shape::List(false));
    assert_eq!(quoted[0].0.children[0].last_line, 0);
    let wide = fake_skeleton(WIDE_SECOND_ITEM, wide_second_item((2, 13)));
    assert_eq!(wide.len(), 1);
    assert_eq!(wide[0].1, 28);
    assert_eq!(wide[0].0.children[1].children[0].children[0].last_line, 1);
}

#[test]
fn comrak_top_level_lists_and_items_are_trimmed_over_trailing_blank_lines() {
    let top = fake_skeleton(
        "- a\n\n",
        vec![bullets(
            (1, 1, 2, 1),
            vec![item((1, 1, 2, 1), vec![para(1, 3)])],
        )],
    );
    assert_eq!(top.len(), 1);
    assert_eq!(top[0].1, 4);
    assert_eq!(top[0].0.shape, Shape::List(false));
    assert_eq!(top[0].0.last_line, 0);
}

#[test]
#[should_panic(
    expected = "comrak ended a nested List(false) 2..7 over trailing blank lines from 6"
)]
fn a_comrak_list_in_a_quote_ending_over_a_quote_blank_line_fails_loudly() {
    fake_skeleton(QUOTED_LIST, quoted_list((2, 1)));
}

#[test]
#[should_panic(expected = "comrak ended a nested Item 15..28 over trailing blank lines from 19")]
fn a_comrak_item_in_a_quote_in_a_wide_item_ending_over_a_blank_line_fails_loudly() {
    fake_skeleton(WIDE_SECOND_ITEM, wide_second_item((3, 9)));
}
