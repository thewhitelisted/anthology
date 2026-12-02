use proptest::prelude::*;

use crate::differential::{BODIES, PREFIXES, show, strip};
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
) -> Vec<Skeleton> {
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
            Some(Skeleton {
                shape,
                start: first_text(text, start, end),
                last_line: last_text_line(text, lines, start, end),
                math,
                children: comrak_skeleton(text, lines, child),
            })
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
        is_marker && !w[1].is_empty() && w[1].trim().is_empty()
    })
}

fn raw_end_tag(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    ["</pre", "</script", "</style", "</textarea"]
        .iter()
        .any(|t| lower.contains(t))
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

pub(crate) fn comrak_mismatch(text: &str) -> Option<String> {
    if frontmatter::locate(text).is_some() || raw_end_tag(text) || spaces_after_empty_item(text) {
        return None;
    }
    let blocks = parse(text).blocks();
    if closer_after_text(text, &blocks) {
        return None;
    }
    let lines = Lines::new(text);
    let ours = our_skeleton(text, &lines, &blocks);
    let arena = comrak::Arena::new();
    let mut options = comrak::Options::default();
    options.extension.math_dollars = true;
    options.extension.math_dollars_block = true;
    let root = comrak::parse_document(&arena, text, &options);
    let theirs = comrak_skeleton(text, &lines, root);
    (ours != theirs).then(|| format!("{text:?}\nours:\n{ours:#?}\ncomrak:\n{theirs:#?}"))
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
    #![proptest_config(ProptestConfig { cases: 4000, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn math_blocks_match_comrak_on_container_mixes(text in math_mix()) {
        if let Some(m) = comrak_mismatch(&text) {
            return Err(TestCaseError::fail(m));
        }
    }
}

fn spec_examples() -> Vec<String> {
    include_str!("../tests/data/commonmark-0.31.2-examples.txt")
        .lines()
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
        let theirs = oracle::blocks(text);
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
