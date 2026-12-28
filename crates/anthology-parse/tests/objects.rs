#[path = "support/input_space.rs"]
mod input_space;
#[path = "support/note.rs"]
mod note;

use std::cmp::Reverse;

use anthology_parse::{
    BlockKind, Document, Edit, Inline, ListItem, ObjectKind, Span, Task, TaskState, TextObject,
    parse, reparse,
};
use input_space::INPUT_SPACE;
use proptest::prelude::*;

const KINDS: [ObjectKind; 5] = [
    ObjectKind::Math,
    ObjectKind::Link,
    ObjectKind::FencedCode,
    ObjectKind::Section,
    ObjectKind::OpenTask,
];

const FRAGMENTS: &[&str] = &[
    "$",
    "$$",
    "$x$",
    "\\$",
    "\n",
    "\n",
    "\n\n",
    "\r\n",
    "a",
    "b c",
    "[a](b)",
    "[l](<t u>)",
    "![i](j)",
    "[",
    "](",
    ")",
    "```",
    "```rs\n",
    "~~~\n",
    "# ",
    "## ",
    "### ",
    "x\n===\n",
    "- [ ] ",
    "- [x] ",
    "- ",
    "  ",
    "    ",
    "> ",
    "`",
    "@due(1)",
    "é",
    "$$\n",
    "\n$$",
];

fn reference_objects(doc: &Document, kind: ObjectKind) -> Vec<TextObject> {
    let blocks = doc.blocks();
    let mut found = Vec::new();
    if kind == ObjectKind::Section {
        for (index, block) in blocks.iter().enumerate() {
            let BlockKind::Heading { level, .. } = block.kind() else {
                continue;
            };
            let end = blocks[index + 1..]
                .iter()
                .find(|later| matches!(later.kind(), BlockKind::Heading { level: other, .. } if other <= level))
                .map_or(doc.len, |later| later.span().start);
            found.push(TextObject {
                kind,
                outer: Span::new(block.span().start, end),
                inner: Span::new(block.span().end, end),
            });
        }
        return found;
    }
    for block in &blocks {
        for index in block.preorder() {
            let node = &block[index];
            let mut push = |outer, inner| found.push(TextObject { kind, outer, inner });
            match (&node.kind, kind) {
                (BlockKind::DisplayMath { content, .. }, ObjectKind::Math)
                | (BlockKind::FencedCode { content, .. }, ObjectKind::FencedCode) => {
                    push(node.span, content.span);
                }
                (
                    BlockKind::ListItem(ListItem {
                        marker,
                        task:
                            Some(Task {
                                state: TaskState::Open,
                                checkbox,
                            }),
                        ..
                    }),
                    ObjectKind::OpenTask,
                ) => push(Span::new(marker.start, node.span.end), *checkbox),
                _ => {}
            }
            for inline in &node.inlines {
                match (inline, kind) {
                    (Inline::Math { span, content, .. }, ObjectKind::Math) => {
                        push(*span, content.span)
                    }
                    (
                        Inline::Link {
                            span,
                            label,
                            image: false,
                            ..
                        },
                        ObjectKind::Link,
                    ) => {
                        push(*span, *label);
                    }
                    _ => {}
                }
            }
        }
    }
    found
}

fn reference_at(objects: &[TextObject], offset: usize) -> Option<TextObject> {
    objects
        .iter()
        .filter(|object| object.outer.start <= offset && offset < object.outer.end)
        .min_by_key(|object| object.outer.end - object.outer.start)
        .copied()
}

fn reference_next(objects: &[TextObject], offset: usize) -> Option<TextObject> {
    objects
        .iter()
        .filter(|object| object.outer.start > offset)
        .min_by_key(|object| (object.outer.start, Reverse(object.outer.end)))
        .copied()
}

fn reference_prev(objects: &[TextObject], offset: usize) -> Option<TextObject> {
    objects
        .iter()
        .filter(|object| object.outer.start < offset)
        .max_by_key(|object| (object.outer.start, object.outer.end))
        .copied()
}

fn check_queries(text: &str, doc: &Document) -> Result<(), String> {
    for kind in KINDS {
        let objects = reference_objects(doc, kind);
        for object in &objects {
            let (outer, inner) = (object.outer, object.inner);
            if !(outer.start <= inner.start
                && inner.start <= inner.end
                && inner.end <= outer.end
                && outer.end <= text.len())
            {
                return Err(format!("{kind:?} {object:?} is not nested in {text:?}"));
            }
        }
        for offset in 0..=text.len() + 1 {
            let actual = (
                doc.object_at(kind, offset),
                doc.next_object(kind, offset),
                doc.prev_object(kind, offset),
            );
            let expected = (
                reference_at(&objects, offset),
                reference_next(&objects, offset),
                reference_prev(&objects, offset),
            );
            if actual != expected {
                return Err(format!(
                    "{kind:?} at {offset} of {text:?}: got {actual:?}, the reference finds {expected:?}"
                ));
            }
        }
    }
    Ok(())
}

fn check_reparsed(text: &str, start: usize, end: usize, insert: &str) -> Result<(), String> {
    let previous = parse(text);
    check_queries(text, &previous)?;
    let edited = [&text[..start], insert, &text[end..]].concat();
    let edit = Edit {
        start,
        old_end: end,
        new_end: start + insert.len(),
    };
    let reparsed = reparse(&previous, &edited, edit)
        .map_err(|error| error.to_string())?
        .document;
    check_queries(&edited, &reparsed)?;
    let fresh = parse(&edited);
    for kind in KINDS {
        for offset in 0..=edited.len() + 1 {
            let incremental = (
                reparsed.object_at(kind, offset),
                reparsed.next_object(kind, offset),
                reparsed.prev_object(kind, offset),
            );
            let full = (
                fresh.object_at(kind, offset),
                fresh.next_object(kind, offset),
                fresh.prev_object(kind, offset),
            );
            if incremental != full {
                return Err(format!(
                    "{kind:?} at {offset} differs after reparse of {edited:?}"
                ));
            }
        }
    }
    Ok(())
}

fn slices(text: &str, object: Option<TextObject>) -> Option<(&str, &str)> {
    let object = object?;
    Some((object.outer.slice(text)?, object.inner.slice(text)?))
}

#[test]
fn examples() {
    let text = "intro\n# A\nsee $x$ and [l](<t u>) ![i](j) [m](n)\n## B\n- [ ] t\n  - [x] d\n```rs\ncode\n```\n# C\n$$\ny\n$$\n";
    let doc = parse(text);
    let at = |needle: &str| text.find(needle).expect("the needle is in the text");
    let math = at("$x$");
    for offset in [math, math + 1, math + 2] {
        assert_eq!(
            slices(text, doc.object_at(ObjectKind::Math, offset)),
            Some(("$x$", "x"))
        );
    }
    assert_eq!(doc.object_at(ObjectKind::Math, math + 3), None);
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Link, at("[l]"))),
        Some(("[l](<t u>)", "l"))
    );
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Link, at("t u>)") + 4)),
        Some(("[l](<t u>)", "l"))
    );
    assert_eq!(doc.object_at(ObjectKind::Link, at("![i]") + 1), None);
    assert_eq!(
        slices(text, doc.next_object(ObjectKind::Link, at("[l]"))),
        Some(("[m](n)", "m"))
    );
    assert_eq!(
        slices(text, doc.prev_object(ObjectKind::Link, at("[m]"))),
        Some(("[l](<t u>)", "l"))
    );

    let a_section =
        "# A\nsee $x$ and [l](<t u>) ![i](j) [m](n)\n## B\n- [ ] t\n  - [x] d\n```rs\ncode\n```\n";
    let a_body =
        "see $x$ and [l](<t u>) ![i](j) [m](n)\n## B\n- [ ] t\n  - [x] d\n```rs\ncode\n```\n";
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Section, at("see"))),
        Some((a_section, a_body))
    );
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Section, at("# A"))),
        Some((a_section, a_body))
    );
    assert_eq!(doc.object_at(ObjectKind::Section, 0), None);
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Section, at("code"))),
        Some((
            "## B\n- [ ] t\n  - [x] d\n```rs\ncode\n```\n",
            "- [ ] t\n  - [x] d\n```rs\ncode\n```\n"
        ))
    );
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::Section, at("$$"))),
        Some(("# C\n$$\ny\n$$\n", "$$\ny\n$$\n"))
    );
    assert_eq!(doc.object_at(ObjectKind::Section, text.len()), None);
    assert_eq!(
        doc.next_object(ObjectKind::Section, 0)
            .map(|s| s.outer.start),
        Some(at("# A"))
    );
    assert_eq!(
        doc.next_object(ObjectKind::Section, at("# A"))
            .map(|s| s.outer.start),
        Some(at("## B"))
    );
    assert_eq!(
        doc.prev_object(ObjectKind::Section, text.len())
            .map(|s| s.outer.start),
        Some(at("# C"))
    );
    assert_eq!(doc.prev_object(ObjectKind::Section, at("# A")), None);

    assert_eq!(
        slices(text, doc.object_at(ObjectKind::FencedCode, at("code"))),
        Some(("```rs\ncode\n```\n", "code\n"))
    );
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::OpenTask, at("d\n```"))),
        Some(("- [ ] t\n  - [x] d\n", "[ ]"))
    );
    assert_eq!(doc.next_object(ObjectKind::OpenTask, at("- [ ]")), None);
    assert_eq!(
        slices(text, doc.next_object(ObjectKind::Math, math)),
        Some(("$$\ny\n$$\n", "\ny\n"))
    );
    assert_eq!(
        slices(text, doc.prev_object(ObjectKind::Math, text.len())),
        Some(("$$\ny\n$$\n", "\ny\n"))
    );
    assert_eq!(
        slices(text, doc.prev_object(ObjectKind::Math, at("$$"))),
        Some(("$x$", "x"))
    );
}

#[test]
fn nested_open_tasks_start_at_their_markers_and_the_innermost_contains_the_cursor() {
    let text = "> - [ ] a\n>   - [ ] b\n";
    let doc = parse(text);
    let inner = doc
        .object_at(ObjectKind::OpenTask, text.find('b').unwrap())
        .unwrap();
    assert_eq!(inner.outer.slice(text), Some("- [ ] b\n"));
    let outer = doc
        .object_at(ObjectKind::OpenTask, text.find('a').unwrap())
        .unwrap();
    assert_eq!(outer.outer.slice(text), Some("- [ ] a\n>   - [ ] b\n"));
    assert_eq!(doc.next_object(ObjectKind::OpenTask, 0), Some(outer));
    assert_eq!(
        doc.next_object(ObjectKind::OpenTask, outer.outer.start),
        Some(inner)
    );
}

#[test]
fn an_unclosed_fence_and_display_math_run_to_the_end() {
    let text = "~~~\nopen\n";
    let doc = parse(text);
    assert_eq!(
        slices(text, doc.object_at(ObjectKind::FencedCode, 5)),
        Some((text, "open\n"))
    );
    let text = "$$\na\n\nb";
    let doc = parse(text);
    let math = doc.object_at(ObjectKind::Math, 0).unwrap();
    assert_eq!(math.outer.end, text.len());
}

#[test]
fn section_jumps_visit_headings_of_any_level_and_skip_quoted_headings() {
    let text = "# Title\nintro\n## Sub\n> ### Quoted\n### Deep\nbody\n";
    let doc = parse(text);
    let at = |needle: &str| text.find(needle).expect("needle in text");
    assert_eq!(
        doc.next_object(ObjectKind::Section, at("# Title"))
            .map(|s| s.outer.start),
        Some(at("## Sub"))
    );
    assert_eq!(
        doc.next_object(ObjectKind::Section, at("## Sub"))
            .map(|s| s.outer.start),
        Some(at("### Deep"))
    );
    assert_eq!(doc.next_object(ObjectKind::Section, at("### Deep")), None);
    assert_eq!(
        doc.prev_object(ObjectKind::Section, at("### Deep"))
            .map(|s| s.outer.start),
        Some(at("## Sub"))
    );
    assert_eq!(
        doc.prev_object(ObjectKind::Section, at("## Sub"))
            .map(|s| s.outer.start),
        Some(at("# Title"))
    );
}

#[test]
fn input_space_corpus_matches_the_reference_at_every_offset() {
    for (class, text) in INPUT_SPACE {
        check_queries(text, &parse(text)).unwrap_or_else(|error| panic!("{class}: {error}"));
    }
}

#[test]
fn input_space_corpus_matches_after_reparse_at_every_boundary() {
    for (class, text) in INPUT_SPACE {
        let bounds: Vec<usize> = text
            .char_indices()
            .map(|(at, _)| at)
            .chain([text.len()])
            .collect();
        for &at in &bounds {
            for insert in ["$", "\n", "# ", "](x)", "- [ ] "] {
                check_reparsed(text, at, at, insert)
                    .unwrap_or_else(|error| panic!("{class}: {error}"));
            }
        }
        for pair in bounds.windows(2) {
            check_reparsed(text, pair[0], pair[1], "")
                .unwrap_or_else(|error| panic!("{class}: {error}"));
        }
    }
}

#[test]
fn commonmark_spec_examples_match_the_reference_at_every_offset() {
    let examples: Vec<String> = include_str!("data/commonmark-0.31.2-examples.txt")
        .lines()
        .map(|line| {
            let mut out = String::new();
            let mut chars = line.chars();
            while let Some(c) = chars.next() {
                match (c, c == '\\') {
                    (_, true) => match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('r') => out.push('\r'),
                        Some(other) => out.push(other),
                        None => out.push('\\'),
                    },
                    (c, false) => out.push(c),
                }
            }
            out
        })
        .collect();
    assert!(examples.len() > 600);
    for example in &examples {
        check_queries(example, &parse(example)).unwrap_or_else(|error| panic!("{error}"));
    }
}

#[test]
fn a_realistic_note_matches_the_reference_at_every_offset() {
    let text = note::realistic_note(6_000);
    check_queries(&text, &parse(&text)).unwrap();
}

#[test]
fn ranged_block_walk_matches_full_scan_across_offsets_and_ranges() {
    let text = note::realistic_note(4_000);
    let doc = parse(&text);
    let all = doc.blocks();
    assert!(all.len() > 20);

    for offset in 0..=text.len() {
        let expected = all
            .iter()
            .find(|b| b.span().start <= offset && offset < b.span().end);
        assert_eq!(doc.block_at(offset).as_ref(), expected);
        assert_eq!(
            doc.block_ref_at(offset)
                .map(|b| b.to_owned_block())
                .as_ref(),
            expected
        );
    }

    let sample_points: Vec<usize> = (0..=text.len()).step_by(97).chain([text.len()]).collect();
    for &start in &sample_points {
        for &end in &sample_points {
            let expected: Vec<_> = all
                .iter()
                .filter(|b| start < end && b.span().start < end && start < b.span().end)
                .cloned()
                .collect();
            let got = doc.blocks_in_range(start..end);
            assert_eq!(got, expected, "range {start}..{end}");
            let mut visited = 0usize;
            doc.visit_blocks_in_range(start..end, |b| {
                assert_eq!(b.span(), expected[visited].span());
                visited += 1;
            });
            assert_eq!(visited, expected.len(), "visited count for {start}..{end}");
        }
    }

    let mid = &all[all.len() / 2];
    let mut visited = 0usize;
    doc.visit_blocks_in_range(mid.span().start..mid.span().end, |b| {
        assert_eq!(b.span(), mid.span());
        visited += 1;
    });
    assert_eq!(visited, 1);
}

fn markdownish() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(FRAGMENTS), 0..30).prop_map(|parts| parts.concat())
}

fn edit_case() -> impl Strategy<Value = (String, usize, usize, String)> {
    (
        markdownish(),
        any::<prop::sample::Index>(),
        any::<prop::sample::Index>(),
        markdownish(),
    )
        .prop_map(|(text, a, b, insert)| {
            let bounds: Vec<usize> = text
                .char_indices()
                .map(|(at, _)| at)
                .chain([text.len()])
                .collect();
            let x = bounds[a.index(bounds.len())];
            let y = bounds[b.index(bounds.len())];
            let insert: String = insert.chars().take(10).collect();
            (text, x.min(y), x.max(y), insert)
        })
}

proptest! {
    #![proptest_config(test_knobs::cases(512))]

    #[test]
    fn generated_documents_match_the_reference_at_every_offset(text in markdownish()) {
        check_queries(&text, &parse(&text)).map_err(TestCaseError::fail)?;
    }

    #[test]
    fn queries_on_a_reparsed_document_match_the_reference_and_a_full_parse(
        (text, start, end, insert) in edit_case(),
    ) {
        check_reparsed(&text, start, end, &insert).map_err(TestCaseError::fail)?;
    }
}
