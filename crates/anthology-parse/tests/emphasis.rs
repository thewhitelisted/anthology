use anthology_parse::{Document, Edit, EmphasisMarker, Inline, Priority, Span, parse, reparse};
use proptest::prelude::*;
use pulldown_cmark::{Event, LinkType, Options, Parser, Tag};

fn decode_examples(raw: &str) -> Vec<String> {
    raw.lines()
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

fn our_emphasis_events(doc: &Document) -> Vec<(bool, usize, usize)> {
    let mut out = Vec::new();
    for block in doc.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                match inline {
                    Inline::Emphasis { span, .. } => out.push((false, span.start, span.end)),
                    Inline::Strong { span, .. } => out.push((true, span.start, span.end)),
                    _ => {}
                }
            }
        }
    }
    out.sort_by_key(|&(strong, start, end)| (start, std::cmp::Reverse(end), strong));
    out
}

fn pulldown_emphasis_events(text: &str) -> Vec<(bool, usize, usize)> {
    let mut out = Vec::new();
    for (event, range) in Parser::new_ext(text, Options::empty()).into_offset_iter() {
        match event {
            Event::Start(Tag::Emphasis) => out.push((false, range.start, range.end)),
            Event::Start(Tag::Strong) => out.push((true, range.start, range.end)),
            _ => {}
        }
    }
    out.sort_by_key(|&(strong, start, end)| (start, std::cmp::Reverse(end), strong));
    out
}

#[test]
fn commonmark_emphasis_spec_examples_match_pulldown() {
    let examples = decode_examples(include_str!("data/commonmark-0.31.2-examples.txt"));
    assert_eq!(examples.len(), 652);
    let mut compared = 0;
    let mut failures = Vec::new();
    for number in 350..=480 {
        let text = &examples[number - 1];
        if text.contains("]: ") || text.contains('$') {
            continue;
        }
        compared += 1;
        let ours = our_emphasis_events(&parse(text));
        let theirs = pulldown_emphasis_events(text);
        if ours != theirs {
            failures.push(format!(
                "example {number}: {text:?}\n  ours:   {ours:?}\n  theirs: {theirs:?}"
            ));
        }
    }
    assert!(compared >= 120, "expected >= 120 examples, got {compared}");
    assert!(
        failures.is_empty(),
        "{} / {compared} CommonMark emphasis examples failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn leading_emphasis_openers_allow_tags_priorities_and_tokens() {
    let doc = parse("*#tag* **#urgent** _#note_ __#deep__");
    let inlines = doc.blocks()[0].inlines().to_vec();
    assert_eq!(
        inlines,
        vec![
            Inline::Emphasis {
                span: Span::new(0, 6),
                content: Span::new(1, 5),
                marker: EmphasisMarker::Star,
            },
            Inline::Tag {
                span: Span::new(1, 5),
                name: Span::new(2, 5),
                normalized: "tag".to_owned(),
            },
            Inline::Strong {
                span: Span::new(7, 18),
                content: Span::new(9, 16),
                marker: EmphasisMarker::Star,
            },
            Inline::Tag {
                span: Span::new(9, 16),
                name: Span::new(10, 16),
                normalized: "urgent".to_owned(),
            },
            Inline::Emphasis {
                span: Span::new(19, 26),
                content: Span::new(20, 25),
                marker: EmphasisMarker::Underscore,
            },
            Inline::Tag {
                span: Span::new(20, 25),
                name: Span::new(21, 25),
                normalized: "note".to_owned(),
            },
            Inline::Strong {
                span: Span::new(27, 36),
                content: Span::new(29, 34),
                marker: EmphasisMarker::Underscore,
            },
            Inline::Tag {
                span: Span::new(29, 34),
                name: Span::new(30, 34),
                normalized: "deep".to_owned(),
            },
        ]
    );

    let task = parse("- [ ] **!high** _!med_ **@due(2026-01-01)**");
    let task_blocks = task.blocks();
    let item_para = &task_blocks[0].nodes()[2];
    assert!(item_para.inlines.contains(&Inline::Strong {
        span: Span::new(6, 15),
        content: Span::new(8, 13),
        marker: EmphasisMarker::Star,
    }));
    assert!(item_para.inlines.contains(&Inline::Priority {
        span: Span::new(8, 13),
        level: Priority::High,
    }));
    assert!(item_para.inlines.contains(&Inline::Emphasis {
        span: Span::new(16, 22),
        content: Span::new(17, 21),
        marker: EmphasisMarker::Underscore,
    }));
    assert!(item_para.inlines.contains(&Inline::Priority {
        span: Span::new(17, 21),
        level: Priority::Med,
    }));
    assert!(item_para.inlines.contains(&Inline::Strong {
        span: Span::new(23, 43),
        content: Span::new(25, 41),
        marker: EmphasisMarker::Star,
    }));
    assert!(item_para.inlines.contains(&Inline::TaskToken {
        span: Span::new(25, 41),
        name: Span::new(26, 29),
        arg: Span::new(30, 40),
    }));
}

#[test]
fn midword_hashes_and_standalone_trailing_underscore_tags_do_not_false_positive() {
    let doc = parse("foo#bar example.com#anchor a*#b* \\*#tag* **a**#tag");
    for inline in doc.blocks()[0].inlines() {
        assert!(
            !matches!(inline, Inline::Tag { .. }),
            "unexpected tag: {inline:?}"
        );
    }

    let standalone = parse("#foo_bar_");
    assert_eq!(
        standalone.blocks()[0].inlines(),
        &[Inline::Tag {
            span: Span::new(0, 9),
            name: Span::new(1, 9),
            normalized: "foo_bar_".to_owned(),
        }]
    );
}

type Found = (&'static str, usize, usize);

fn tags_and_emphasis(text: &str) -> Vec<Found> {
    let doc = parse(text);
    let mut out: Vec<Found> = doc.blocks()[0]
        .inlines()
        .iter()
        .filter_map(|inline| match inline {
            Inline::Tag { name, .. } => Some(("tag", name.start, name.end)),
            Inline::Emphasis { span, .. } => Some(("em", span.start, span.end)),
            Inline::Strong { span, .. } => Some(("strong", span.start, span.end)),
            _ => None,
        })
        .collect();
    out.sort_unstable();
    out
}

#[test]
fn a_tags_trailing_underscore_closes_only_an_open_underscore_emphasis() {
    let cases: &[(&str, &[Found])] = &[
        ("_see #foo_", &[("em", 0, 10), ("tag", 6, 9)]),
        ("#__init__", &[("tag", 1, 9)]),
        ("_a_ #__init__", &[("em", 0, 3), ("tag", 5, 13)]),
        ("_a_ #foo_", &[("em", 0, 3), ("tag", 5, 9)]),
        ("__see #foo__", &[("strong", 0, 12), ("tag", 7, 10)]),
        ("*see #foo_*", &[("em", 0, 11), ("tag", 6, 10)]),
        ("_a #b_ #c_", &[("em", 0, 6), ("tag", 4, 5), ("tag", 8, 10)]),
        ("_x [ #foo_](u)", &[("tag", 6, 10)]),
        ("_x [ #foo_ y", &[("em", 0, 10), ("tag", 6, 9)]),
    ];
    for (text, want) in cases {
        let mut want = want.to_vec();
        want.sort_unstable();
        assert_eq!(tags_and_emphasis(text), want, "{text:?}");
    }
}

#[test]
fn math_precedence_and_no_strikethrough() {
    let math_doc = parse("$a*b*c$ $$d_e_f$$ *$x$* **$$y$$**");
    let ems = our_emphasis_events(&math_doc);
    assert_eq!(ems, vec![(false, 18, 23), (true, 24, 33)]);

    let strike = parse("~~struck~~");
    assert!(strike.blocks()[0].inlines().is_empty());
}

type Atomic = (&'static str, usize, usize);

fn our_autolinks(text: &str) -> Vec<Atomic> {
    let mut out = Vec::new();
    for block in parse(text).blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                match inline {
                    Inline::Autolink { span, .. } => out.push(("uri", span.start, span.end)),
                    Inline::EmailAutolink { span, .. } => out.push(("email", span.start, span.end)),
                    _ => {}
                }
            }
        }
    }
    out.sort_unstable();
    out
}

fn pulldown_autolinks(text: &str) -> Vec<Atomic> {
    let mut out = Vec::new();
    for (event, range) in Parser::new_ext(text, Options::empty()).into_offset_iter() {
        if let Event::Start(Tag::Link { link_type, .. }) = event {
            match link_type {
                LinkType::Autolink => out.push(("uri", range.start, range.end)),
                LinkType::Email => out.push(("email", range.start, range.end)),
                _ => {}
            }
        }
    }
    out.sort_unstable();
    out
}

#[test]
fn commonmark_autolink_spec_examples_match_pulldown() {
    let examples = decode_examples(include_str!("data/commonmark-0.31.2-examples.txt"));
    let mut emails = 0;
    for number in 594..=612 {
        let text = &examples[number - 1];
        let ours = our_autolinks(text);
        emails += ours.iter().filter(|a| a.0 == "email").count();
        assert_eq!(ours, pulldown_autolinks(text), "example {number}: {text:?}");
    }
    assert_eq!(emails, 2);
}

#[test]
fn email_autolinks_are_atomic_and_follow_the_label_rules() {
    let doc = parse("*a <b*@c.de>");
    assert_eq!(
        doc.blocks()[0].inlines(),
        &[Inline::EmailAutolink {
            span: Span::new(3, 12),
            address: Span::new(4, 11),
        }]
    );
    let labels = format!("<a@{}.c> <a@{}.c>", "b".repeat(63), "b".repeat(64));
    assert_eq!(our_autolinks(&labels), vec![("email", 0, 69)]);
    assert_eq!(our_autolinks("<a@b>"), vec![("email", 0, 5)]);
    for text in [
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
    ] {
        assert_eq!(our_autolinks(text), pulldown_autolinks(text), "{text:?}");
        assert!(
            !our_autolinks(text).iter().any(|a| a.0 == "email"),
            "{text:?}"
        );
    }
}

fn email_piece() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "<", ">", "@", ".", "-", "_", "+", "a", "B", "1", " ", "*", "\\", ":", "h:", "`", "\u{A0}",
        "é", "#x", "[", "](u)",
    ])
}

fn link_destination(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for block in parse(text).blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Link { target, .. } = inline {
                    out.push(text[target.start..target.end].to_owned());
                }
            }
        }
    }
    out
}

fn pulldown_destinations(text: &str) -> Vec<String> {
    Parser::new_ext(text, Options::empty())
        .filter_map(|event| match event {
            Event::Start(Tag::Link { dest_url, .. }) => Some(dest_url.to_string()),
            _ => None,
        })
        .collect()
}

#[test]
fn a_bare_destination_stops_only_at_ascii_space_or_controls() {
    for (text, want) in [
        ("[a](b\u{A0}c)", vec!["b\u{A0}c"]),
        ("[a](\u{A0}b)", vec!["\u{A0}b"]),
        ("[a](b\u{2003}c)", vec!["b\u{2003}c"]),
        ("[a](b\u{A0}\"t\")", vec!["b\u{A0}\"t\""]),
        ("[a](<b\u{A0}c>)", vec!["b\u{A0}c"]),
        ("[a](b \"t\u{A0}\")", vec!["b"]),
        ("[a](b(c\u{A0}d))", vec!["b(c\u{A0}d)"]),
        ("[a](<b>\u{A0}\"t\")", vec![]),
        ("[a](b\tc)", vec![]),
        ("[a](b\u{85}c)", vec!["b\u{85}c"]),
        ("[a](b c)", vec![]),
    ] {
        assert_eq!(link_destination(text), want, "{text:?}");
        assert_eq!(pulldown_destinations(text), want, "{text:?}");
    }
}

fn trailing_piece() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "_", "__", "*", "**", " ", "a", "#foo", "#a_", "!high", "!low_", "_x", "x_", "[", "](u)",
        "\\_", "`", "#b__",
    ])
}

proptest! {
    #![proptest_config(test_knobs::cases(500))]

    #[test]
    fn autolinks_match_pulldown(parts in prop::collection::vec(email_piece(), 1..20)) {
        let text = format!("x {} y", parts.concat());
        prop_assert_eq!(our_autolinks(&text), pulldown_autolinks(&text), "text = {:?}", text);
    }

    #[test]
    fn a_tag_or_priority_followed_by_underscore_ends_where_an_underscore_emphasis_closes(
        parts in prop::collection::vec(trailing_piece(), 1..20),
    ) {
        let text = parts.concat();
        let doc = parse(&text);
        for block in doc.blocks() {
            for node in block.nodes() {
                let closes_at = |end: usize| node.inlines.iter().any(|e| matches!(e,
                    Inline::Emphasis { content, marker: EmphasisMarker::Underscore, .. }
                    | Inline::Strong { content, marker: EmphasisMarker::Underscore, .. }
                    if content.end == end));
                for inline in &node.inlines {
                    if let Inline::Tag { span, .. } | Inline::Priority { span, .. } = inline
                        && text[span.end..].starts_with('_')
                    {
                        prop_assert!(closes_at(span.end), "text = {:?} at {:?}", text, span);
                    }
                }
            }
        }
    }
}

fn unicode_inline_piece() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "*", "**", "***", "_", "__", "___", "a", "b", "é", "日本", "α", " ", "\u{00A0}",
        "\u{3000}", "(", ")", "—", "“", "”", "…", "¡", "「", "」", "！", "§", "\\*", "\\_", "`",
        "``", "[", "]", "](u)", "<a>",
    ])
}

proptest! {
    #![proptest_config(test_knobs::cases(500))]

    #[test]
    fn full_unicode_emphasis_matches_pulldown(
        parts in prop::collection::vec(unicode_inline_piece(), 1..25)
    ) {
        let text = format!("x {} y", parts.concat());
        let ours = our_emphasis_events(&parse(&text));
        let theirs = pulldown_emphasis_events(&text);
        prop_assert_eq!(ours, theirs, "text = {:?}", text);
    }

    #[test]
    fn incremental_reparse_agrees_with_full_parse_for_emphasis_edits(
        parts in prop::collection::vec(
            prop::sample::select(vec![
                "*", "**", "_", "__", "a", " ", "\n", "\n\n", "\\", "`", "$", "[", "](u)", "#tag",
            ]),
            1..25,
        ),
        insert in prop::sample::select(vec!["*", "**", "_", "__", "\\", "`", "$", " ", "\n", "a"]),
        pos_seed in any::<usize>(),
        del_seed in any::<usize>(),
    ) {
        let before = parts.concat();
        let doc = parse(&before);
        let boundaries: Vec<usize> = before.char_indices().map(|(i, _)| i).chain([before.len()]).collect();
        let start = boundaries[pos_seed % boundaries.len()];
        let rem = boundaries.iter().copied().filter(|&b| b >= start).collect::<Vec<_>>();
        let old_end = rem[del_seed % rem.len()];
        let mut after = String::with_capacity(before.len() + insert.len());
        after.push_str(&before[..start]);
        after.push_str(insert);
        after.push_str(&before[old_end..]);
        let edit = Edit {
            start,
            old_end,
            new_end: start + insert.len(),
        };
        let reparsed = reparse(&doc, &after, edit).expect("valid edit");
        let fresh = parse(&after);
        prop_assert_eq!(reparsed.document, fresh);
    }
}
