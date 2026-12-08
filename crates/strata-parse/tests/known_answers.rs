use proptest::prelude::*;
use strata_parse::{BlockKind, BlockNode, Content, Inline, Span, parse};
use yaml_rust2::parser::{Event, Parser};

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

#[derive(Debug, Clone)]
enum Yaml {
    Word(String, Option<String>),
    List(Vec<Yaml>),
    Map(Vec<(&'static str, Yaml)>),
}

const WORDS: &[(&str, Option<&str>)] = &[
    ("a", Some("a")),
    ("2024", Some("2024")),
    ("g h", Some("g h")),
    ("cafe\u{301}", Some("cafe\u{301}")),
    ("caf\u{e9}", Some("caf\u{e9}")),
    ("'#b/c'", Some("#b/c")),
    ("\"null\"", Some("null")),
    ("null", None),
    ("~", None),
];
const PIECES: &[&str] = &[
    "",
    "#",
    "d",
    "#f",
    "e\u{301}t",
    "#\u{e9}t",
    "A\u{30a}",
    "\u{c5}",
    "\u{1112}\u{1161}\u{11ab}",
    "\u{d55c}",
];
const COMPOSED: &[(&str, &str)] = &[
    ("e\u{301}", "\u{e9}"),
    ("A\u{30a}", "\u{c5}"),
    ("\u{1112}\u{1161}\u{11ab}", "\u{d55c}"),
];
const SEPARATORS: &[(&str, &str)] = &[
    (",", ","),
    (", ", ", "),
    (" ", " "),
    ("\t", "\t"),
    ("\\t", "\t"),
    ("\\n", "\n"),
    ("\\r", "\r"),
    ("\u{a0}", "\u{a0}"),
    ("\u{3000}", "\u{3000}"),
];
const KEYS: &[&str] = &["tags", "tags", "aliases", "aliases", "other", "Tags"];

impl Yaml {
    fn written(&self) -> String {
        match self {
            Yaml::Word(text, _) => text.clone(),
            Yaml::List(items) => {
                let items: Vec<String> = items.iter().map(Yaml::written).collect();
                format!("[{}]", items.join(", "))
            }
            Yaml::Map(entries) => {
                let entries: Vec<String> = entries
                    .iter()
                    .map(|(key, value)| format!("{key}: {}", value.written()))
                    .collect();
                format!("{{{}}}", entries.join(", "))
            }
        }
    }

    fn words(&self) -> Vec<&str> {
        match self {
            Yaml::Word(_, text) => text.as_deref().into_iter().collect(),
            Yaml::List(items) => items
                .iter()
                .filter_map(|item| match item {
                    Yaml::Word(_, text) => text.as_deref(),
                    _ => None,
                })
                .collect(),
            Yaml::Map(_) => Vec::new(),
        }
    }

    fn tags(&self) -> Vec<String> {
        let words = match self {
            Yaml::Word(..) => self
                .words()
                .iter()
                .flat_map(|text| text.split([',', ' ', '\t', '\n', '\r', '\u{a0}', '\u{3000}']))
                .filter(|piece| !piece.is_empty())
                .collect(),
            _ => self.words(),
        };
        words
            .into_iter()
            .map(|tag| tag.strip_prefix('#').unwrap_or(tag))
            .filter(|tag| !tag.is_empty())
            .map(|tag| {
                COMPOSED
                    .iter()
                    .fold(tag.to_owned(), |tag, (from, to)| tag.replace(from, to))
            })
            .collect()
    }
}

fn yaml() -> impl Strategy<Value = Yaml> {
    let piece = (
        prop::sample::select(PIECES),
        prop::sample::select(SEPARATORS),
    );
    let word = prop_oneof![
        prop::sample::select(WORDS)
            .prop_map(|(text, value)| Yaml::Word(text.to_owned(), value.map(str::to_owned))),
        prop::collection::vec(piece, 1..5).prop_map(|pieces| {
            let (mut text, mut value) = (String::new(), String::new());
            for (piece, (written, read)) in pieces {
                text += &format!("{piece}{written}");
                value += &format!("{piece}{read}");
            }
            Yaml::Word(format!("\"{text}\""), Some(value))
        }),
    ];
    word.prop_recursive(3, 12, 4, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..4).prop_map(Yaml::List),
            prop::collection::btree_map(prop::sample::select(KEYS), inner, 0..4)
                .prop_map(|entries| Yaml::Map(entries.into_iter().collect())),
        ]
    })
}

#[derive(Debug, Clone)]
enum YamlRoot {
    Entries(Vec<(&'static str, Yaml)>),
    Items(Vec<Yaml>),
    Flow(Yaml),
}

fn yaml_root() -> impl Strategy<Value = YamlRoot> {
    prop_oneof![
        2 => prop::collection::vec((prop::sample::select(KEYS), yaml()), 1..5).prop_map(YamlRoot::Entries),
        1 => prop::collection::vec(yaml(), 1..4).prop_map(YamlRoot::Items),
        1 => yaml().prop_map(YamlRoot::Flow),
    ]
}

proptest! {
    #![proptest_config(fixed_seed::cases(1000))]

    #[test]
    fn tags_and_aliases_come_only_from_the_outermost_mapping(root in yaml_root()) {
        let (written, entries) = match &root {
            YamlRoot::Entries(entries) => (
                entries.iter().map(|(key, value)| format!("{key}: {}\n", value.written())).collect(),
                entries.clone(),
            ),
            YamlRoot::Items(items) => (
                items.iter().map(|item| format!("- {}\n", item.written())).collect::<String>(),
                Vec::new(),
            ),
            YamlRoot::Flow(Yaml::Map(entries)) => (Yaml::Map(entries.clone()).written() + "\n", entries.clone()),
            YamlRoot::Flow(value) => (value.written() + "\n", Vec::new()),
        };
        let last = |name: &str| entries.iter().rev().find(|(key, _)| *key == name).map(|(_, value)| value);
        let text = format!("---\n{written}---\n# t\n");
        let doc = parse(&text);
        prop_assert_eq!(&doc.diagnostics, &vec![], "{}", text);
        let first = doc.block(0).expect("the frontmatter block");
        let BlockKind::Frontmatter(found) = first.kind() else {
            return Err(TestCaseError::fail(format!("no frontmatter in {text:?}")));
        };
        prop_assert_eq!(&found.tags, &last("tags").map(Yaml::tags).unwrap_or_default(), "{}", text);
        let aliases = last("aliases").map(Yaml::words).unwrap_or_default();
        prop_assert_eq!(&found.aliases, &aliases, "{}", text);
    }

    #[test]
    fn a_yaml_error_is_reported_at_its_place_in_the_document(
        before in prop::collection::vec(prop::sample::select(&["a: 1", "# caf\u{e9} \u{1f44d}", "", "caf\u{e9}: \u{65e5}\u{672c}"][..]), 0..5),
        lead in prop::sample::select(&["", "\u{e9}", "\u{1f44d}x"][..]),
        wrong in prop::sample::select(&["k: b: c", "k: \"x\" y", "k: 'x' y", "k: ]", "k: [", "k: \"x"][..]),
        after in prop::collection::vec(prop::sample::select(&["b: 2", ""][..]), 0..3),
        crlf in any::<bool>(),
    ) {
        let end = if crlf { "\r\n" } else { "\n" };
        let mut lines: Vec<String> = before.iter().map(|line| (*line).to_owned()).collect();
        lines.push(format!("{lead}{wrong}"));
        lines.extend(after.iter().map(|line| (*line).to_owned()));
        let yaml: String = lines.iter().map(|line| format!("{line}{end}")).collect();
        let text = format!("---{end}{yaml}---{end}");

        let mut parser = Parser::new_from_str(&yaml);
        let error = loop {
            match parser.next_token() {
                Ok((Event::StreamEnd, _)) => return Err(TestCaseError::fail(format!("valid YAML: {yaml:?}"))),
                Ok(_) => {}
                Err(error) => break error,
            }
        };
        let mut document: Vec<&str> = text.split(end).collect();
        document.truncate(lines.len() + 2);
        let line = error.marker().line().min(lines.len() + 1);
        let column = document[line].chars().count().min(error.marker().col());
        let column = if line == lines.len() + 1 { 0 } else { column };
        let byte = document[..line].iter().map(|l| l.len() + end.len()).sum::<usize>()
            + document[line].chars().take(column).map(char::len_utf8).sum::<usize>();
        let expected = format!(
            "invalid YAML frontmatter: {} at byte {byte} line {} column {}",
            error.info(), line + 1, column + 1
        );
        let messages: Vec<String> = parse(&text).diagnostics.into_iter().map(|d| d.message).collect();
        prop_assert_eq!(messages, vec![expected], "{:?}", text);
    }

    #[test]
    fn a_tag_is_every_letter_mark_and_decimal_digit_after_the_hash_and_holds_a_letter(
        parts in prop::collection::vec(prop_oneof![
            5 => prop::sample::select(IN_TAGS),
            1 => prop::sample::select(NOT_IN_TAGS).prop_map(|text| (text, "", false)),
        ], 0..8),
    ) {
        let name: Vec<&(&str, &str, bool)> =
            parts.iter().take_while(|(_, normalized, _)| !normalized.is_empty()).collect();
        let text = format!("x #{}", parts.iter().map(|(written, ..)| *written).collect::<String>());
        let written: String = name.iter().map(|(written, ..)| *written).collect();
        let expected = name.iter().any(|(_, _, letter)| *letter).then(|| {
            let normalized: String = name.iter().map(|(_, normalized, _)| *normalized).collect();
            (written, normalized)
        });
        let doc = parse(&text);
        let found = doc.block(0).expect("a paragraph").inlines().iter().find_map(|inline| match inline {
            Inline::Tag { span, name, normalized } if span.start == 2 => {
                Some((name.slice(&text).expect("in the text").to_owned(), normalized.clone()))
            }
            _ => None,
        });
        prop_assert_eq!(found, expected, "{:?}", text);
    }

    #[test]
    fn a_link_label_holds_the_same_inlines_as_the_label_text_on_its_own(
        parts in prop::collection::vec(prop::sample::select(&[
            "word", "#tag", "#e\u{301}", "`code`", "$x$", "$$y$$", "<b>", "<https://x.y>",
            "![i](v)", "![#j `k`](<v w> 't')", "\\]", "[l]", "@due(x)", "!high",
        ][..]), 1..6),
        image in any::<bool>(),
        line in prop::sample::select(&["", "# ", "- [ ] "][..]),
    ) {
        let label = format!("w {}", parts.join(" "));
        let open = if image { "![" } else { "[" };
        let linked = format!("{line}{open}{label}](u)");
        let alone = format!("{line}{}{label}", "x".repeat(open.len()));
        let inlines = |text: &str| -> Vec<Inline> {
            parse(text).blocks().iter().flat_map(|b| b.nodes()).flat_map(|node| node.inlines.clone()).collect()
        };
        let target = alone.len() + 2;
        let mut expected = vec![Inline::Link {
            span: Span::new(line.len(), linked.len()),
            image,
            label: Span::new(line.len() + open.len(), alone.len()),
            target: Span::new(target, target + 1),
            angle: false,
            title: None,
        }];
        expected.extend(inlines(&alone));
        prop_assert_eq!(inlines(&linked), expected, "{:?}", linked);
    }
}

const IN_TAGS: &[(&str, &str, bool)] = &[
    ("a", "a", true),
    ("Z", "Z", true),
    ("\u{df}", "\u{df}", true),
    ("\u{65e5}", "\u{65e5}", true),
    ("e\u{301}", "\u{e9}", true),
    ("\u{e9}", "\u{e9}", true),
    ("\u{20dd}", "\u{20dd}", false),
    ("7", "7", false),
    ("\u{663}", "\u{663}", false),
    ("_", "_", false),
    ("-", "-", false),
    ("/", "/", false),
];
const NOT_IN_TAGS: &[&str] = &[
    "\u{b2}",
    "\u{bd}",
    "\u{2167}",
    "\u{2460}",
    "\u{20ac}",
    "\u{1f600}",
    ".",
    " ",
    "#",
];

#[derive(Debug, Clone, Copy)]
enum Layer {
    Quote,
    Bullet(usize),
}

#[derive(Debug, Clone, Copy)]
enum Leaf {
    Fence(usize),
    Math,
    Indented(&'static str),
}

const BODIES: &[&str] = &[
    "x", "", " ", "\t", "\tx", " \tx", "  \t y", "\t\tz", "    w", "> q", "- i", "# h", " x\t",
    "\t ",
];

fn layer() -> impl Strategy<Value = Layer> {
    prop_oneof![Just(Layer::Quote), (2usize..=5).prop_map(Layer::Bullet)]
}

fn leaf() -> impl Strategy<Value = Leaf> {
    prop_oneof![
        (0usize..=3).prop_map(Leaf::Fence),
        Just(Leaf::Math),
        prop::sample::select(&["    ", "\t\t", "  \t\t"][..]).prop_map(Leaf::Indented),
    ]
}

fn expanded(text: &str, mut column: usize) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        let width = if ch == '\t' { 4 - column % 4 } else { 1 };
        match ch {
            '\t' => out.push_str(&" ".repeat(width)),
            _ => out.push(ch),
        }
        column += width;
    }
    out
}

fn first_prefix(layers: &[Layer]) -> String {
    let parts = layers.iter().map(|layer| match layer {
        Layer::Quote => "> ".to_owned(),
        Layer::Bullet(width) => format!("-{}", " ".repeat(width - 1)),
    });
    parts.collect()
}

fn later_prefix(layers: &[Layer], body: &str, tight: bool) -> (String, usize) {
    let mut out = String::new();
    for (depth, layer) in layers.iter().enumerate() {
        let innermost = depth + 1 == layers.len();
        match layer {
            Layer::Quote => {
                out.push('>');
                if !(innermost && tight && body.starts_with([' ', '\t'])) {
                    out.push(' ');
                }
            }
            Layer::Bullet(width) => {
                let column = out.len();
                let covered = body.starts_with('\t') && 4 - column % 4 >= *width;
                if !(innermost && tight && covered) {
                    out.push_str(&" ".repeat(*width));
                }
            }
        }
    }
    let columns = layers.iter().map(|layer| match layer {
        Layer::Quote => 2,
        Layer::Bullet(width) => *width,
    });
    (out, columns.sum())
}

fn leaf_content(node: &BlockNode) -> Option<&Content> {
    match &node.kind {
        BlockKind::FencedCode { content, .. }
        | BlockKind::IndentedCode { content }
        | BlockKind::DisplayMath { content, .. } => Some(content),
        _ => None,
    }
}

proptest! {
    #![proptest_config(fixed_seed::cases(2000))]

    #[test]
    fn block_content_is_each_source_line_without_exactly_the_columns_of_its_containers(
        layers in prop::collection::vec(layer(), 0..4),
        leaf in leaf(),
        bodies in prop::collection::vec((prop::sample::select(BODIES), any::<bool>()), 0..6),
        crlf in any::<bool>(),
    ) {
        let end = if crlf { "\r\n" } else { "\n" };
        let later = |text: &str| format!("{}{text}{end}", later_prefix(&layers, "", false).0);
        let (open, close, inner, extra) = match leaf {
            Leaf::Fence(indent) => (Some(format!("{}```", " ".repeat(indent))), Some("```"), bodies, indent),
            Leaf::Math => (Some("$$".to_owned()), Some("$$"), bodies, 0),
            Leaf::Indented(_) => (None, None, [vec![("x", false)], bodies, vec![("z", false)]].concat(), 4),
        };
        let mut text = format!("{}p{end}{}", first_prefix(&layers), later(""));
        text += &open.map(|open| later(&open)).unwrap_or_default();
        let mut expected = Vec::new();
        for (body, tight) in &inner {
            let body = match leaf {
                Leaf::Indented(lead) => format!("{lead}{body}"),
                _ => (*body).to_owned(),
            };
            let tight = *tight && !matches!(leaf, Leaf::Indented("    "));
            let (prefix, columns) = later_prefix(&layers, &body, tight);
            let line = format!("{prefix}{body}");
            text += &format!("{line}{end}");
            let all = expanded(&line, 0);
            let own = all.get(columns..).unwrap_or_default();
            let spaces = own.len() - own.trim_start_matches(' ').len();
            let skip = columns + extra.min(spaces);
            expected.push((all.get(skip..).unwrap_or_default().to_owned(), skip, line));
        }
        text += &close.map(later).unwrap_or_default();

        let doc = parse(&text);
        let blocks = doc.blocks();
        let found: Vec<&Content> = blocks.iter().flat_map(|b| b.nodes()).filter_map(leaf_content).collect();
        prop_assert_eq!(found.len(), 1, "{:?}", text);
        let mut lines = found[0].lines.clone();
        if let Leaf::Math = leaf {
            prop_assert!(lines.len() >= 2, "{:?}", text);
            lines.pop();
            lines.remove(0);
        }
        prop_assert_eq!(lines.len(), expected.len(), "{:?} gave {:?}", text, lines);
        for (line, (content, skip, source)) in lines.iter().zip(&expected) {
            let slice = line.slice(&text).expect("in the text");
            let leftover = usize::from(line.leftover);
            let shown = " ".repeat(leftover) + &expanded(slice, skip + leftover);
            prop_assert_eq!(&shown, content, "{:?} of {:?}", line, text);
            prop_assert!(source.ends_with(slice), "{:?} of {:?}", line, text);
            prop_assert!(leftover == 0 || source[..source.len() - slice.len()].ends_with('\t'), "{:?} of {:?}", line, text);
        }
    }

    #[test]
    fn inline_content_over_several_lines_holds_none_of_its_containers(
        layers in prop::collection::vec(layer(), 0..4),
        words in prop::collection::vec(prop::sample::select(&["x", "y z", "w1"][..]), 1..5),
        around in prop::sample::select(&["`", "``", "$", "$$"][..]),
        crlf in any::<bool>(),
    ) {
        let end = if crlf { "\r\n" } else { "\n" };
        let mut text = format!("{}a {around}{}", first_prefix(&layers), words[0]);
        for word in &words[1..] {
            text += &format!("{end}{}{word}", later_prefix(&layers, "", false).0);
        }
        text += &format!("{around} b{end}");
        let doc = parse(&text);
        let blocks = doc.blocks();
        let inlines: Vec<&Inline> = blocks.iter().flat_map(|b| b.nodes()).flat_map(|node| &node.inlines).collect();
        let [Inline::Code { content, .. } | Inline::Math { content, .. }] = inlines.as_slice() else {
            return Err(TestCaseError::fail(format!("{inlines:?} in {text:?}")));
        };
        let lines: Vec<&str> = content.lines.iter().map(|line| line.slice(&text).expect("in the text")).collect();
        prop_assert_eq!(lines, words, "{:?}", text);
    }
}
