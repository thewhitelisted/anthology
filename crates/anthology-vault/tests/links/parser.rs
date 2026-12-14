use std::cell::Cell;

use anthology_parse::{BlockKind, Content, Document, Inline, LineSpan, Span, parse};
use anthology_vault::links::{
    Change, Dest, FilePath, LinkSpan, Note, Outcome, Skip, link_spans, locate, plan, rewrite_dest,
};
use proptest::prelude::*;

use super::cases::{Rng, random_notes, random_text, random_world, strings};
use super::session::{INSENSITIVE, World, files, mv, note};

const PIECES: &[&str] = &[
    "[l](a.md)",
    "[l](<a.md>)",
    "![l](<a.md#h> \"t\")",
    "[l](\na.md\n't')",
    "[![i](a.md)](<p/x.md>)",
    "[l](a.md#x>y)",
    "[",
    "](",
    "](a.md",
    ")",
    "(",
    "<",
    ">",
    "\\",
    "!",
    "$",
    "$$",
    "\n$$\n",
    "`",
    "``",
    "\n```\n",
    "<!X ",
    "<!--",
    "-->",
    "<?",
    "?>",
    "<![CDATA[",
    "]]>",
    "<div ",
    "\n<div>\n",
    "\n<a t='",
    "\"",
    "'",
    "<http:a",
    "<a@b.c>",
    "\u{A0}",
    "@due(",
    "@sched(2026-12-03) ",
    " !high ",
    " #tag",
    "# ",
    "\n# ",
    "\n===\n",
    "\n---\n",
    "---\ntags: a\n",
    "\n- [ ] ",
    "\n  - ",
    "\n1. ",
    "\n> ",
    "\n    ",
    "\n\t",
    "\n[l]: a.md\n",
    "\n",
    "\r\n",
    "\r",
    "\n\n",
    " ",
    "a",
    "5",
    "\u{e9}",
    "\u{2003}",
    "**",
    "_",
    "|",
];

fn soup() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(PIECES), 0..14).prop_map(|pieces| pieces.concat())
}

fn outer(span: LinkSpan) -> (usize, usize) {
    let bracket = usize::from(span.angle);
    (span.start - bracket, span.end + bracket)
}

fn sorted_spans(text: &str) -> Vec<LinkSpan> {
    let mut spans = link_spans(text);
    spans.sort();
    spans
}

fn closes_where_it_ends(raw: &str) -> bool {
    let mut rest = raw.chars().peekable();
    while let Some(c) = rest.next() {
        match c {
            '<' | '>' | '\n' => return false,
            '\\' => match rest.peek() {
                Some(next) if next.is_ascii_punctuation() => {
                    rest.next();
                }
                Some(_) => {}
                None => return false,
            },
            _ => {}
        }
    }
    true
}

fn check_spans(text: &str) -> Result<usize, String> {
    let spans = sorted_spans(text);
    let mut pos = 0;
    for span in &spans {
        let fail = |what: &str| Err(format!("{what}: {span:?} of {spans:?} in {text:?}"));
        if span.angle && span.start == 0 {
            return fail("no room for <");
        }
        let (start, end) = outer(*span);
        if start < pos || span.end < span.start || end > text.len() {
            return fail("overlaps or leaves the text");
        }
        let Some(raw) = text.get(span.start..span.end) else {
            return fail("splits a character");
        };
        let ok = if span.angle {
            text[start..].starts_with('<')
                && text[span.end..].starts_with('>')
                && closes_where_it_ends(raw)
        } else {
            !raw.contains('\n') && !raw.starts_with('<')
        };
        if !ok {
            return fail("does not read back");
        }
        pos = end;
    }
    Ok(spans.len())
}

#[test]
fn parser_spans_of_all_short_destinations_are_what_the_model_assumes() {
    let mut links = 0;
    for inner in strings(
        &["<", ">", "\\", "\n", "(", ")", "a", " ", "\"", "[", "]("],
        4,
    ) {
        let text = format!("x [l]({})", inner.concat());
        links += check_spans(&text).expect("the spans fit the text");
    }
    for text in strings(&["[", "](", "!", "<", ">", "\\", "\r\n", "a", ")", "> "], 5) {
        links += check_spans(&text.concat()).expect("the spans fit the text");
    }
    assert!(links > 3000, "{links}");
}

struct Written {
    spans: Vec<LinkSpan>,
    grown: Vec<isize>,
}

impl Written {
    fn new(spans: Vec<LinkSpan>, old: &[Dest], new: &[Dest]) -> Written {
        let len = |dest: &Dest| {
            let len = dest.raw.len() + 2 * usize::from(dest.angle);
            isize::try_from(len).expect("a short destination")
        };
        Written {
            grown: old.iter().zip(new).map(|(o, n)| len(n) - len(o)).collect(),
            spans,
        }
    }

    fn at(&self, pos: usize) -> usize {
        let mut shift = 0;
        for (span, grown) in self.spans.iter().zip(&self.grown) {
            let (start, end) = outer(*span);
            if pos <= start {
                break;
            }
            assert!(pos >= end, "{pos} is inside the destination {span:?}");
            shift += grown;
        }
        pos.checked_add_signed(shift)
            .expect("text before the first link does not move")
    }

    fn span(&self, span: Span) -> (usize, usize) {
        (self.at(span.start), self.at(span.end))
    }

    fn content(&self, content: &Content) -> String {
        let line = |line: &LineSpan| (self.span(line.span()), line.leftover);
        let lines: Vec<_> = content.lines.iter().map(line).collect();
        format!("{:?} {lines:?}", self.span(content.span))
    }

    fn inline(&self, inline: &Inline) -> String {
        match inline {
            Inline::Code { span, content } => {
                format!("code {:?} {}", self.span(*span), self.content(content))
            }
            Inline::Math {
                span,
                content,
                display,
            } => format!(
                "math {:?} {} {display}",
                self.span(*span),
                self.content(content)
            ),
            Inline::Link {
                span,
                image,
                label,
                target: _,
                angle: _,
                title,
            } => format!(
                "link {:?} {image} {:?} {:?}",
                self.span(*span),
                self.span(*label),
                title.map(|title| self.span(title))
            ),
            Inline::Autolink { span, target } => {
                format!("autolink {:?} {:?}", self.span(*span), self.span(*target))
            }
            Inline::EmailAutolink { span, address } => {
                format!("email {:?} {:?}", self.span(*span), self.span(*address))
            }
            Inline::Html { span } => format!("html {:?}", self.span(*span)),
            Inline::Tag {
                span,
                name,
                normalized,
            } => format!(
                "tag {:?} {:?} {normalized}",
                self.span(*span),
                self.span(*name)
            ),
            Inline::TaskToken { span, name, arg } => format!(
                "token {:?} {:?} {:?}",
                self.span(*span),
                self.span(*name),
                self.span(*arg)
            ),
            Inline::Priority { span, level } => {
                format!("priority {:?} {level:?}", self.span(*span))
            }
            Inline::Emphasis {
                span,
                content,
                marker,
            } => format!(
                "em({marker:?}) {:?} {:?}",
                self.span(*span),
                self.span(*content)
            ),
            Inline::Strong {
                span,
                content,
                marker,
            } => format!(
                "strong({marker:?}) {:?} {:?}",
                self.span(*span),
                self.span(*content)
            ),
        }
    }

    fn kind(&self, kind: &BlockKind) -> String {
        match kind {
            BlockKind::Frontmatter(fm) => format!(
                "frontmatter {:?} {:?} {:?}",
                self.span(fm.yaml),
                fm.tags,
                fm.aliases
            ),
            BlockKind::Heading { level, content } => {
                format!("heading {level} {}", self.content(content))
            }
            BlockKind::Paragraph => "paragraph".to_owned(),
            BlockKind::BlockQuote => "quote".to_owned(),
            BlockKind::List { ordered } => format!("list {ordered}"),
            BlockKind::ListItem(item) => format!(
                "item {} {:?} {:?}",
                item.depth,
                self.span(item.marker),
                item.task.map(|task| (task.state, self.span(task.checkbox)))
            ),
            BlockKind::FencedCode { info, content } => format!(
                "fence {:?} {}",
                info.map(|info| self.span(info)),
                self.content(content)
            ),
            BlockKind::IndentedCode { content } => format!("indented {}", self.content(content)),
            BlockKind::DisplayMath { content, closed } => {
                format!("display math {} {closed}", self.content(content))
            }
            BlockKind::ThematicBreak => "rule".to_owned(),
            BlockKind::Html => "html".to_owned(),
            BlockKind::LinkDefinitions => "definitions".to_owned(),
        }
    }

    fn outline(&self, document: &Document) -> Vec<String> {
        let mut out = vec![format!("len {}", self.at(document.len))];
        for block in document.blocks() {
            for node in block.nodes() {
                out.push(format!(
                    "{:?} {} {:?} {:?} {:?}",
                    self.span(node.span),
                    self.kind(&node.kind),
                    node.parent,
                    node.first_child,
                    node.next_sibling
                ));
                out.extend(node.inlines.iter().map(|inline| self.inline(inline)));
            }
        }
        for diagnostic in &document.diagnostics {
            out.push(format!(
                "! {:?} {}",
                self.span(diagnostic.span),
                diagnostic.message
            ));
        }
        out
    }
}

fn dests(text: &str, spans: &[LinkSpan]) -> Vec<Dest> {
    spans
        .iter()
        .map(|span| Dest {
            angle: span.angle,
            raw: text.as_bytes()[span.start..span.end].to_vec(),
        })
        .collect()
}

fn same_place(world: &World, a: &[u8], b: &[u8]) -> bool {
    let same_name = |(a, b): (&[u8], &[u8])| match (str::from_utf8(a), str::from_utf8(b)) {
        (Ok(a), Ok(b)) => world.volume.key(a) == world.volume.key(b),
        _ => a == b,
    };
    let names = |path| <[u8]>::split(path, |b| *b == b'/');
    names(a).count() == names(b).count() && names(a).zip(names(b)).all(same_name)
}

fn carried(world: &World, path: &[u8]) -> Vec<u8> {
    let key = |path: &str| world.volume.key(path);
    let spellings: Vec<&str> = world
        .before
        .iter()
        .flat_map(|path| {
            let path = path.as_str();
            path.match_indices('/').map(move |(end, _)| &path[..end])
        })
        .chain(world.folders.iter().map(|folder| folder.old.as_str()))
        .collect();
    let ends = (1..=path.len()).filter(|&end| end == path.len() || path[end] == b'/');
    for end in ends.rev() {
        let Ok(asked) = str::from_utf8(&path[..end]) else {
            continue;
        };
        let folder = spellings
            .iter()
            .find(|folder| **folder == asked)
            .or_else(|| {
                let same = spellings.iter().filter(|folder| key(folder) == key(asked));
                same.min_by_key(|folder| folder.split('/').collect::<Vec<_>>())
            });
        let renamed =
            folder.and_then(|folder| world.folders.iter().find(|m| m.old.as_str() == *folder));
        if let Some(renamed) = renamed {
            return [renamed.new.as_str().as_bytes(), &path[end..]].concat();
        }
    }
    path.to_vec()
}

fn aims_right(
    world: &World,
    change: &Change,
    src: &FilePath,
    old: &Dest,
    new: &Dest,
) -> Result<(), String> {
    let moved = change.new_path(src);
    let target = change.before().resolve(src, &old.raw);
    let followed = target.as_ref().and_then(|target| change.follow(target));
    let ok = match (&target, followed, locate(src, &old.raw)) {
        (_, None, None) => old == new,
        (_, Some(file), _) => change.after().resolve(&moved, &new.raw) == Some(file),
        (_, None, Some(_)) if moved == *src => old == new,
        (_, None, Some(place)) => {
            let was = target
                .as_ref()
                .map_or(place.path(), |target| target.as_str().as_bytes());
            let above = place.levels_above_vault();
            let expected = if above == 0 {
                carried(world, was)
            } else {
                was.to_vec()
            };
            locate(&moved, &new.raw).is_some_and(|now| {
                now.levels_above_vault() == above && same_place(world, now.path(), &expected)
            })
        }
    };
    if ok {
        Ok(())
    } else {
        Err(format!("{old:?} in {src} became {new:?} under {world:?}"))
    }
}

fn check_rewrite(world: &World, note: &Note) -> Result<Outcome, String> {
    let change = world.change();
    let outcome = plan(&link_spans, &change, note);
    if let Outcome::Rewritten(text) = &outcome {
        let spans = sorted_spans(&note.text);
        let old = dests(&note.text, &spans);
        let found = sorted_spans(text);
        let new = dests(text, &found);
        let expected: Vec<Dest> = old
            .iter()
            .map(|dest| rewrite_dest(&change, &note.path, dest))
            .collect();
        if new != expected {
            return Err(format!("{new:?} instead of {expected:?} in {text:?}"));
        }
        for (old, new) in old.iter().zip(&new) {
            aims_right(world, &change, &note.path, old, new)?;
        }
        let before = Written::new(spans, &old, &new).outline(&parse(&note.text));
        let after = Written::new(Vec::new(), &[], &[]).outline(&parse(text));
        if before != after {
            return Err(format!(
                "{:?} became {text:?}\n{before:#?}\n{after:#?}",
                note.text
            ));
        }
    }
    Ok(outcome)
}

const NEW_NAMES: &[&str] = &[
    "b.md",
    "p/b c.md",
    "x)y.md",
    "x(y.md",
    "q$z`k.md",
    "d--",
    "i\"j'.md",
    "x>y<z.md",
    "p notes.md",
    "!--x.md",
    "?x?",
    "div",
    "]](",
    "a\\",
    "\u{2003}.md",
    "www.a.md",
];

#[test]
fn pairs_of_surroundings_keep_their_parse() {
    let counts = [const { Cell::new(0_usize) }; 3];
    for (n, name) in NEW_NAMES.iter().enumerate() {
        let world = World::renames(
            INSENSITIVE,
            &files(&["a.md", "n.md"]),
            vec![mv("a.md", name)],
            Vec::new(),
        );
        for (b, before) in PIECES.iter().enumerate() {
            for after in PIECES.iter().skip((n + b) % 4).step_by(4) {
                for link in &PIECES[..4] {
                    let text = format!("{before}{link}{after}");
                    let outcome = check_rewrite(&world, &note("n.md", &text));
                    let counter = match outcome.expect("only destinations change") {
                        Outcome::Unchanged => &counts[0],
                        Outcome::Rewritten(_) => &counts[1],
                        Outcome::Skipped(_) => &counts[2],
                    };
                    counter.set(counter.get() + 1);
                }
            }
        }
    }
    let [unchanged, rewritten, skipped] = counts.map(Cell::into_inner);
    println!("{unchanged} unchanged, {rewritten} rewritten, {skipped} skipped");
    assert!(rewritten > 25_000 && skipped > 250);
}

proptest! {
    #![proptest_config(test_knobs::cases(4096))]

    #[test]
    fn parser_spans_are_what_the_model_assumes(text in soup()) {
        check_spans(&text).map_err(TestCaseError::fail)?;
    }

    #[test]
    fn a_rewrite_changes_only_destinations_in_the_parse(text in soup(), name in 0..NEW_NAMES.len()) {
        let world = World::renames(
            INSENSITIVE,
            &files(&["a.md", "p/n.md", "p/a.md"]),
            vec![mv("a.md", NEW_NAMES[name]), mv("p/n.md", "q/n.md")],
            Vec::new(),
        );
        for path in ["p/n.md", "a.md"] {
            check_rewrite(&world, &note(path, &text)).map_err(TestCaseError::fail)?;
        }
    }

    #[test]
    fn a_rewrite_in_a_random_vault_changes_only_destinations(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (present, world) = random_world(rng);
        for mut note in random_notes(rng, &present, &world) {
            note.text.push_str(&random_text(rng, &note.path, &present));
            check_spans(&note.text).map_err(TestCaseError::fail)?;
            check_rewrite(&world, &note).map_err(TestCaseError::fail)?;
        }
    }
}

#[test]
fn a_destination_that_would_start_an_html_block_is_not_written() {
    let world = World::renames(
        INSENSITIVE,
        &files(&["a.md", "n.md"]),
        vec![mv("a.md", "p notes.md")],
        Vec::new(),
    );
    assert_eq!(
        check_rewrite(&world, &note("n.md", "[l](\na.md)")),
        Ok(Outcome::Skipped(Skip::LinksWouldChange))
    );
}

#[test]
fn an_email_autolink_is_not_a_note_link_and_a_bare_destination_keeps_its_nbsp() {
    assert_eq!(link_spans("<a.md@b.cd> <h:a.md>"), Vec::new());
    let text = "[l](a\u{A0}b.md) <a@b.c>";
    assert_eq!(
        link_spans(text),
        vec![LinkSpan {
            start: 4,
            end: 4 + "a\u{A0}b.md".len(),
            angle: false,
        }]
    );
    assert_eq!(check_spans(text), Ok(1));
}
