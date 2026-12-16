use anthology_app::list_editing::{Lines, ParsedReader};
use anthology_app::task_line::{Block, Kind, convert_at, toggle};
use anthology_app::{CommandRegistry, EditorState};
use anthology_vim::{CommandName, Invocation};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

const QUOTES: &[&str] = &["", "", "", "> ", "> > ", ">", ">   "];
const INDENTS: &[&str] = &["", "", "\t", "\t\t", "  ", "    ", "      ", "        "];
const MARKERS: &[&str] = &[
    "", "", "- ", "* ", "+ ", "- [ ] ", "- [x] ", "-", "1. ", "- - ", "-\t",
];
const BODIES: &[&str] = &[
    "a", "a", "Milk", "", "===", "---", "-", "<span x>", "<div>", "# h", "```", "$$", "[x]: u",
    "> a", "[x] a",
];
const ATOMS: &[&str] = &[
    "---",
    "title: x",
    "",
    "  ===",
    "  - ",
    "- ",
    "===",
    "-",
    "--",
    "> ",
    "foo",
    "\tMilk",
    "    Eggs",
    "  Milk",
    "- [ ] ",
    "<!-- x -->",
    "> - ",
    "  *",
];

fn random_line(rng: &mut Rng) -> Vec<u8> {
    if rng.below(3) == 0 {
        return rng.pick(ATOMS).as_bytes().to_vec();
    }
    format!(
        "{}{}{}{}",
        rng.pick(QUOTES),
        rng.pick(INDENTS),
        rng.pick(MARKERS),
        rng.pick(BODIES)
    )
    .into_bytes()
}

fn documents() -> Vec<Vec<Vec<u8>>> {
    let mut docs = Vec::new();
    for a in ATOMS {
        for b in ATOMS {
            docs.push(vec![a.as_bytes().to_vec(), b.as_bytes().to_vec()]);
        }
    }
    let mut rng = Rng(test_knobs::generator_seed(0x9a75_e5ed));
    for _ in 0..test_knobs::scaled(4_000) {
        let count = 2 + rng.below(4);
        docs.push((0..count).map(|_| random_line(&mut rng)).collect());
    }
    docs
}

fn read(doc: &[Vec<u8>]) -> Vec<anthology_app::task_line::Line> {
    Lines::joined_by(doc.to_vec(), b"\n").read(doc)
}

fn reader(doc: &[Vec<u8>]) -> ParsedReader {
    ParsedReader::new(Lines::joined_by(doc.to_vec(), b"\n"))
}

fn with_line(doc: &[Vec<u8>], i: usize, text: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = doc.to_vec();
    out[i] = text;
    out
}

fn turn(done: &[Vec<u8>], rest: &[Vec<u8>], i: usize) -> Vec<Vec<u8>> {
    [&done[..i], &rest[i..]].concat()
}

fn quote_or_ws(b: u8) -> bool {
    b == b' ' || b == b'\t' || b == b'>'
}

fn setext_like(text: &[u8]) -> bool {
    let rest: Vec<u8> = text
        .iter()
        .copied()
        .skip_while(|&b| quote_or_ws(b))
        .collect();
    match rest.split_first() {
        None => false,
        Some((&h, tail)) => {
            (h == b'=' || h == b'-')
                && tail
                    .iter()
                    .skip_while(|&&b| b == h)
                    .all(|&b| b == b' ' || b == b'\t')
        }
    }
}

fn blank_after_quote(text: &[u8]) -> bool {
    text.iter().all(|&b| quote_or_ws(b))
}

fn below_setext(doc: &[Vec<u8>], r: &[Vec<u8>], i: usize) -> bool {
    (i + 1..doc.len()).any(|j| {
        setext_like(&doc[j])
            && (i..=j).all(|m| !blank_after_quote(&doc[m]))
            && (i + 1..=j).any(|m| r[m] != doc[m])
    })
}

#[test]
fn an_item_verdict_on_prose_depends_only_on_the_lines_up_to_it() {
    let mut rng = Rng(test_knobs::generator_seed(0x100c_5a9e));
    let mut compared = 0;
    let mut items = 0;
    for doc in documents() {
        let readings = read(&doc);
        for i in 0..doc.len() {
            for _ in 0..3 {
                let tail = rng.below(3);
                let mut other = doc[..=i].to_vec();
                other.extend((0..tail).map(|_| random_line(&mut rng)));
                let others = read(&other);
                if readings[i].block == Block::Prose && others[i].block == Block::Prose {
                    assert_eq!(
                        readings[i].parsed_item, others[i].parsed_item,
                        "{doc:?} and {other:?} at line {i}"
                    );
                    compared += 1;
                    items += usize::from(readings[i].parsed_item);
                }
            }
        }
    }
    assert!(
        compared > 10_000 && items > 2_000,
        "{compared} compared, {items} items"
    );
}

#[test]
fn an_accepted_conversion_keeps_every_reading_above_it() {
    let mut accepted = 0;
    for doc in documents() {
        let readings = read(&doc);
        let mut reader = reader(&doc);
        for kind in [Kind::Task, Kind::Bullet] {
            for j in 0..doc.len() {
                if let Some(converted) = convert_at(&mut reader, kind, &doc, j) {
                    let after = read(&with_line(&doc, j, converted));
                    assert_eq!(after[..j], readings[..j], "{kind:?} {doc:?} line {j}");
                    accepted += 1;
                }
            }
        }
    }
    assert!(accepted > 4_000, "{accepted} accepted");
}

#[test]
fn a_skipped_line_converts_again_only_below_a_setext_like_line() {
    let mut skipped = 0;
    let mut again = 0;
    for doc in documents() {
        let mut reader = reader(&doc);
        for kind in [Kind::Task, Kind::Bullet] {
            for lo in 0..doc.len() {
                for hi in lo..doc.len() {
                    if !(lo..=hi).any(|i| convert_at(&mut reader, kind, &doc, i).is_some()) {
                        continue;
                    }
                    let r = toggle(&mut reader, kind, &doc, lo, hi, (0, 0)).texts;
                    for i in (lo..=hi).filter(|&i| r[i] == doc[i]) {
                        skipped += 1;
                        let on_result = convert_at(&mut reader, kind, &r, i);
                        let on_turn = convert_at(&mut reader, kind, &turn(&r, &doc, i), i);
                        if on_result != on_turn {
                            again += 1;
                            assert!(
                                below_setext(&doc, &r, i),
                                "{kind:?} {doc:?} {lo}..={hi} line {i} -> {r:?}"
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(
        skipped > 5_000 && again > 20,
        "{skipped} skipped, {again} set again"
    );
}

fn press(registry: &CommandRegistry, state: &mut EditorState, name: &str) -> bool {
    let invocation = Invocation {
        name: CommandName::new(name).expect("command name"),
        count: None,
    };
    registry.execute(&invocation, state).mutated
}

fn select(state: &mut EditorState, lo: usize, hi: usize, caret_end: bool) {
    let content = state.content().expect("editable");
    let start = content.line_content_range(lo).expect("line").start;
    let end = content.line_content_range(hi).expect("line").end;
    if caret_end {
        state.set_selection(start, end);
    } else {
        state.set_selection(end, start);
    }
}

#[test]
fn a_press_depends_only_on_the_text_and_the_selection() {
    let mut rng = Rng(test_knobs::generator_seed(0x57a7_e1e5));
    let registry = CommandRegistry::new();
    let names = ["task.toggle_line", "task.toggle_bullet"];
    let mut changed = 0;
    for doc in documents() {
        let text = String::from_utf8(doc.join(&b'\n')).expect("utf-8");
        let mut state = EditorState::from_text(&text);
        let count = doc.len();
        for _ in 0..3 {
            let name = names[rng.below(2)];
            let lo = rng.below(count);
            let hi = lo + rng.below(count - lo);
            let caret_end = rng.below(2) == 0;
            let mut fresh = EditorState::from_text(state.text());
            select(&mut state, lo, hi, caret_end);
            select(&mut fresh, lo, hi, caret_end);
            let mutated = press(&registry, &mut state, name);
            assert_eq!(mutated, press(&CommandRegistry::new(), &mut fresh, name));
            assert_eq!(
                (state.text(), state.selection().head),
                (fresh.text(), fresh.selection().head),
                "{name} {lo}..={hi} on {text:?}"
            );
            changed += usize::from(mutated);
        }
    }
    assert!(changed > 2_000, "{changed} changed");
}
