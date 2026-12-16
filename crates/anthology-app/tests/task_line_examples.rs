use anthology_app::list_editing::{Lines, ParsedReader};
use anthology_app::task_line::{
    Block, Continued, Kind, Line, Reader, Toggled, continue_line, list_kind, toggle,
};

#[derive(Clone)]
struct TestLine {
    line: Line,
    converts: bool,
}

struct StaticReader(Vec<TestLine>);

impl Reader for StaticReader {
    fn read(&mut self, doc: &[Vec<u8>], line: usize) -> Line {
        let fixed = &self.0[line];
        let mut read = fixed.line.clone();
        if doc[line] != fixed.line.text {
            read.parsed_item = fixed.converts;
        }
        read
    }
}

fn b(s: &str) -> Vec<u8> {
    s.as_bytes().to_vec()
}

fn looks_listed(text: &[u8]) -> bool {
    list_kind(&Line {
        text: text.to_vec(),
        block: Block::Prose,
        quote_len: 0,
        quote_outer_len: 0,
        parent_indent: None,
        parsed_item: true,
    })
    .is_some()
}

fn test_line(
    text: Vec<u8>,
    quote_len: usize,
    quote_outer_len: usize,
    parsed_item: bool,
) -> TestLine {
    TestLine {
        line: Line {
            text,
            block: Block::Prose,
            quote_len,
            quote_outer_len,
            parent_indent: None,
            parsed_item,
        },
        converts: true,
    }
}

fn prose(t: Vec<u8>) -> TestLine {
    let listed = looks_listed(&t);
    test_line(t, 0, 0, listed)
}

fn unparsed(t: &str) -> TestLine {
    test_line(b(t), 0, 0, false)
}

fn quoted(q: &str, t: &str) -> TestLine {
    test_line(
        b(&format!("{q}{t}")),
        q.len(),
        0,
        looks_listed(t.as_bytes()),
    )
}

fn quoted_in(outer: &str, inner: &str, t: &str) -> TestLine {
    test_line(
        b(&format!("{outer}{inner}{t}")),
        outer.len() + inner.len(),
        outer.len(),
        looks_listed(t.as_bytes()),
    )
}

fn nested(t: &str, parent: &str) -> TestLine {
    let mut l = prose(b(t));
    l.line.parent_indent = Some(b(parent));
    l
}

fn nested_in(q: &str, t: &str, parent: &str) -> TestLine {
    let mut l = quoted(q, t);
    l.line.parent_indent = Some(b(parent));
    l
}

fn unparsed_in(q: &str, t: &str) -> TestLine {
    with_item(quoted(q, t), false)
}

fn unconverted(t: &str) -> TestLine {
    TestLine {
        converts: false,
        ..unparsed(t)
    }
}

fn with_item(mut l: TestLine, parsed_item: bool) -> TestLine {
    l.line.parsed_item = parsed_item;
    l
}

fn with_block(mut l: TestLine, block: Block) -> TestLine {
    l.line.block = block;
    l
}

fn blocked(text: Vec<u8>, block: Block) -> TestLine {
    with_block(test_line(text, 0, 0, false), block)
}

fn lazy_star() -> Vec<TestLine> {
    vec![unparsed("foo"), unparsed("* ")]
}

fn lazy_dash() -> Vec<TestLine> {
    vec![unparsed("foo"), unparsed("    - bar")]
}

fn synth_unconvertible_split_task() -> Vec<TestLine> {
    vec![unparsed("+ "), unconverted("  [x] a")]
}

fn synth_unconvertible_plain() -> Vec<TestLine> {
    vec![unparsed("foo"), unconverted("    bar")]
}

fn toggle_lines(
    kind: Kind,
    lines: Vec<TestLine>,
    lo: usize,
    hi: usize,
    caret: (usize, usize),
) -> Toggled {
    let doc: Vec<Vec<u8>> = lines.iter().map(|l| l.line.text.clone()).collect();
    toggle(&mut StaticReader(lines), kind, &doc, lo, hi, caret)
}

fn press_line(kind: Kind, line: TestLine) -> Vec<u8> {
    toggle_lines(kind, vec![line], 0, 0, (0, 0)).texts.remove(0)
}

fn press_once(kind: Kind, text: Vec<u8>) -> Vec<u8> {
    press_line(kind, prose(text))
}

fn continue_with(line: TestLine, caret: usize) -> Continued {
    continue_line(&line.line, caret)
}

fn doc_of(lines: &[&str]) -> Vec<Vec<u8>> {
    lines.iter().map(|l| b(l)).collect()
}

fn toggle_doc(
    kind: Kind,
    doc: Vec<Vec<u8>>,
    lo: usize,
    hi: usize,
    caret: (usize, usize),
) -> Toggled {
    let mut reader = ParsedReader::new(Lines::joined_by(doc.clone(), b"\n"));
    toggle(&mut reader, kind, &doc, lo, hi, caret)
}

fn press_doc(kind: Kind, lines: Vec<&str>, lo: usize, hi: usize) -> Vec<Vec<u8>> {
    toggle_doc(kind, doc_of(&lines), lo, hi, (0, 0)).texts
}

fn press_twice(kind: Kind, lines: Vec<&str>, lo: usize, hi: usize) -> Vec<Vec<u8>> {
    let once = press_doc(kind, lines, lo, hi);
    toggle_doc(kind, once, lo, hi, (0, 0)).texts
}

fn columns_from(col: usize, bytes: &[u8]) -> usize {
    bytes.iter().fold(col, |col, &b| {
        if b == b'\t' {
            col + (4 - col % 4)
        } else {
            col + 1
        }
    })
}

fn well_formed(l: TestLine) -> bool {
    let line = &l.line;
    let quote_ok = !line.text.contains(&b'\r')
        && line.quote_len <= line.text.len()
        && if line.quote_len == 0 {
            line.quote_outer_len == 0
        } else {
            line.quote_outer_len < line.quote_len
        };
    let quote = &line.text[..line.quote_len.min(line.text.len())];
    let content = &line.text[quote.len()..];
    let indent = &content[..content
        .iter()
        .take_while(|&&b| b == b' ' || b == b'\t')
        .count()];
    let q = columns_from(0, quote);
    quote_ok
        && line
            .parent_indent
            .as_ref()
            .is_none_or(|parent| columns_from(q, parent) < columns_from(q, indent))
}

#[test]
fn documented_examples() {
    assert_eq!(press_once(Kind::Task, b("foo")), b("- [ ] foo"));
    assert_eq!(press_once(Kind::Task, b("- foo")), b("- [ ] foo"));
    assert_eq!(press_once(Kind::Task, b("- [ ] foo")), b("foo"));
    assert_eq!(press_once(Kind::Task, b("- [X] foo")), b("foo"));
    assert_eq!(press_once(Kind::Bullet, b("foo")), b("- foo"));
    assert_eq!(press_once(Kind::Bullet, b("- [x] foo")), b("- foo"));
    assert_eq!(press_once(Kind::Bullet, b("- foo")), b("foo"));
    assert_eq!(press_once(Kind::Task, b("  * foo")), b("  * [ ] foo"));
    assert_eq!(press_once(Kind::Task, b("    + [x] foo")), b("    foo"));
    assert_eq!(press_once(Kind::Bullet, b("\t+ [-] foo")), b("\t+ foo"));
    assert_eq!(press_once(Kind::Bullet, b("  * foo")), b("  foo"));
    assert_eq!(press_once(Kind::Task, b("-")), b("- [ ] "));
    assert_eq!(press_once(Kind::Task, b("1. foo")), b("1. foo"));
    assert_eq!(press_once(Kind::Task, b("   ")), b("   "));
    assert_eq!(press_once(Kind::Bullet, b("- 1. foo")), b("1. foo"));
    assert_eq!(press_once(Kind::Bullet, b("- - foo")), b("- foo"));
    assert_eq!(press_once(Kind::Task, b("-   foo")), b("- [ ] foo"));
    assert_eq!(press_once(Kind::Bullet, b("*  [x]  foo")), b("* foo"));
    assert_eq!(press_once(Kind::Task, b("-\tfoo")), b("- [ ] foo"));
    assert_eq!(press_once(Kind::Bullet, b("[ ] foo")), b("- [ ] foo"));
    assert_eq!(
        press_line(Kind::Task, quoted("> ", "foo")),
        b("> - [ ] foo")
    );
    assert_eq!(
        press_line(Kind::Task, quoted("> ", "- [ ] foo")),
        b("> foo")
    );
    assert_eq!(
        press_line(Kind::Bullet, quoted("> > ", "foo")),
        b("> > - foo")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("# foo"), Block::Heading)),
        b("# foo")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("- - -"), Block::Rule)),
        b("- - -")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("    foo"), Block::Verbatim)),
        b("    foo")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("title: x"), Block::Verbatim)),
        b("title: x")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("title: x"), Block::Verbatim)),
        b("title: x")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("<div>"), Block::Verbatim)),
        b("<div>")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("<div>"), Block::Verbatim)),
        b("<div>")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("$$"), Block::Verbatim)),
        b("$$")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("$$"), Block::Verbatim)),
        b("$$")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("x^2 + y^2"), Block::Verbatim)),
        b("x^2 + y^2")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("x^2 + y^2"), Block::Verbatim)),
        b("x^2 + y^2")
    );
    assert_eq!(
        press_line(Kind::Task, blocked(b("[x]: url"), Block::Verbatim)),
        b("[x]: url")
    );
    assert_eq!(
        press_line(Kind::Bullet, blocked(b("[x]: url"), Block::Verbatim)),
        b("[x]: url")
    );
}

#[test]
fn disagreement_examples() {
    assert_eq!(
        toggle_lines(Kind::Task, lazy_star(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("* ")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, lazy_star(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("* ")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Task, lazy_star(), 0, 1, (0, 0)).texts,
        vec![b("- [ ] foo"), b("* ")]
    );
    assert_eq!(
        toggle_lines(Kind::Task, lazy_dash(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("    - bar")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, lazy_dash(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("    - bar")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Task, synth_unconvertible_split_task(), 0, 0, (0, 0)),
        Toggled {
            texts: vec![b("+ "), b("  [x] a")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, synth_unconvertible_split_task(), 0, 0, (0, 0)),
        Toggled {
            texts: vec![b("+ "), b("  [x] a")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        continue_with(unparsed("* "), 2),
        Continued {
            lines: vec![b("* "), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(unparsed("* "), 0),
        Continued {
            lines: vec![vec![], b("* ")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(unparsed("    - bar"), 9),
        Continued {
            lines: vec![b("    - bar"), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(unparsed("    - bar"), 7),
        Continued {
            lines: vec![b("    - b"), b("ar")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(unparsed("    - bar"), 5),
        Continued {
            lines: vec![b("    -"), b(" bar")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(unparsed("+ "), 2),
        Continued {
            lines: vec![b("+ "), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_item(unparsed("* "), true), 2),
        Continued {
            lines: vec![vec![]],
            caret_line: 0,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_item(unparsed("    - bar"), true), 9),
        Continued {
            lines: vec![b("    - bar"), b("    - ")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        toggle_lines(
            Kind::Task,
            vec![with_item(unparsed("* "), true)],
            0,
            0,
            (0, 0)
        )
        .texts,
        vec![b("* [ ] ")]
    );
    assert_eq!(
        toggle_lines(Kind::Task, synth_unconvertible_split_task(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("+ "), b("  [x] a")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, synth_unconvertible_split_task(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("+ "), b("  [x] a")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Task, synth_unconvertible_plain(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("    bar")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, synth_unconvertible_plain(), 1, 1, (0, 0)),
        Toggled {
            texts: vec![b("foo"), b("    bar")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_lines(Kind::Task, synth_unconvertible_plain(), 0, 1, (0, 0)).texts,
        vec![b("- [ ] foo"), b("    bar")]
    );
    assert_eq!(
        toggle_lines(
            Kind::Task,
            vec![with_item(unconverted("- [ ] foo"), true)],
            0,
            0,
            (0, 0)
        )
        .texts,
        vec![b("foo")]
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![unparsed_in("> ", "* ")], 0, 0, (0, 0)),
        Toggled {
            texts: vec![b("> * ")],
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "* "), 4),
        Continued {
            lines: vec![b("> * "), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 11),
        Continued {
            lines: vec![b(">     - bar"), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 9),
        Continued {
            lines: vec![b(">     - b"), b("> ar")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 0),
        Continued {
            lines: vec![vec![], b(">     - bar")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_item(quoted_in("> ", "> ", "+ "), false), 6),
        Continued {
            lines: vec![b("> > + "), b("> > ")],
            caret_line: 1,
            caret_col: 4
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 2),
        Continued {
            lines: vec![b("> "), b(">     - bar")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 4),
        Continued {
            lines: vec![b("> "), b(">     - bar")],
            caret_line: 1,
            caret_col: 4
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> ", "    - bar"), 6),
        Continued {
            lines: vec![b("> "), b(">     - bar")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        continue_with(unparsed_in("> > ", "  * "), 5),
        Continued {
            lines: vec![b("> > "), b("> >   * ")],
            caret_line: 1,
            caret_col: 5
        }
    );
}

#[test]
fn sequential_examples() {
    assert_eq!(
        press_doc(Kind::Task, vec!["Groceries", "\tMilk", "\tEggs"], 0, 2),
        doc_of(&["- [ ] Groceries", "\t- [ ] Milk", "\t- [ ] Eggs"])
    );
    assert_eq!(
        press_doc(
            Kind::Task,
            vec!["- [ ] Groceries", "\t- [ ] Milk", "\t- [ ] Eggs"],
            0,
            2
        ),
        doc_of(&["Groceries", "\tMilk", "\tEggs"])
    );
    assert_eq!(
        press_doc(
            Kind::Task,
            vec!["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"],
            0,
            2
        ),
        doc_of(&["a", "\tb", "\t\tc"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["a", "\tb", "\t\tc"], 0, 2),
        doc_of(&["- [ ] a", "\t- [ ] b", "\t\t- [ ] c"])
    );
    assert_eq!(
        press_doc(
            Kind::Task,
            vec!["- [ ] a", "  - [ ] b", "    - [ ] c"],
            0,
            2
        ),
        doc_of(&["a", "  b", "    c"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["a", "  b", "    c"], 0, 2),
        doc_of(&["- [ ] a", "  - [ ] b", "    - [ ] c"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "    - bar"], 0, 1),
        doc_of(&["- [ ] foo", "    - [ ] bar"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["foo", "    - bar"], 0, 1),
        doc_of(&["- foo", "    - bar"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "- bar"], 0, 1),
        doc_of(&["- [ ] foo", "- [ ] bar"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["# Heading", "bar"], 0, 1),
        doc_of(&["# Heading", "- [ ] bar"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "        bar"], 0, 1),
        doc_of(&["- [ ] foo", "        bar"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "        - bar"], 0, 1),
        doc_of(&["- [ ] foo", "        - bar"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "", "        bar"], 0, 2),
        doc_of(&["- [ ] foo", "", "        bar"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["--", "a"], 0, 1),
        doc_of(&["--", "- a"])
    );
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["--"]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["--"]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["foo", "- [ ] "]), 1, 1, (0, 0)),
        Toggled {
            texts: doc_of(&["foo", "- [ ] "]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["foo", "- [ ] "], 0, 1),
        doc_of(&["- foo", "- "])
    );
}

#[test]
fn outline_examples() {
    assert_eq!(
        press_doc(Kind::Task, vec!["Groceries", "    Milk", "    Eggs"], 0, 2),
        doc_of(&["- [ ] Groceries", "    - [ ] Milk", "    - [ ] Eggs"])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["Groceries", "    Milk", "    Eggs"], 0, 2),
        doc_of(&["Groceries", "    Milk", "    Eggs"])
    );
    assert_eq!(
        press_doc(
            Kind::Bullet,
            vec!["Groceries", "    Milk", "    Eggs"],
            0,
            2
        ),
        doc_of(&["- Groceries", "    - Milk", "    - Eggs"])
    );
    assert_eq!(
        press_twice(
            Kind::Bullet,
            vec!["Groceries", "    Milk", "    Eggs"],
            0,
            2
        ),
        doc_of(&["Groceries", "    Milk", "    Eggs"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["Groceries", "  Milk", "  Eggs"], 0, 2),
        doc_of(&["- [ ] Groceries", "  - [ ] Milk", "  - [ ] Eggs"])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["Groceries", "  Milk", "  Eggs"], 0, 2),
        doc_of(&["Groceries", "  Milk", "  Eggs"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["Groceries", "  Milk", "  Eggs"], 0, 2),
        doc_of(&["- Groceries", "  - Milk", "  - Eggs"])
    );
    assert_eq!(
        press_twice(Kind::Bullet, vec!["Groceries", "  Milk", "  Eggs"], 0, 2),
        doc_of(&["Groceries", "  Milk", "  Eggs"])
    );
}

#[test]
fn second_press_examples() {
    assert_eq!(
        press_doc(Kind::Bullet, vec!["  - [ ] ", "a", "  ==="], 1, 2),
        doc_of(&["  - [ ] ", "a", "  - ==="])
    );
    assert_eq!(
        press_twice(Kind::Bullet, vec!["  - [ ] ", "a", "  ==="], 1, 2),
        doc_of(&["  - [ ] ", "- a", "  - ==="])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["  - ", "a", "  - "], 0, 2),
        doc_of(&["  - [ ] ", "a", "  - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["  - ", "a", "  - "], 0, 2),
        doc_of(&["  - [ ] ", "- [ ] a", "  - [ ] "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["  - ", "<span x>", "  - "], 0, 2),
        doc_of(&["  - [ ] ", "<span x>", "  - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["  - ", "<span x>", "  - "], 0, 2),
        doc_of(&["  - [ ] ", "- [ ] <span x>", "  - [ ] "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- ", "  - "], 0, 1),
        doc_of(&["- ", "  - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- ", "  - "], 0, 1),
        doc_of(&["- [ ] ", "  - [ ] "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- ", "  ==="], 0, 1),
        doc_of(&["- ", "  - [ ] ==="])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- ", "  ==="], 0, 1),
        doc_of(&["- [ ] ", "  - [ ] ==="])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- ", "  *", "  - "], 0, 1),
        doc_of(&["- ", "  * [ ] ", "  - "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- ", "  *", "  - "], 0, 1),
        doc_of(&["- [ ] ", "  * [ ] ", "  - "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["> - ", "a", ">   - "], 0, 1),
        doc_of(&["> - ", "- [ ] a", ">   - "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["> - ", "a", ">   - "], 0, 1),
        doc_of(&["> - [ ] ", "- [ ] a", ">   - "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["> - ", "\ta", ">   - "], 0, 2),
        doc_of(&["> - ", "\ta", ">   - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["> - ", "\ta", ">   - "], 0, 2),
        doc_of(&["> - [ ] ", "\ta", ">   - [ ] "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["> - ", "a", "  ===", ">   - "], 0, 3),
        doc_of(&["> - ", "a", "  ===", ">   - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["> - ", "a", "  ===", ">   - "], 0, 3),
        doc_of(&["> - [ ] ", "a", "  - [ ] ===", ">   - [ ] "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["> - ", "a", "b", ">   - "], 0, 2),
        doc_of(&["> - ", "- [ ] a", "- [ ] b", ">   - "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["> - ", "a", "b", ">   - "], 0, 2),
        doc_of(&["> - [ ] ", "- [ ] a", "- [ ] b", ">   - "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["  - ", "> a", "  - "], 0, 2),
        doc_of(&["  - [ ] ", "> - [ ] a", "  - [ ] "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["  - ", "> a", "  - "], 0, 2),
        doc_of(&["  ", "> a", "  "])
    );
}

#[test]
fn strip_examples() {
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["- [ ] a", "- "]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["a", "- "]),
            undo_steps: 1,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["a", "- "]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["a", "- "]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- [ ] > a", "- "], 0, 0),
        doc_of(&["> a", "- "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- [ ] > a", "- "], 0, 0),
        doc_of(&["> - [ ] a", "- "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- [ ] ```", "- "], 0, 0),
        doc_of(&["```", "- "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- [ ] ```", "- "], 0, 0),
        doc_of(&["```", "- "])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- [ ] [x] a", "- "], 0, 0),
        doc_of(&["[x] a", "- "])
    );
    assert_eq!(
        press_twice(Kind::Task, vec!["- [ ] [x] a", "- "], 0, 0),
        doc_of(&["[x] a", "- "])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["- a", "- "], 0, 1),
        doc_of(&["a", ""])
    );
    assert_eq!(
        press_twice(Kind::Bullet, vec!["- a", "- "], 0, 1),
        doc_of(&["- a", ""])
    );
}

#[test]
fn guard_examples() {
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["foo", "<span x>"]), 1, 1, (0, 0)),
        Toggled {
            texts: doc_of(&["foo", "<span x>"]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "<span x>"], 1, 1),
        doc_of(&["foo", "- [ ] <span x>"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["foo", "<span x>"], 0, 1),
        doc_of(&["- foo", "<span x>"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["- foo", "<span x>"], 0, 1),
        doc_of(&["foo", "<span x>"])
    );
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["<div>"]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["<div>"]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["<div>"]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["<div>"]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["- [ ] <div>"]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["- [ ] <div>"]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- [ ] <div>"], 0, 0),
        doc_of(&["<div>"])
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["foo", "", "      bar"], 0, 2),
        doc_of(&["- [ ] foo", "", "      bar"])
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["foo", "", "      bar"], 0, 2),
        doc_of(&["- foo", "", "      bar"])
    );
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["- ", "  ==="]), 0, 0, (0, 0)),
        Toggled {
            texts: doc_of(&["- ", "  ==="]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Task, vec!["- ", "  ==="], 0, 1),
        doc_of(&["- ", "  - [ ] ==="])
    );
    assert_eq!(
        toggle_doc(Kind::Bullet, doc_of(&["foo", "- [ ] "]), 1, 1, (0, 0)),
        Toggled {
            texts: doc_of(&["foo", "- [ ] "]),
            undo_steps: 0,
            caret: (0, 0)
        }
    );
    assert_eq!(
        press_doc(Kind::Bullet, vec!["foo", "- [ ] "], 0, 1),
        doc_of(&["- foo", "- "])
    );
}

#[test]
fn well_formed_examples() {
    assert!(well_formed(nested("\t- ", "  ")));
    assert!(well_formed(nested(" \t- ", "  ")));
    assert!(well_formed(nested("\t\t- ", "\t")));
    assert!(well_formed(nested("        - ", "\t")));
    assert!(!well_formed(nested("  - ", "\t")));
    assert!(!well_formed(nested("    - ", "\t")));
    assert!(!well_formed(nested("\t- ", "     ")));
    assert!(!well_formed(nested("\t- ", "    ")));
    assert!(well_formed(nested_in("> ", "\t- ", "")));
    assert!(well_formed(nested_in("> ", "  \t- ", "     ")));
    assert!(!well_formed(nested_in("> ", "\t- ", "   ")));
}

#[test]
fn tab_outdent_examples() {
    assert_eq!(
        continue_with(nested("\t- ", "  "), 3),
        Continued {
            lines: vec![b("  - ")],
            caret_line: 0,
            caret_col: 4
        }
    );
    assert_eq!(
        continue_with(nested("\t- [ ] ", "  "), 7),
        Continued {
            lines: vec![b("  - [ ] ")],
            caret_line: 0,
            caret_col: 8
        }
    );
    assert_eq!(
        continue_with(nested("\t\t* ", "\t"), 4),
        Continued {
            lines: vec![b("\t* ")],
            caret_line: 0,
            caret_col: 3
        }
    );
    assert_eq!(
        continue_with(nested_in("> ", "\t- ", ""), 5),
        Continued {
            lines: vec![b("> - ")],
            caret_line: 0,
            caret_col: 4
        }
    );
}

#[test]
fn continue_examples() {
    assert_eq!(
        continue_with(prose(b("- [x] foo")), 9),
        Continued {
            lines: vec![b("- [x] foo"), b("- [ ] ")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        continue_with(prose(b("  * [-] foo")), 11),
        Continued {
            lines: vec![b("  * [-] foo"), b("  * [ ] ")],
            caret_line: 1,
            caret_col: 8
        }
    );
    assert_eq!(
        continue_with(prose(b("- [ ] buy  milk")), 9),
        Continued {
            lines: vec![b("- [ ] buy"), b("- [ ] milk")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        continue_with(prose(b("- [ ] buy\t milk")), 9),
        Continued {
            lines: vec![b("- [ ] buy"), b("- [ ] milk")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "- [ ] foo"), 11),
        Continued {
            lines: vec![b("> - [ ] foo"), b("> - [ ] ")],
            caret_line: 1,
            caret_col: 8
        }
    );
    assert_eq!(
        continue_with(quoted("> ", ""), 2),
        Continued {
            lines: vec![vec![]],
            caret_line: 0,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", ""), 4),
        Continued {
            lines: vec![b("> ")],
            caret_line: 0,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", "- "), 6),
        Continued {
            lines: vec![b("> > ")],
            caret_line: 0,
            caret_col: 4
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "some text"), 11),
        Continued {
            lines: vec![b("> some text"), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "some text"), 6),
        Continued {
            lines: vec![b("> some"), b("> text")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "hello  world"), 7),
        Continued {
            lines: vec![b("> hello"), b("> world")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "  foo"), 3),
        Continued {
            lines: vec![b("> "), b(">   foo")],
            caret_line: 1,
            caret_col: 3
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "  foo"), 2),
        Continued {
            lines: vec![b("> "), b(">   foo")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "  foo"), 5),
        Continued {
            lines: vec![b(">   f"), b("> oo")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "some text"), 0),
        Continued {
            lines: vec![vec![], b("> some text")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "some text"), 1),
        Continued {
            lines: vec![b("> "), b("> some text")],
            caret_line: 1,
            caret_col: 1
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", "a"), 3),
        Continued {
            lines: vec![b("> > "), b("> > a")],
            caret_line: 1,
            caret_col: 3
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", "# foo"), Block::Heading), 0),
        Continued {
            lines: vec![vec![], b("> # foo")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", "# foo"), Block::Heading), 1),
        Continued {
            lines: vec![b("> "), b("> # foo")],
            caret_line: 1,
            caret_col: 1
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", ""), 0),
        Continued {
            lines: vec![vec![], b("> > ")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", ""), Block::Verbatim), 0),
        Continued {
            lines: vec![vec![], b("> ")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", ""), Block::Verbatim), 1),
        Continued {
            lines: vec![b("> "), b("> ")],
            caret_line: 1,
            caret_col: 1
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "foo"), 0),
        Continued {
            lines: vec![vec![], b("> foo")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", "a"), 0),
        Continued {
            lines: vec![vec![], b("> > a")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", "a"), 2),
        Continued {
            lines: vec![b("> > "), b("> > a")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted(" > ", "foo"), 1),
        Continued {
            lines: vec![vec![], b(" > foo")],
            caret_line: 1,
            caret_col: 1
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "- [ ] foo"), 0),
        Continued {
            lines: vec![vec![], b("> - [ ] foo")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted("> ", ""), 0),
        Continued {
            lines: vec![vec![], b("> ")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "- [ ] foo"), 2),
        Continued {
            lines: vec![b("> "), b("> - [ ] foo")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted_in("> ", "> ", "text"), 8),
        Continued {
            lines: vec![b("> > text"), b("> > ")],
            caret_line: 1,
            caret_col: 4
        }
    );
    assert_eq!(
        continue_with(prose(b("\t+ foo")), 4),
        Continued {
            lines: vec![b("\t+ f"), b("\t+ oo")],
            caret_line: 1,
            caret_col: 3
        }
    );
    assert_eq!(
        continue_with(prose(b("- [ ] foo")), 0),
        Continued {
            lines: vec![vec![], b("- [ ] foo")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(prose(b("  - foo")), 1),
        Continued {
            lines: vec![vec![], b("  - foo")],
            caret_line: 1,
            caret_col: 1
        }
    );
    assert_eq!(
        continue_with(prose(b("- [ ] foo")), 6),
        Continued {
            lines: vec![b("- [ ] "), b("- [ ] foo")],
            caret_line: 1,
            caret_col: 6
        }
    );
    assert_eq!(
        continue_with(prose(b("- [ ] ")), 6),
        Continued {
            lines: vec![vec![]],
            caret_line: 0,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(prose(b("  - ")), 4),
        Continued {
            lines: vec![vec![]],
            caret_line: 0,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(nested("    - [ ] ", "  "), 10),
        Continued {
            lines: vec![b("  - [ ] ")],
            caret_line: 0,
            caret_col: 8
        }
    );
    assert_eq!(
        continue_with(nested("   - ", ""), 5),
        Continued {
            lines: vec![b("- ")],
            caret_line: 0,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "- [ ] a"), 9),
        Continued {
            lines: vec![b("> - [ ] a"), b("> - [ ] ")],
            caret_line: 1,
            caret_col: 8
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "- [ ] "), 8),
        Continued {
            lines: vec![b("> ")],
            caret_line: 0,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(prose(b("foo")), 1),
        Continued {
            lines: vec![b("f"), b("oo")],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(prose(b("1. foo")), 6),
        Continued {
            lines: vec![b("1. foo"), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(blocked(b("- [ ] foo"), Block::Verbatim), 9),
        Continued {
            lines: vec![b("- [ ] foo"), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(blocked(b("title: x"), Block::Verbatim), 8),
        Continued {
            lines: vec![b("title: x"), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(blocked(b("<div>"), Block::Verbatim), 5),
        Continued {
            lines: vec![b("<div>"), vec![]],
            caret_line: 1,
            caret_col: 0
        }
    );
    assert_eq!(
        continue_with(quoted("> ", "1. foo"), 8),
        Continued {
            lines: vec![b("> 1. foo"), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", "# foo"), Block::Heading), 7),
        Continued {
            lines: vec![b("> # foo"), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", "```"), Block::Verbatim), 5),
        Continued {
            lines: vec![b("> ```"), b("> ")],
            caret_line: 1,
            caret_col: 2
        }
    );
    assert_eq!(
        continue_with(with_block(quoted("> ", "  x = 1"), Block::Verbatim), 3),
        Continued {
            lines: vec![b(">  "), b(">  x = 1")],
            caret_line: 1,
            caret_col: 2
        }
    );
}

#[test]
fn toggle_caret_examples() {
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("foo"))], 0, 0, (0, 1)).caret,
        (0, 7)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("foo"))], 0, 0, (0, 2)).caret,
        (0, 8)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("- [ ] foo"))], 0, 0, (0, 2)).caret,
        (0, 0)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("- [ ] "))], 0, 0, (0, 6)).caret,
        (0, 0)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("- "))], 0, 0, (0, 2)).caret,
        (0, 6)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(vec![])], 0, 0, (0, 0)).caret,
        (0, 0)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("- [ ] foo"))], 0, 0, (0, 7)).caret,
        (0, 1)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("  - foo"))], 0, 0, (0, 1)).caret,
        (0, 8)
    );
    assert_eq!(
        toggle_lines(
            Kind::Bullet,
            vec![prose(b("a")), quoted("> ", "- [x] foo")],
            0,
            1,
            (1, 9)
        )
        .caret,
        (1, 5)
    );
    assert_eq!(
        toggle_lines(
            Kind::Task,
            vec![blocked(b("# foo"), Block::Heading)],
            0,
            0,
            (0, 3)
        )
        .caret,
        (0, 3)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![quoted("> ", "foo")], 0, 0, (0, 0)).caret,
        (0, 8)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![quoted("> ", "foo")], 0, 0, (0, 1)).caret,
        (0, 8)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![quoted("> ", "foo")], 0, 0, (0, 3)).caret,
        (0, 9)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![quoted("> ", "- [ ] foo")], 0, 0, (0, 0)).caret,
        (0, 2)
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, vec![quoted("> ", "  foo")], 0, 0, (0, 3)).caret,
        (0, 6)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("  foo"))], 0, 0, (0, 0)).caret,
        (0, 8)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("  - [x] foo"))], 0, 0, (0, 1)).caret,
        (0, 2)
    );
    assert_eq!(
        toggle_lines(Kind::Bullet, vec![prose(b("  - [x] foo"))], 0, 0, (0, 5)).caret,
        (0, 4)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("foo"))], 0, 0, (0, 5)).caret,
        (0, 11)
    );
    assert_eq!(
        toggle_lines(Kind::Task, vec![prose(b("- [ ] foo"))], 0, 0, (0, 12)).caret,
        (0, 6)
    );
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["foo", "    > a"]), 0, 1, (1, 0)).caret,
        (1, 12)
    );
    assert_eq!(
        toggle_doc(Kind::Task, doc_of(&["foo", "    > a"]), 0, 1, (1, 5)).caret,
        (1, 12)
    );
}
