use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anthology_app::list_editing::Lines;
use anthology_app::task_line::{Block, Kind, Line, Reader, continue_line, toggle};

struct LeanOracle {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    asked: usize,
}

impl LeanOracle {
    fn spawn() -> Self {
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        lake_build::lake_build(&lean_dir, &["anthology-taskline-model"])
            .expect("lake builds anthology-taskline-model");
        let mut child = Command::new(lean_dir.join(".lake/build/bin/anthology-taskline-model"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn anthology-taskline-model");
        let stdin = child.stdin.take().expect("stdin piped");
        let stdout = BufReader::new(child.stdout.take().expect("stdout piped"));
        Self {
            child,
            stdin,
            stdout,
            asked: 0,
        }
    }

    fn ask(&mut self, query: &str) -> String {
        self.asked += 1;
        writeln!(self.stdin, "{query}").expect("write to lean oracle");
        self.stdin.flush().expect("flush to lean oracle");
        let mut line = String::new();
        self.stdout
            .read_line(&mut line)
            .expect("read from lean oracle");
        line.trim_end_matches(['\r', '\n']).to_owned()
    }
}

impl Drop for LeanOracle {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn show_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        "-".to_owned()
    } else {
        bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn show_line(line: &Line) -> String {
    let block = match line.block {
        Block::Prose => "p",
        Block::Verbatim => "v",
        Block::Heading => "h",
        Block::Rule => "r",
    };
    let parent = match &line.parent_indent {
        None => "_".to_owned(),
        Some(parent) => show_bytes(parent),
    };
    format!(
        "{block}:{}:{}:{parent}:{}:{}",
        line.quote_len,
        line.quote_outer_len,
        u8::from(line.parsed_item),
        show_bytes(&line.text)
    )
}

fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Task => "task",
        Kind::Bullet => "bullet",
    }
}

fn check_return(oracle: &mut LeanOracle, line: &Line, caret: usize) {
    let query = format!("RETURN {} {caret}", show_line(line));
    let r = continue_line(line, caret);
    let mut words = vec![r.caret_line.to_string(), r.caret_col.to_string()];
    words.extend(r.lines.iter().map(|l| show_bytes(l)));
    assert_eq!(words.join(" "), oracle.ask(&query), "{query}");
}

struct Recorder<R> {
    inner: R,
    records: Vec<(Vec<Vec<u8>>, Vec<Line>)>,
}

impl<R: Reader> Recorder<R> {
    fn new(inner: R, doc: &[Vec<u8>]) -> Self {
        let mut recorder = Self {
            inner,
            records: Vec::new(),
        };
        if !doc.is_empty() {
            recorder.read(doc, 0);
        } else {
            recorder.records.push((Vec::new(), Vec::new()));
        }
        recorder
    }
}

impl<R: Reader> Reader for Recorder<R> {
    fn read(&mut self, doc: &[Vec<u8>], line: usize) -> Line {
        if let Some((_, lines)) = self.records.iter().find(|(d, _)| d.as_slice() == doc) {
            return lines[line].clone();
        }
        let lines: Vec<Line> = (0..doc.len())
            .map(|i| {
                let mut l = self.inner.read(doc, i);
                l.text = doc[i].clone();
                l
            })
            .collect();
        let read = lines[line].clone();
        self.records.push((doc.to_vec(), lines));
        read
    }
}

struct StaticReader {
    lines: Vec<Line>,
    converts: Vec<bool>,
    shifts: Vec<usize>,
}

impl Reader for StaticReader {
    fn read(&mut self, doc: &[Vec<u8>], line: usize) -> Line {
        let mut read = self.lines.get(line).cloned().unwrap_or(Line {
            text: Vec::new(),
            block: Block::Prose,
            quote_len: 0,
            quote_outer_len: 0,
            parent_indent: None,
            parsed_item: false,
        });
        if doc.get(line) != Some(&read.text) {
            read.parsed_item = self.converts.get(line).copied().unwrap_or(true);
            read.quote_len += self.shifts.get(line).copied().unwrap_or(0);
        }
        read
    }
}

fn parsed_reader(doc: &[Vec<u8>]) -> ParsedLines {
    ParsedLines(Lines::joined_by(doc.to_vec(), b"\n"))
}

struct ParsedLines(Lines);

impl Reader for ParsedLines {
    fn read(&mut self, doc: &[Vec<u8>], line: usize) -> Line {
        self.0.read(doc)[line].clone()
    }
}

fn check_toggle(
    oracle: &mut LeanOracle,
    reader: impl Reader,
    kind: Kind,
    doc: &[Vec<u8>],
    lo: usize,
    hi: usize,
    caret: (usize, usize),
) -> bool {
    let mut recorder = Recorder::new(reader, doc);
    let r = toggle(&mut recorder, kind, doc, lo, hi, caret);
    let mut words = vec![
        r.undo_steps.to_string(),
        r.caret.0.to_string(),
        r.caret.1.to_string(),
    ];
    words.extend(r.texts.iter().map(|t| show_bytes(t)));
    let expected = words.join(" ");
    let records: Vec<String> = recorder
        .records
        .iter()
        .map(|(_, lines)| {
            let mut words = vec![lines.len().to_string()];
            words.extend(lines.iter().map(show_line));
            words.join(" ")
        })
        .collect();
    let query = format!(
        "TOGGLE {} {lo} {hi} {} {} {} {}",
        kind_name(kind),
        caret.0,
        caret.1,
        records.len(),
        records.join(" ")
    );
    let answer = oracle.ask(&query);
    if let Some(missed) = answer.strip_prefix("MISS ") {
        panic!("lean read a document rust never sent: {missed}\n{query}");
    }
    assert_eq!(expected, answer, "{query}");
    r.texts.as_slice() != doc
}

const QUOTES: &[(&str, usize)] = &[
    ("", 0),
    ("> ", 0),
    (">", 0),
    ("> > ", 2),
    (" > ", 0),
    (">\t", 0),
    ("> >", 2),
];
const INDENTS: &[&str] = &["", " ", "  ", "\t", "    "];
const MARKERS: &[&str] = &[
    "",
    "- ",
    "* ",
    "+ ",
    "-  ",
    "-\t",
    "-",
    "1. ",
    "12) ",
    "123456789. ",
    "1234567890) ",
    "1.x ",
    "- - ",
];
const BOXES: &[&str] = &["", "[ ] ", "[x] ", "[X]", "[-]\t", "[ ]", "[y] "];
const BODIES: &[&str] = &["", "foo", "é", " a b", "[ ] c"];

fn line_of(quote: (&str, usize), rest: &str, block: Block, parent: Option<&str>) -> Line {
    Line {
        text: format!("{}{rest}", quote.0).into_bytes(),
        block,
        quote_len: quote.0.len(),
        quote_outer_len: quote.1,
        parent_indent: parent.map(|p| p.as_bytes().to_vec()),
        parsed_item: true,
    }
}

fn enumerated() -> Vec<Line> {
    let mut lines = Vec::new();
    for &quote in QUOTES {
        for indent in INDENTS {
            for marker in MARKERS {
                for boxed in BOXES {
                    for body in BODIES {
                        let rest = format!("{indent}{marker}{boxed}{body}");
                        let listed = !marker.is_empty();
                        for parent in [None, Some(""), Some(" ")] {
                            if parent.is_some() && !listed {
                                continue;
                            }
                            lines.push(line_of(quote, &rest, Block::Prose, parent));
                        }
                        if listed {
                            lines.push(Line {
                                parsed_item: false,
                                ..line_of(quote, &rest, Block::Prose, None)
                            });
                        }
                        if boxed.is_empty() {
                            for block in [Block::Verbatim, Block::Heading, Block::Rule] {
                                lines.push(line_of(quote, &rest, block, None));
                            }
                        }
                    }
                }
            }
        }
    }
    lines
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

const ALPHABET: &[u8] = b" \t-*+[]xX>1.)a";

fn random_line(rng: &mut Rng) -> Line {
    if rng.below(2) == 0 {
        let quote = *rng.pick(QUOTES);
        let rest = format!(
            "{}{}{}{}",
            rng.pick(INDENTS),
            rng.pick(MARKERS),
            rng.pick(BOXES),
            rng.pick(BODIES)
        );
        let block = *rng.pick(&[
            Block::Prose,
            Block::Prose,
            Block::Prose,
            Block::Verbatim,
            Block::Heading,
            Block::Rule,
        ]);
        let parent = *rng.pick(&[None, Some(""), Some(" "), Some("\t")]);
        return Line {
            parsed_item: rng.below(4) != 0,
            ..line_of(quote, &rest, block, parent)
        };
    }
    let len = rng.below(12);
    let mut text = Vec::new();
    while text.len() < len {
        if rng.below(10) == 0 {
            text.extend_from_slice("é".as_bytes());
        } else {
            text.push(*rng.pick(ALPHABET));
        }
    }
    let quote_len = rng.below(text.len() + 1);
    let quote_outer_len = if quote_len == 0 {
        0
    } else {
        rng.below(quote_len)
    };
    let parent_indent = match rng.below(3) {
        0 => None,
        1 => Some(Vec::new()),
        _ => Some(b"  ".to_vec()),
    };
    Line {
        text,
        block: *rng.pick(&[Block::Prose, Block::Prose, Block::Verbatim, Block::Heading]),
        quote_len,
        quote_outer_len,
        parent_indent,
        parsed_item: rng.below(2) == 0,
    }
}

fn static_reader(lines: &[Line], converts: Vec<bool>, shifts: Vec<usize>) -> StaticReader {
    StaticReader {
        lines: lines.to_vec(),
        converts,
        shifts,
    }
}

fn texts(lines: &[Line]) -> Vec<Vec<u8>> {
    lines.iter().map(|l| l.text.clone()).collect()
}

fn verify_enumerated(oracle: &mut LeanOracle) {
    for line in enumerated() {
        for caret in 0..=line.text.len() {
            check_return(oracle, &line, caret);
            if line.parent_indent.is_none() {
                for kind in [Kind::Task, Kind::Bullet] {
                    for (converts, shift) in [(true, 0), (false, 0), (true, 2)] {
                        let lines = std::slice::from_ref(&line);
                        let reader = static_reader(lines, vec![converts], vec![shift]);
                        check_toggle(oracle, reader, kind, &texts(lines), 0, 0, (0, caret));
                    }
                }
            }
        }
    }
}

fn verify_random(oracle: &mut LeanOracle) {
    let mut rng = Rng(test_knobs::generator_seed(0x7a5c_11e5));
    for _ in 0..test_knobs::scaled(20_000) {
        let line = random_line(&mut rng);
        let caret = rng.below(line.text.len() + 1);
        check_return(oracle, &line, caret);
        let count = 1 + rng.below(4);
        let lines: Vec<Line> = (0..count).map(|_| random_line(&mut rng)).collect();
        let converts = (0..count).map(|_| rng.below(4) != 0).collect();
        let shifts = (0..count).map(|_| rng.below(6) / 4).collect();
        let lo = rng.below(count + 1);
        let hi = lo + rng.below(count + 1 - lo);
        let caret_line = rng.below(count + 1);
        let caret_col = lines
            .get(caret_line)
            .map_or(0, |l| rng.below(l.text.len() + 2));
        let kind = *rng.pick(&[Kind::Task, Kind::Bullet]);
        let reader = static_reader(&lines, converts, shifts);
        check_toggle(
            oracle,
            reader,
            kind,
            &texts(&lines),
            lo,
            hi,
            (caret_line, caret_col),
        );
    }
}

const DOC_QUOTES: &[&str] = &["", "", "", "> ", "> > ", ">", ">   "];
const DOC_INDENTS: &[&str] = &["", "", "\t", "\t\t", "  ", "    ", "      ", "        "];
const DOC_MARKERS: &[&str] = &[
    "", "", "- ", "* ", "+ ", "- [ ] ", "- [x] ", "-", "- ", "1. ", "- - ", "-\t",
];
const DOC_BODIES: &[&str] = &[
    "a", "a", "Milk", "", "===", "---", "-", "<span x>", "<div>", "# h", "```", "$$", "[x]: u",
    "> a", "[x] a", "    code",
];
const DOC_ATOMS: &[&str] = &[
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
    "</div>",
    "    > a",
    "    - > a",
    "  > b",
    "> a\tb",
    "> \tfoo",
    ">\tfoo",
];

fn random_doc_line(rng: &mut Rng) -> Vec<u8> {
    if rng.below(3) == 0 {
        return rng.pick(DOC_ATOMS).as_bytes().to_vec();
    }
    format!(
        "{}{}{}{}",
        rng.pick(DOC_QUOTES),
        rng.pick(DOC_INDENTS),
        rng.pick(DOC_MARKERS),
        rng.pick(DOC_BODIES)
    )
    .into_bytes()
}

fn check_document(oracle: &mut LeanOracle, rng: &mut Rng, doc: &[Vec<u8>]) -> (usize, usize) {
    let mut changed = 0;
    let readings = Lines::joined_by(doc.to_vec(), b"\n").read(doc);
    for line in &readings {
        let caret = rng.below(line.text.len() + 1);
        check_return(oracle, line, caret);
    }
    let count = doc.len();
    for kind in [Kind::Task, Kind::Bullet] {
        let lo = rng.below(count);
        let hi = lo + rng.below(count - lo);
        let caret_line = rng.below(count);
        let caret_col = rng.below(doc[caret_line].len() + 2);
        changed += usize::from(check_toggle(
            oracle,
            parsed_reader(doc),
            kind,
            doc,
            lo,
            hi,
            (caret_line, caret_col),
        ));
        changed += usize::from(check_toggle(
            oracle,
            parsed_reader(doc),
            kind,
            doc,
            0,
            count - 1,
            (caret_line, caret_col),
        ));
    }
    (changed, readings.iter().filter(|l| l.parsed_item).count())
}

fn verify_documents(oracle: &mut LeanOracle) {
    let mut rng = Rng(test_knobs::generator_seed(0x5e7e_d0c5));
    let mut changed = 0;
    let mut items = 0;
    for atom_a in DOC_ATOMS {
        for atom_b in DOC_ATOMS {
            let doc = vec![atom_a.as_bytes().to_vec(), atom_b.as_bytes().to_vec()];
            let (c, i) = check_document(oracle, &mut rng, &doc);
            changed += c;
            items += i;
            for kind in [Kind::Task, Kind::Bullet] {
                for (line, text) in doc.iter().enumerate() {
                    for col in [0, text.len() / 2, text.len()] {
                        check_toggle(oracle, parsed_reader(&doc), kind, &doc, 0, 1, (line, col));
                    }
                }
            }
        }
    }
    for _ in 0..test_knobs::scaled(6_000) {
        let count = 1 + rng.below(6);
        let doc: Vec<Vec<u8>> = (0..count).map(|_| random_doc_line(&mut rng)).collect();
        let (c, i) = check_document(oracle, &mut rng, &doc);
        changed += c;
        items += i;
    }
    assert!(
        changed > 4_000 && items > 4_000,
        "{changed} changed, {items} items"
    );
}

#[test]
#[ignore = "builds and queries the Lean anthology-taskline-model"]
fn lean_task_line_model_matches_rust() {
    let mut oracle = LeanOracle::spawn();
    verify_documents(&mut oracle);
    verify_enumerated(&mut oracle);
    verify_random(&mut oracle);
    assert!(oracle.asked > 500_000, "{} queries", oracle.asked);
}

#[test]
#[ignore = "builds and queries the Lean anthology-taskline-model"]
fn recorded_readings_match_the_production_reader() {
    let mut oracle = LeanOracle::spawn();
    let mut index = 0;
    loop {
        let answer = oracle.ask(&format!("RECORDED {index}"));
        if answer == "END" {
            break;
        }
        let words: Vec<&str> = answer.split(' ').collect();
        let count: usize = words[0].parse().expect("record line count");
        assert_eq!(words.len(), count + 1, "{answer}");
        let doc: Vec<Vec<u8>> = words[1..]
            .iter()
            .map(|w| {
                let text = w.rsplit(':').next().expect("text field");
                if text == "-" {
                    Vec::new()
                } else {
                    text.split(',').map(|b| b.parse().expect("byte")).collect()
                }
            })
            .collect();
        let produced: Vec<String> = Lines::joined_by(doc.clone(), b"\n")
            .read(&doc)
            .iter()
            .map(show_line)
            .collect();
        assert_eq!(produced.join(" "), words[1..].join(" "), "record {index}");
        index += 1;
    }
    assert!(index > 300, "{index} records");
}
