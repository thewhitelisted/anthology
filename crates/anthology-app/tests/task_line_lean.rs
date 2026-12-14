use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anthology_app::task_line::{Block, Kind, Line, continue_line, toggle};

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
        "{block}:{}:{}:{parent}:{}",
        line.quote_len,
        line.quote_outer_len,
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

fn check_toggle(
    oracle: &mut LeanOracle,
    kind: Kind,
    lines: &[Line],
    lo: usize,
    hi: usize,
    caret: (usize, usize),
) {
    let shown: Vec<String> = lines.iter().map(show_line).collect();
    let query = format!(
        "TOGGLE {} {lo} {hi} {} {} {}",
        kind_name(kind),
        caret.0,
        caret.1,
        shown.join(" ")
    );
    let r = toggle(kind, lines, lo, hi, caret);
    let mut words = vec![
        r.undo_steps.to_string(),
        r.caret.0.to_string(),
        r.caret.1.to_string(),
    ];
    words.extend(r.texts.iter().map(|t| show_bytes(t)));
    assert_eq!(words.join(" "), oracle.ask(&query), "{query}");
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
        return line_of(quote, &rest, block, parent);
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
    }
}

fn verify_enumerated(oracle: &mut LeanOracle) {
    for line in enumerated() {
        for caret in 0..=line.text.len() {
            check_return(oracle, &line, caret);
            if line.parent_indent.is_none() {
                for kind in [Kind::Task, Kind::Bullet] {
                    check_toggle(oracle, kind, std::slice::from_ref(&line), 0, 0, (0, caret));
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
        let lo = rng.below(count + 1);
        let hi = lo + rng.below(count + 1 - lo);
        let caret_line = rng.below(count + 1);
        let caret_col = lines
            .get(caret_line)
            .map_or(0, |l| rng.below(l.text.len() + 2));
        let kind = *rng.pick(&[Kind::Task, Kind::Bullet]);
        check_toggle(oracle, kind, &lines, lo, hi, (caret_line, caret_col));
    }
}

#[test]
#[ignore = "builds and queries the Lean anthology-taskline-model"]
fn lean_task_line_model_matches_rust() {
    let mut oracle = LeanOracle::spawn();
    verify_enumerated(&mut oracle);
    verify_random(&mut oracle);
    assert!(oracle.asked > 500_000, "{} queries", oracle.asked);
}
