use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::block::BlockParser;
use crate::{Block, BlockKind, Edit, parse, reparse, restart_point};

const FRAGMENTS: &[&str] = &[
    "[x]: /u\n",
    "[y]: /v\n",
    "\"t\"\n",
    "a\n",
    "b c\n",
    "# h\n",
    "h\n",
    "\n",
    "\n",
    "\n",
    "$$\n",
    "$$ x $$\n",
    "> $$\n",
    "> a\n",
    ">\n",
    "- $$\n",
    "  $$\n",
    "- a\n",
    "- [ ] t\n",
    "1. a\n",
    "---\n",
    "===\n",
    "```\n",
    "<div>\n",
    "    code\n",
    "$x$ ",
    "\r\n",
    "é",
    "#t ",
];

const INSERTS: &[&str] = &[
    "",
    "a",
    "\n",
    "$$",
    "[x]: /u\n",
    "# ",
    "> ",
    "- ",
    "```\n",
    "---\n",
];

const FRONTMATTER: &str = "---\ntags: [a]\n---\n";

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn boundaries(text: &str) -> Vec<usize> {
    text.char_indices()
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect()
}

fn blocks_line(blocks: &[Block]) -> String {
    let mut out = format!("{}", blocks.len());
    for b in blocks {
        let defs = u8::from(matches!(b.kind, BlockKind::LinkDefinitions));
        write!(out, " {} {} {defs}", b.span.start, b.span.end).expect("writing to a String");
    }
    out
}

fn blocks_answer(blocks: &[Block]) -> String {
    blocks
        .iter()
        .map(|b| {
            let defs = u8::from(matches!(b.kind, BlockKind::LinkDefinitions));
            format!("{} {} {defs}", b.span.start, b.span.end)
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn body(blocks: &[Block]) -> (usize, &[Block]) {
    match blocks.split_first() {
        Some((first, rest)) if matches!(first.kind, BlockKind::Frontmatter(_)) => {
            (first.span.end, rest)
        }
        _ => (0, blocks),
    }
}

struct Case {
    question: String,
    expected: String,
    label: String,
}

fn splice_case(rng: &mut Rng) -> Option<Case> {
    let mut old = String::new();
    if rng.below(4) == 0 {
        old.push_str(FRONTMATTER);
    }
    for _ in 0..rng.below(30) {
        old.push_str(FRAGMENTS[rng.below(FRAGMENTS.len())]);
    }
    let bounds = boundaries(&old);
    let fixed = if old.starts_with(FRONTMATTER) {
        FRONTMATTER.len()
    } else {
        0
    };
    let bounds: Vec<usize> = bounds.into_iter().filter(|&b| b >= fixed).collect();
    let a = bounds[rng.below(bounds.len())];
    let b = bounds[rng.below(bounds.len())];
    let (start, old_end) = (a.min(b), a.max(b).min(a.min(b) + 6));
    let old_end = (old_end..=old.len())
        .find(|&i| old.is_char_boundary(i))
        .unwrap_or(old.len());
    let insert = INSERTS[rng.below(INSERTS.len())];
    let new = format!("{}{}{}", &old[..start], insert, &old[old_end..]);
    let previous = parse(&old);
    let full = parse(&new);
    let previous_blocks = previous.blocks();
    if body(&previous_blocks).0 != body(&full.blocks()).0 {
        return None;
    }
    let edit = Edit {
        start,
        old_end,
        new_end: start + insert.len(),
    };
    let (body_start, old_body) = body(&previous_blocks);
    let skipped = previous_blocks.len() - old_body.len();
    let (restart, keep) = restart_point(&previous.blocks, skipped, body_start, edit.start);
    let keep = keep - skipped;
    let fresh: Vec<Block> = BlockParser::new(&new, restart).collect();
    let rust = reparse(&previous, &new, edit).expect("the edit matches both texts");
    assert_eq!(rust.document, full, "{old:?} -> {new:?}");
    let rust_blocks = rust.document.blocks();
    let (_, rust_body) = body(&rust_blocks);
    Some(Case {
        question: format!(
            "S {body_start} {} {} {} {} {}",
            edit.start,
            edit.old_end,
            edit.new_end,
            blocks_line(old_body),
            blocks_line(&fresh)
        ),
        expected: format!(
            "restart {restart} keep {keep} blocks {}",
            blocks_answer(rust_body)
        ),
        label: format!("{old:?} -> {new:?}"),
    })
}

fn document_case(rng: &mut Rng) -> Case {
    let mut text = String::new();
    for _ in 0..rng.below(30) {
        text.push_str(FRAGMENTS[rng.below(FRAGMENTS.len())]);
    }
    let doc = parse(&text);
    let mut question = format!("D {}", doc.len);
    for b in &doc.blocks() {
        write!(question, " {} {}", b.span.start, b.span.end).expect("writing to a String");
    }
    let gaps: Vec<String> = doc
        .gaps()
        .iter()
        .map(|g| format!("{} {}", g.start, g.end))
        .collect();
    Case {
        question,
        expected: format!("gaps {}", gaps.join(" ")),
        label: format!("{text:?}"),
    }
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_model_matches_rust() {
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let lake = std::env::var("LAKE").unwrap_or_else(|_| "lake".to_owned());
    let status = Command::new(&lake)
        .arg("build")
        .current_dir(&lean_dir)
        .status()
        .expect("lake runs");
    assert!(status.success(), "lake build failed");
    let mut rng = Rng(0x5eed_1234_abcd_0001);
    let mut cases = Vec::new();
    while cases.len() < 4000 {
        cases.extend(splice_case(&mut rng));
    }
    for _ in 0..2000 {
        cases.push(document_case(&mut rng));
    }
    let mut child = Command::new(lean_dir.join(".lake/build/bin/strata-parse-model"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("the Lean model starts");
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let questions: String = cases.iter().map(|c| format!("{}\n", c.question)).collect();
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(questions.as_bytes())
            .expect("the Lean model reads its input");
    });
    let stdout = child.stdout.take().expect("stdout is piped");
    let answers: Vec<String> = BufReader::new(stdout)
        .lines()
        .map(|l| l.expect("the Lean model writes lines"))
        .collect();
    writer.join().expect("the writer thread finishes");
    assert!(child.wait().expect("the Lean model exits").success());
    assert_eq!(answers.len(), cases.len());
    let splices = cases.iter().filter(|c| c.question.starts_with('S')).count();
    for (case, answer) in cases.iter().zip(&answers) {
        assert_eq!(
            answer.trim_end(),
            case.expected.trim_end(),
            "{}\n{}",
            case.label,
            case.question
        );
    }
    println!(
        "{} cases ({splices} splices, {} documents) agree",
        cases.len(),
        cases.len() - splices
    );
}
