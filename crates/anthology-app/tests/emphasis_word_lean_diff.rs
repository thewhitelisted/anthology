use std::io::{BufRead, BufReader, Write};
use std::ops::Range;
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anthology_app::emphasis_word_at;
use anthology_parse::{Document, Inline, parse};
use anthology_text::{Loaded, PositionError, TextBuffer};
use unicode_properties::{EmojiStatus, UnicodeEmoji};

struct LeanOracle {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl LeanOracle {
    fn spawn() -> Self {
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        lake_build::lake_build(&lean_dir, &["anthology-vim-model"])
            .expect("lake builds anthology-vim-model");
        let mut child = Command::new(lean_dir.join(".lake/build/bin/anthology-vim-model"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn anthology-vim-model");
        let stdin = child.stdin.take().expect("stdin piped");
        let stdout = BufReader::new(child.stdout.take().expect("stdout piped"));
        Self {
            child,
            stdin,
            stdout,
        }
    }

    fn ask(&mut self, query: &str) -> String {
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

fn loaded(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn cluster_facts(cluster: &str) -> String {
    let first = cluster.chars().next().expect("a cluster is never empty");
    let later: Vec<char> = cluster.chars().skip(1).collect();
    let presentation = matches!(
        first.emoji_status(),
        EmojiStatus::EmojiPresentation
            | EmojiStatus::EmojiPresentationAndModifierBase
            | EmojiStatus::EmojiPresentationAndEmojiComponent
            | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
    );
    let mark = later
        .iter()
        .any(|&c| c == '\u{fe0f}' || c == '\u{20e3}' || ('\u{1f3fb}'..='\u{1f3ff}').contains(&c));
    let bits = [
        first.is_emoji_char(),
        presentation,
        mark,
        later.contains(&'\u{fe0e}'),
        first.is_alphanumeric() || first == '_',
        first.is_whitespace(),
    ];
    bits.iter().map(|&b| if b { '1' } else { '0' }).collect()
}

fn classed_lines(buf: &TextBuffer) -> String {
    let text = buf.text();
    let lines: Vec<String> = (0..buf.line_count())
        .map(|line| {
            let whole = buf.line_range(line).expect("line in range");
            let content = buf.line_content_range(line).expect("line in range");
            let mut clusters = Vec::new();
            let mut at = content.start;
            while at < content.end {
                let next = buf
                    .next_grapheme_boundary(at)
                    .expect("boundary")
                    .expect("a boundary before the content end has a successor");
                clusters.push(format!("{}.{}", next - at, cluster_facts(&text[at..next])));
                at = next;
            }
            format!("{}|{}", clusters.join("+"), whole.end - content.end)
        })
        .collect();
    lines.join(",")
}

fn emphasis_spans(document: &Document) -> Vec<(Range<usize>, Range<usize>)> {
    let mut spans = Vec::new();
    for block in document.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Emphasis { span, content, .. }
                | Inline::Strong { span, content, .. } = inline
                {
                    spans.push((span.start..span.end, content.start..content.end));
                }
            }
        }
    }
    spans
}

fn show_spans(spans: &[(Range<usize>, Range<usize>)]) -> String {
    if spans.is_empty() {
        return "-".to_owned();
    }
    spans
        .iter()
        .map(|(span, content)| {
            format!(
                "{}:{}:{}:{}",
                span.start, span.end, content.start, content.end
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn show_range(r: Result<Range<usize>, PositionError>) -> String {
    match r {
        Ok(r) => format!("OK {}:{}", r.start, r.end),
        Err(_) => "NONE".to_owned(),
    }
}

const PIECES: &[&str] = &[
    "_",
    "__",
    "*",
    "**",
    "x",
    "yz",
    "\u{e9}",
    "e\u{301}",
    "\u{301}",
    "\u{1f642}",
    "\u{1f44d}\u{1f3fd}",
    " ",
    ".",
    "(",
    ")",
    "`",
    "[",
    "](u)",
    "\n",
    "\n> ",
    "\n- ",
    "\n  ",
    "\r\n",
    "> ",
    "- ",
    "# ",
];

const SMALL_PIECES: &[&str] = &["_", "*", "a", "\u{e9}", "\u{301}", " ", "`", "\n"];

const CURATED: &[&str] = &[
    "_italic_",
    "__bold__",
    "___both___",
    "_two words_",
    "snake_case",
    "foo_bar_baz",
    "_snake_case_",
    "__init__",
    "_italic_.",
    "(_x_)",
    "[_x_](u)",
    "# _h_",
    "> _q_",
    "- [ ] _t_",
    "a\n_b_",
    "_two\nwords_",
    "`_x_`",
    "_foo",
    "*italic*",
    "*_x_*",
    "_a_ snake_case",
    "`__init__`",
    "_\u{e9}_",
    "_\u{1f642}_",
    "\u{e9}_x_",
    "\u{e9} _xy_",
    "_e\u{301}_",
    "_\u{301}x_",
    "> _two\n> words_",
    "- _two\n  words_ end",
    "1. **bold\n   _nested_ here**",
    "> - _deep\n>   item_",
    "*a _b_ c*",
    "**_x_** and __*y*__",
    "_a_\r\n_b_\r\n",
    "x\n\n_para_\n",
];

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

const DELIMITERS: &[&str] = &["_", "*", "__", "**", "___"];

const FILLERS: &[&str] = &[
    "x",
    "yz",
    "\u{e9}",
    "e\u{301}",
    "\u{301}",
    "\u{1f642}",
    " ",
    "_",
    ".",
    "`c`",
    "[l](u)",
    "\n",
    "\n> ",
    "\n  ",
];

fn filler(rng: &mut Lcg) -> String {
    (0..rng.below(4))
        .map(|_| FILLERS[rng.below(FILLERS.len())])
        .collect()
}

fn emphasised(rng: &mut Lcg, depth: usize) -> String {
    let delimiter = DELIMITERS[rng.below(DELIMITERS.len())];
    let inner = if depth > 0 && rng.below(2) == 0 {
        emphasised(rng, depth - 1)
    } else {
        String::new()
    };
    let word = ["w", "\u{e9}", "\u{1f642}", "\u{301}a"][rng.below(4)];
    format!(
        "{delimiter}{word}{}{inner}{}{word}{delimiter}",
        filler(rng),
        filler(rng)
    )
}

fn documents() -> Vec<String> {
    let mut docs: Vec<String> = CURATED.iter().map(|s| (*s).to_owned()).collect();
    let mut frontier = vec![String::new()];
    for _ in 0..4 {
        frontier = frontier
            .iter()
            .flat_map(|prefix| SMALL_PIECES.iter().map(move |p| format!("{prefix}{p}")))
            .collect();
        docs.extend(frontier.iter().cloned());
    }
    let mut rng = Lcg(0x5eed_0131);
    for _ in 0..3000 {
        let len = 1 + rng.below(14);
        docs.push((0..len).map(|_| PIECES[rng.below(PIECES.len())]).collect());
    }
    for _ in 0..3000 {
        let prefix = ["", "> ", "- ", "# ", "1. ", "x ", "(", "\u{e9}"][rng.below(8)];
        docs.push(format!(
            "{prefix}{}{}{}",
            emphasised(&mut rng, 2),
            filler(&mut rng),
            [")", ".", "", " end"][rng.below(4)]
        ));
    }
    docs
}

#[derive(Default)]
struct Coverage {
    with_spans: usize,
    nested: usize,
    off_boundary_edge: usize,
    multi_line: usize,
    non_contiguous: usize,
    delimiter_clicks: usize,
}

fn note_coverage(
    coverage: &mut Coverage,
    buf: &TextBuffer,
    spans: &[(Range<usize>, Range<usize>)],
) {
    if spans.is_empty() {
        return;
    }
    coverage.with_spans += 1;
    if spans.iter().any(|(outer, _)| {
        spans.iter().any(|(inner, _)| {
            inner != outer && outer.start <= inner.start && inner.end <= outer.end
        })
    }) {
        coverage.nested += 1;
    }
    if spans.iter().any(|(span, content)| {
        [span.start, content.start, content.end, span.end]
            .iter()
            .any(|&o| !buf.is_grapheme_boundary(o))
    }) {
        coverage.off_boundary_edge += 1;
    }
    let line_of = |o: usize| buf.line_column(o).expect("in bounds").0;
    if spans
        .iter()
        .any(|(span, _)| line_of(span.start) != line_of(span.end))
    {
        coverage.multi_line += 1;
        let text = buf.text();
        if spans.iter().any(|(span, _)| {
            text[span.clone()]
                .split('\n')
                .skip(1)
                .any(|line| line.starts_with([' ', '>']))
        }) {
            coverage.non_contiguous += 1;
        }
    }
}

#[test]
#[ignore = "builds and queries the Lean anthology-vim-model"]
fn emphasis_word_matches_lean_model() {
    let mut oracle = LeanOracle::spawn();
    let mut coverage = Coverage::default();
    let docs = documents();
    for text in &docs {
        let buf = loaded(text);
        let document = parse(text);
        let spans = emphasis_spans(&document);
        note_coverage(&mut coverage, &buf, &spans);
        let lines = classed_lines(&buf);
        let shown = show_spans(&spans);
        for at in 0..=text.len() + 1 {
            let query = format!("EMPHWORD {lines} {shown} {at}");
            let rust = emphasis_word_at(&buf, &document, at);
            if let Ok(word) = &rust
                && spans.iter().any(|(span, content)| {
                    (span.start..content.start).contains(&word.start)
                        || (content.end..span.end).contains(&word.start)
                })
            {
                coverage.delimiter_clicks += 1;
            }
            assert_eq!(show_range(rust), oracle.ask(&query), "{query} {text:?}");
        }
    }
    assert!(coverage.with_spans >= 2000, "{}", coverage.with_spans);
    assert!(coverage.nested >= 300, "{}", coverage.nested);
    assert!(
        coverage.off_boundary_edge >= 100,
        "{}",
        coverage.off_boundary_edge
    );
    assert!(coverage.multi_line >= 200, "{}", coverage.multi_line);
    assert!(coverage.non_contiguous >= 50, "{}", coverage.non_contiguous);
    assert!(
        coverage.delimiter_clicks >= 5000,
        "{}",
        coverage.delimiter_clicks
    );
}
