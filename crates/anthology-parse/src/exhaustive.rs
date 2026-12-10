use std::collections::BTreeMap;

use crate::conformance::comrak_verdict;
use crate::differential::{Verdict, pulldown_verdict};
use crate::{Edit, parse, reparse};

const ALPHABET: &[&str] = &[
    "", "x", "- x", "-", "1. x", "> x", ">", "    x", "\tx", "  x", "```", "````", "~~~", "~~~~",
    "$$", "$$ x", "x $$", "$$$$", "\\$$", "===", "---", "# h", "<pre>", "</pre>", "<!--", "-->",
    "<div>", "</div>", "<x-y>", "</x-y>", "[b]:", "/u", "\"t\"",
];

#[derive(Clone, Copy)]
enum Wrap {
    Plain,
    Quote,
    Item,
}

const WRAPS: [Wrap; 3] = [Wrap::Plain, Wrap::Quote, Wrap::Item];

fn render(lines: &[usize], wrap: Wrap) -> String {
    let mut out = String::new();
    for (i, &l) in lines.iter().enumerate() {
        match wrap {
            Wrap::Plain => {}
            Wrap::Quote => out.push_str("> "),
            Wrap::Item => out.push_str(if i == 0 { "- " } else { "  " }),
        }
        out.push_str(ALPHABET[l]);
        out.push('\n');
    }
    out
}

fn minimal_edit(old: &str, new: &str) -> Edit {
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let prefix = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let room = a.len().min(b.len()) - prefix;
    let suffix = a
        .iter()
        .rev()
        .zip(b.iter().rev())
        .take(room)
        .take_while(|(x, y)| x == y)
        .count();
    Edit {
        start: prefix,
        old_end: a.len() - suffix,
        new_end: b.len() - suffix,
    }
}

#[derive(Default)]
struct Tally {
    documents: usize,
    pulldown: usize,
    pulldown_agree: usize,
    comrak: usize,
    comrak_agree: usize,
    reparses: usize,
    classes: BTreeMap<&'static str, usize>,
    failures: Vec<String>,
}

impl Tally {
    fn record(&mut self, verdict: Verdict, agree: fn(&mut Self)) {
        match verdict {
            Verdict::Agree => agree(self),
            Verdict::Diverge(class) => *self.classes.entry(class).or_default() += 1,
            Verdict::Mismatch(m) => self.failures.push(m),
        }
    }

    fn merge(&mut self, other: Self) {
        self.documents += other.documents;
        self.pulldown += other.pulldown;
        self.pulldown_agree += other.pulldown_agree;
        self.comrak += other.comrak;
        self.comrak_agree += other.comrak_agree;
        self.reparses += other.reparses;
        for (k, v) in other.classes {
            *self.classes.entry(k).or_default() += v;
        }
        self.failures.extend(other.failures);
    }
}

fn check_oracles(text: &str, tally: &mut Tally) {
    tally.documents += 1;
    tally.comrak += 1;
    tally.record(comrak_verdict(text), |t| t.comrak_agree += 1);
    if !text.contains("$$") {
        tally.pulldown += 1;
        tally.record(pulldown_verdict(text), |t| t.pulldown_agree += 1);
    }
}

fn edits(lines: &[usize]) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for i in 0..lines.len() {
        for a in 0..ALPHABET.len() {
            if a != lines[i] {
                let mut next = lines.to_vec();
                next[i] = a;
                out.push(next);
            }
        }
        let mut next = lines.to_vec();
        next.remove(i);
        out.push(next);
    }
    for i in 0..=lines.len() {
        for a in 0..ALPHABET.len() {
            let mut next = lines.to_vec();
            next.insert(i, a);
            out.push(next);
        }
    }
    out
}

fn check_reparse(lines: &[usize], wrap: Wrap, tally: &mut Tally) {
    let old = render(lines, wrap);
    let previous = parse(&old);
    for next in edits(lines) {
        let new = render(&next, wrap);
        let edit = minimal_edit(&old, &new);
        tally.reparses += 1;
        let ok = reparse(&previous, &new, edit).is_ok_and(|r| r.document == parse(&new));
        if !ok {
            tally
                .failures
                .push(format!("reparse {old:?} -> {new:?} with {edit:?}"));
        }
    }
}

fn sequences(len: usize, first: usize) -> impl Iterator<Item = Vec<usize>> {
    let n = ALPHABET.len();
    let rest = len - 1;
    (0..n.pow(u32::try_from(rest).expect("the line count is small"))).map(move |mut k| {
        let mut lines = vec![first];
        for _ in 0..rest {
            lines.push(k % n);
            k /= n;
        }
        lines
    })
}

fn parse_env_usize(name: &str, var: Result<String, std::env::VarError>, default: usize) -> usize {
    match var {
        Err(std::env::VarError::NotPresent) => default,
        Ok(v) => match v.parse() {
            Ok(0) => panic!(
                "{name}=0 would run nothing or leave a part of the check out; it is 1 or more"
            ),
            Ok(n) => n,
            Err(e) => panic!("{name}={v:?} is not a usize: {e}"),
        },
        Err(e) => panic!("{name} is not a usize: {e}"),
    }
}

fn env_usize(name: &str, default: usize) -> usize {
    test_knobs::check();
    parse_env_usize(name, std::env::var(name), default)
}

fn run(max_lines: usize, max_reparse_lines: usize) -> Tally {
    let threads = env_usize("ANTHOLOGY_THREADS", 4);
    let mut total = Tally::default();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|w| {
                scope.spawn(move || {
                    let mut tally = Tally::default();
                    for first in (0..ALPHABET.len()).filter(|f| f % threads == w) {
                        for len in 1..=max_lines {
                            for lines in sequences(len, first) {
                                for wrap in WRAPS {
                                    check_oracles(&render(&lines, wrap), &mut tally);
                                    if len <= max_reparse_lines {
                                        check_reparse(&lines, wrap, &mut tally);
                                    }
                                }
                            }
                        }
                    }
                    tally
                })
            })
            .collect();
        for w in workers {
            total.merge(w.join().expect("a worker thread finishes"));
        }
    });
    total
}

#[test]
#[ignore = "minutes in release; run with --release -- --ignored"]
fn every_short_document_matches_the_oracles_and_reparses_like_parse() {
    let max_lines = env_usize("ANTHOLOGY_EXHAUSTIVE_LINES", 4);
    let max_reparse_lines = env_usize("ANTHOLOGY_EXHAUSTIVE_REPARSE_LINES", 3);
    let started = std::time::Instant::now();
    let mut tally = run(max_lines, max_reparse_lines);
    println!(
        "alphabet {} lines, up to {max_lines} lines in {} wraps, reparse up to {max_reparse_lines} lines: {} documents, comrak {} ({} agree), pulldown {} ({} agree), {} reparses, {:?}",
        ALPHABET.len(),
        WRAPS.len(),
        tally.documents,
        tally.comrak,
        tally.comrak_agree,
        tally.pulldown,
        tally.pulldown_agree,
        tally.reparses,
        started.elapsed()
    );
    for (class, count) in &tally.classes {
        println!("{count:>9}  {class}");
    }
    tally.failures.sort_by_key(String::len);
    let shown: Vec<&String> = tally.failures.iter().take(25).collect();
    assert!(
        tally.failures.is_empty(),
        "{} unexplained disagreements; smallest:\n{}",
        tally.failures.len(),
        shown
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
}

fn line_texts(lines: &[usize], wrap: Wrap) -> Vec<String> {
    render(lines, wrap).lines().map(str::to_owned).collect()
}

#[test]
#[ignore = "test, not a proof: needs the Lean toolchain; run with --release -- --ignored"]
fn every_short_document_steps_through_the_lean_model_states() {
    let max_lines = env_usize("ANTHOLOGY_GATE_B_LINES", 4);
    let chunk = env_usize("ANTHOLOGY_GATE_B_CHUNK", 200_000);
    let started = std::time::Instant::now();
    let model = crate::lean_diff::build_model();
    let mut traces = 0usize;
    let mut steps = 0usize;
    let mut failures = Vec::new();
    let mut questions = Vec::with_capacity(chunk);
    let mut expected = Vec::with_capacity(chunk);
    let flush =
        |questions: &mut Vec<String>, expected: &mut Vec<String>, failures: &mut Vec<String>| {
            let answers = crate::lean_diff::ask_with(&model, questions);
            assert_eq!(answers.len(), questions.len());
            for ((q, e), a) in questions.iter().zip(expected.iter()).zip(&answers) {
                if a.trim_end() != e {
                    failures.push(format!("{q}\n  lean {a}\n  rust {e}"));
                }
            }
            questions.clear();
            expected.clear();
        };
    for first in 0..ALPHABET.len() {
        for lines in sequences(max_lines, first) {
            for wrap in WRAPS {
                let texts = line_texts(&lines, wrap);
                questions.push(crate::lean_diff::state_question(&texts));
                expected.push(crate::lean_diff::state_trace(&texts));
                traces += 1;
                steps += texts.len();
                if questions.len() == chunk {
                    flush(&mut questions, &mut expected, &mut failures);
                }
            }
        }
    }
    flush(&mut questions, &mut expected, &mut failures);
    println!(
        "gate B: {traces} documents of {max_lines} lines in {} wraps, {steps} line states compared with the Lean model, {:?}",
        WRAPS.len(),
        started.elapsed()
    );
    assert!(
        failures.is_empty(),
        "{} state traces differ; first:\n{}",
        failures.len(),
        failures
            .iter()
            .take(10)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}

enum Expect {
    Agree,
    Diverge(&'static str),
    NotCompared,
}

const TRIAGED: &[(&str, Expect, Expect)] = &[
    (" </pre>        ", Expect::Agree, Expect::Agree),
    (
        "- x\n>\t1.\n",
        Expect::Diverge("garbled list marker"),
        Expect::Agree,
    ),
    ("   $$\n```\n  ```\n", Expect::NotCompared, Expect::Agree),
    (
        ">\t1.\n",
        Expect::Diverge("garbled list marker"),
        Expect::Agree,
    ),
    ("- - \n\n$", Expect::Agree, Expect::Agree),
    ("$$\n- $$\n", Expect::NotCompared, Expect::Diverge("S2")),
    ("-\t\n \t- x\n", Expect::Diverge("span ends"), Expect::Agree),
    (
        "-\n  \n  > x\n",
        Expect::Agree,
        Expect::Diverge("empty item keeps"),
    ),
    (
        "- - x\n</pre>\n",
        Expect::Agree,
        Expect::Diverge("raw-tag end tag"),
    ),
    (
        "- - [b]:\n<x-y>\n",
        Expect::Agree,
        Expect::Diverge("type-7"),
    ),
    (
        "- </pre>\n      \n",
        Expect::Diverge("span ends"),
        Expect::Agree,
    ),
    ("* </a>\n   \n", Expect::Diverge("span ends"), Expect::Agree),
    (
        "---[b]:\n- - [b]:\n===\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    ("> - ```\n  > \n", Expect::Agree, Expect::Agree),
    ("> 1.\n  > \n", Expect::Agree, Expect::Agree),
    ("- $$\n> <!X\n>\n", Expect::NotCompared, Expect::Agree),
    ("> - 1.\n  >\n", Expect::Agree, Expect::Agree),
    (
        "- - x\n<a b=\"c\">\n",
        Expect::Agree,
        Expect::Diverge("type-7"),
    ),
    (" ```[b]:\n    ", Expect::Agree, Expect::Agree),
    ("- x\n<x-y>\n", Expect::Agree, Expect::Diverge("type-7")),
    (
        "- $$\n1. x\n> - x\n  <a b=\"c\">\n",
        Expect::NotCompared,
        Expect::Diverge("type-7"),
    ),
    (
        "- - [b]:\n===\n-->\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    (
        "-\n  \n  $$\n",
        Expect::NotCompared,
        Expect::Diverge("empty item keeps"),
    ),
    (
        "````[b]:\n````\t",
        Expect::Diverge("closing fence followed by a tab"),
        Expect::Agree,
    ),
    ("$$ x\n", Expect::NotCompared, Expect::Diverge("S1")),
    (
        "[b]:\nx\n---\n",
        Expect::Agree,
        Expect::Diverge("after definitions"),
    ),
    ("> x\n<x-y>\n", Expect::Agree, Expect::Diverge("type-7")),
    (
        "- >\n  [b]:\n  x\n",
        Expect::Agree,
        Expect::Diverge("trailing link definitions"),
    ),
    ("<!--\nx\n-->\n", Expect::Agree, Expect::Agree),
    ("#\n", Expect::Agree, Expect::Agree),
    ("a\n<div/>\n", Expect::Agree, Expect::Agree),
    ("a\n<div/x\n", Expect::Agree, Expect::Agree),
    ("<ab/>\n", Expect::Agree, Expect::Agree),
    ("<ab/>x\n", Expect::Agree, Expect::Agree),
    ("<a :b>\n", Expect::Agree, Expect::Agree),
    ("<a b=>\n", Expect::Agree, Expect::Agree),
    ("a\n01. b\n", Expect::Agree, Expect::Agree),
    ("a\n21. b\n", Expect::Agree, Expect::Agree),
    (" - x\n", Expect::Agree, Expect::Agree),
    (
        "[a]: /u\n---\n",
        Expect::Agree,
        Expect::Diverge("after definitions"),
    ),
    ("    a\n      \n    b\n", Expect::Agree, Expect::Agree),
    ("    a\n   \n", Expect::Agree, Expect::Agree),
    ("```\r\n\r\nx\r\n```\r\n", Expect::Agree, Expect::Agree),
    ("```\n  ", Expect::Agree, Expect::Agree),
    (
        " ````[b]:\n\t",
        Expect::Diverge("final tab-only fence line"),
        Expect::Agree,
    ),
    (
        "x\n> /u\n      >\n>===\n",
        Expect::Diverge("after 4 columns read as a quote marker"),
        Expect::Agree,
    ),
    ("x\n> /u\n   >\n>===\n", Expect::Agree, Expect::Agree),
    (
        "2. x\n<a b=\"c\">\n- - [b]:\n===\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("type-7"),
    ),
    (
        ">-\n>\t\n  > \tx\n",
        Expect::Agree,
        Expect::Diverge("empty item keeps"),
    ),
    ("> -\n> \n>     x\n", Expect::Agree, Expect::Agree),
    (
        "- [b]:\n===\n<a b=\"c\">\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("type-7"),
    ),
    (
        "- > [b]:\n  ===\n  > -\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    (
        "-\t[b]:\n===\n\n\n    $",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("second blank line"),
    ),
    (
        "- [b]: /u\n\n\n  x\n",
        Expect::Agree,
        Expect::Diverge("second blank line"),
    ),
    ("- [b]: /u\n\n  x\n", Expect::Agree, Expect::Agree),
    ("- a\n\n\n  x\n", Expect::Agree, Expect::Agree),
    (
        "- - [b]:\n===\n    ---\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("setext-like line after definitions"),
    ),
    (
        "- [b]:\n===\n \t---\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("setext-like line after definitions"),
    ),
    (
        "  > > x\n  >     >\n> > -\n",
        Expect::Diverge("after 4 columns read as a quote marker"),
        Expect::Agree,
    ),
    ("  > > x\n  >    >\n> > -\n", Expect::Agree, Expect::Agree),
    (
        "---[b]:\n> > - [b]:\n  > \t> $",
        Expect::Diverge("space then tab before > read as a quote"),
        Expect::Agree,
    ),
    (
        ">[b]:\n  ===\n>-\n[b]:\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Agree,
    ),
    (
        " - - 0. \n\n---\n> a\nlazy\n    >\n> - ",
        Expect::Diverge("after 4 columns read as a quote marker"),
        Expect::Agree,
    ),
    (
        "> > [b]:\n  > <a b=\"c\">\n[b]:\n===\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("type-7"),
    ),
    ("   >  \t- ", Expect::Diverge("partial tab"), Expect::Agree),
    (
        "-\t[b]:\n===\n\n\n    x",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("second blank line"),
    ),
    (
        "- \t[b]:\n===\n      -\n<x-y>\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n -\t[b]:\n===\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "- > -\n \t- x\n</a>\n",
        Expect::Diverge("span ends"),
        Expect::Diverge("type-7"),
    ),
    (
        ">\t- x\n</a>\n",
        Expect::Diverge("garbled list marker"),
        Expect::Diverge("type-7"),
    ),
    (
        "- > \n- \t\n \t*\n   [b]: /u\n",
        Expect::Diverge("span ends"),
        Expect::Diverge("trailing link definitions"),
    ),
    (
        ">\t*\n- - *\n  [b]: /u\n",
        Expect::Diverge("garbled list marker"),
        Expect::Diverge("trailing link definitions"),
    ),
    (
        "[b\nc]: /u\n---\n1.\n\n",
        Expect::Agree,
        Expect::Diverge("setext-like line after definitions"),
    ),
    (
        "1.  [b]:\n===\n<a b=\"c\">\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("type-7"),
    ),
    (
        "* [b]: /u\n  ---\n>\t-\n",
        Expect::Diverge("garbled list marker"),
        Expect::Diverge("setext-like line after definitions"),
    ),
    (
        "-\t    \\[e]: /u\n\r\n\t[b]:\n===\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("trailing link definitions"),
    ),
    (
        "10) [b]:\n===\n>\t===\n- [b]: /u\n \t---\n> > ---\n",
        Expect::Diverge("lazy setext-like"),
        Expect::Diverge("setext-like line after definitions"),
    ),
    (
        "- - [b]:\n/u\n\n\n    - 2) \n\n```",
        Expect::Agree,
        Expect::Diverge("second blank line"),
    ),
    (
        "- \t[b]:\n===\n      -\n<x-y>\nx\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n 10) [b]:\n===\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    ("> a\n10) b\n", Expect::Agree, Expect::Agree),
    (
        "- \t[b]:\n===\n      -\n<x-y>\n===\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n\n-\t[b]:\n===\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        ">\n\n- a\nlazy\n<x-y>\r\n>>  > 10) [b]:\n===\n    lazy\n    <div>    >\n    >\n&amp;",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "\\[e]: /u\n>[b]:\n/u\n[b]:\n===\n<x-y>\r\n-->> a\nlazy\n[a]: /u",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "$-\n\t?>]]>-\n<a\n(t)-\tlazy\n---0. \n\n*\n\t[b]:\n===\n\n\n    >\n> - lazy\n[b\nc]: /u\n> - > </div>```> -     >\n    \n\n  > *\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "b c---``` x\n- > \r\n> a\nlazy\n</style> \"t\"</pre>[b]:\n/u\n'multi\nline'\n      >     >\n  > ---\n>\n\n[b\nc]: /u\n[c]: <u v> 't'\n\n\\[e]: /u\n]]>~~~~~~~- > #&amp;- - [b]:\n/u\n    >\n> - <!--<table>[b]:\n/u\n'multi\nline'\n> - ",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "---\n-\n0. <a\n\\[e]: /u\n===\n0. [b]:\n===\n <a href=\"x\">\r\n\\[e]: /u\n```&amp;<![CDATA[~~~~",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        ">[b]:\n===\n  > ===\n   </script>\n> > (t)\n- \t\n    x\n-\t<!--\n- > [a]: /u\n- \t<![CDATA[\n-\tc]: /u\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "- > <a b=\"c\">\n10) ```\n  > x\n10) \tx\n> [b]:\n===\n>\t-\n\t[b]: /u\n10) ===\n</script>\n  * * *\n- - x\n> - 2. x\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "- ~~~\n>\t[b]:\n===\n1. ?>\n\n    (t)\n  <a b=\"c\">\n     x\n   ]]>\n\t===\n* \tx\n>\n* * *\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "-\t\tx\n    [a]: /u\n> > *\n> [b]:\n===\n> -\n(t)\n   \"t\"\n><div>\n> - \tx\n* \n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "10) x\n1. \"t\"\n> -->\n1. ]]>\nline'\n- - [b]:\n===\n\t===\n</script>\n> - line'\n* \n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        "(t)\n  *\n- \t[b]:\n===\n      -\n<x-y>\n1. *\n>```\n  > -->\n\t<div>\n````\n> /u\n",
        Expect::Diverge("hand-checked"),
        Expect::Diverge("hand-checked"),
    ),
    (
        ">[b]: /u\n  'multi\n>     ]]>\n  ===\n>     line'\n10) <?\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "- > 'multi\n- [b]: /u\n- \t[a]: /u\n      'multi\n  ===\nline'\n- - 2. x\n-\t*\n\t(t)\n- > ]]>\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "- > [b]: /u\n  'multi\n\t===\n  line'\n> ===\n- - ~~~ rs\n>c]: /u\n> - * * *\n10) [b\n  > <a b=\"c\">\n1.  -\n> > 1) x\n- - line'\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "1. -\n-\t[b]:\n    [b]:\n    'multi\n \t    x\n   ===\n \tline'\n-\t>\n-\t\"t\"\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "\t</a>\n+ <x-y>\n> [b]:\n>     ```\n>\t'multi\n===\n  line'\n- > ?>\n> >\n1. /u\n  'multi\n>     x\n- \tc]: /u\n* \"t\"\n> > - x\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "    </a>\n-\tx\n1.  >\n>[b]: /u\n>'multi\n   ===\n>     \tx\n        x\n>\tline'\n  line'\n  # h\n   ```\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
    (
        "    [b\n* [b]: /u\n> > [a]: /u\n   'multi\n   ===\n\t<x-y>\nline'\n    ]]>\n \t<![CDATA[\n10) <div>\n1. ]]>\n10)   x\n10) [b]:\n",
        Expect::Diverge("hand-checked"),
        Expect::Agree,
    ),
];

fn check(name: &str, text: &str, verdict: Verdict, expect: &Expect) -> Option<String> {
    let ok = match (&verdict, expect) {
        (Verdict::Agree, Expect::Agree) => true,
        (Verdict::Diverge(class), Expect::Diverge(key)) => class.contains(key),
        _ => false,
    };
    let shown = match verdict {
        Verdict::Agree => "agree".to_owned(),
        Verdict::Diverge(class) => format!("diverge: {class}"),
        Verdict::Mismatch(m) => format!("mismatch: {m}"),
    };
    (!ok).then(|| format!("{name} on {text:?}: {shown}"))
}

const SPEC_TREES: &[(&str, &str, &str)] = &[
    (
        " ````[b]:\n\t",
        "FT",
        "fence Some(Span { start: 5, end: 9 }) Span { start: 10, end: 11 } [LineSpan { start: 11, end: 11, leftover: 3 }] Span { start: 0, end: 11 }\n",
    ),
    (
        "x\n> /u\n      >\n>===\n",
        "GT",
        "Paragraph Span { start: 0, end: 2 }\nBlockQuote Span { start: 2, end: 20 }\n  h1 Span { start: 4, end: 14 } [Span { start: 4, end: 6 }, Span { start: 13, end: 14 }] Span { start: 4, end: 20 }\n",
    ),
    (
        "2. x\n<a b=\"c\">\n- - [b]:\n===\n",
        "LD+T7",
        "List { ordered: true } Span { start: 0, end: 15 }\n  item d0 Span { start: 0, end: 2 } None Span { start: 0, end: 15 }\n    Paragraph Span { start: 3, end: 15 }\nList { ordered: false } Span { start: 15, end: 28 }\n  item d0 Span { start: 15, end: 16 } None Span { start: 15, end: 28 }\n    List { ordered: false } Span { start: 17, end: 28 }\n      item d1 Span { start: 17, end: 18 } None Span { start: 17, end: 28 }\n",
    ),
    (
        ">-\n>\t\n  > \tx\n",
        "EI",
        "BlockQuote Span { start: 0, end: 13 }\n  List { ordered: false } Span { start: 1, end: 3 }\n    item d0 Span { start: 1, end: 2 } None Span { start: 1, end: 3 }\n  indented Span { start: 11, end: 13 } [Span { start: 11, end: 12 }] Span { start: 11, end: 13 }\n",
    ),
    (
        "- [b]:\n===\n<a b=\"c\">\n",
        "LD+T7",
        "List { ordered: false } Span { start: 0, end: 21 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 21 }\n    Paragraph Span { start: 11, end: 21 }\n",
    ),
    (
        "- > [b]:\n  ===\n  > -\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 21 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 21 }\n    BlockQuote Span { start: 2, end: 21 }\n      Paragraph Span { start: 19, end: 21 }\n",
    ),
    (
        "-\t[b]:\n===\n\n\n    $",
        "LD+DI",
        "List { ordered: false } Span { start: 0, end: 18 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 18 }\n    Paragraph Span { start: 17, end: 18 }\n",
    ),
    (
        "- [b]:\n===\n \t---\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 17 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 17 }\n    ThematicBreak Span { start: 13, end: 17 }\n",
    ),
    (
        "- - [b]:\n===\n    ---\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 21 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 21 }\n    List { ordered: false } Span { start: 2, end: 21 }\n      item d1 Span { start: 2, end: 3 } None Span { start: 2, end: 21 }\n        ThematicBreak Span { start: 17, end: 21 }\n",
    ),
    (
        "  > > x\n  >     >\n> > -\n",
        "GT",
        "BlockQuote Span { start: 0, end: 24 }\n  BlockQuote Span { start: 4, end: 24 }\n    h2 Span { start: 6, end: 17 } [Span { start: 6, end: 7 }, Span { start: 16, end: 17 }] Span { start: 6, end: 24 }\n",
    ),
    (
        "---[b]:\n> > - [b]:\n  > \t> $",
        "GT",
        "Paragraph Span { start: 0, end: 8 }\nBlockQuote Span { start: 8, end: 27 }\n  BlockQuote Span { start: 10, end: 27 }\n    List { ordered: false } Span { start: 12, end: 27 }\n      item d0 Span { start: 12, end: 13 } None Span { start: 12, end: 27 }\n        Paragraph Span { start: 14, end: 27 }\n",
    ),
    (
        ">[b]:\n  ===\n>-\n[b]:\n",
        "LD",
        "BlockQuote Span { start: 0, end: 20 }\n  Paragraph Span { start: 13, end: 20 }\n",
    ),
    (
        " - - 0. \n\n---\n> a\nlazy\n    >\n> - ",
        "GT",
        "List { ordered: false } Span { start: 0, end: 9 }\n  item d0 Span { start: 1, end: 2 } None Span { start: 0, end: 9 }\n    List { ordered: false } Span { start: 3, end: 9 }\n      item d1 Span { start: 3, end: 4 } None Span { start: 3, end: 9 }\n        List { ordered: true } Span { start: 5, end: 9 }\n          item d2 Span { start: 5, end: 7 } None Span { start: 5, end: 9 }\nThematicBreak Span { start: 10, end: 14 }\nBlockQuote Span { start: 14, end: 33 }\n  h2 Span { start: 16, end: 28 } [Span { start: 16, end: 17 }, Span { start: 18, end: 22 }, Span { start: 27, end: 28 }] Span { start: 16, end: 33 }\n",
    ),
    (
        "> > [b]:\n  > <a b=\"c\">\n[b]:\n===\n",
        "LD+T7",
        "BlockQuote Span { start: 0, end: 32 }\n  BlockQuote Span { start: 2, end: 32 }\n",
    ),
    (
        "   >  \t- ",
        "PT",
        "BlockQuote Span { start: 0, end: 9 }\n  List { ordered: false } Span { start: 5, end: 9 }\n    item d0 Span { start: 7, end: 8 } None Span { start: 5, end: 9 }\n",
    ),
    (
        "- \t[b]:\n===\n      -\n<x-y>\n",
        "LD+T7",
        "List { ordered: false } Span { start: 0, end: 26 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 26 }\n    Paragraph Span { start: 18, end: 26 }\n",
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n -\t[b]:\n===\n",
        "LD+T7",
        "BlockQuote Span { start: 0, end: 23 }\n  Paragraph Span { start: 2, end: 23 }\nList { ordered: false } Span { start: 23, end: 35 }\n  item d0 Span { start: 24, end: 25 } None Span { start: 23, end: 35 }\n",
    ),
    (
        "- > -\n \t- x\n</a>\n",
        "both: span ends / type-7",
        "List { ordered: false } Span { start: 0, end: 17 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 17 }\n    BlockQuote Span { start: 2, end: 6 }\n      List { ordered: false } Span { start: 4, end: 6 }\n        item d1 Span { start: 4, end: 5 } None Span { start: 4, end: 6 }\n    List { ordered: false } Span { start: 7, end: 17 }\n      item d1 Span { start: 8, end: 9 } None Span { start: 7, end: 17 }\n        Paragraph Span { start: 10, end: 17 }\n",
    ),
    (
        ">\t- x\n</a>\n",
        "both: garbled list marker / type-7",
        "BlockQuote Span { start: 0, end: 11 }\n  List { ordered: false } Span { start: 1, end: 11 }\n    item d0 Span { start: 2, end: 3 } None Span { start: 1, end: 11 }\n      Paragraph Span { start: 4, end: 11 }\n",
    ),
    (
        "- > \n- \t\n \t*\n   [b]: /u\n",
        "both: span ends / trailing link definitions",
        "List { ordered: false } Span { start: 0, end: 24 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 5 }\n    BlockQuote Span { start: 2, end: 5 }\n  item d0 Span { start: 5, end: 6 } None Span { start: 5, end: 24 }\n    List { ordered: false } Span { start: 10, end: 13 }\n      item d1 Span { start: 11, end: 12 } None Span { start: 10, end: 13 }\n",
    ),
    (
        ">\t*\n- - *\n  [b]: /u\n",
        "both: garbled list marker / trailing link definitions",
        "BlockQuote Span { start: 0, end: 4 }\n  List { ordered: false } Span { start: 1, end: 4 }\n    item d0 Span { start: 2, end: 3 } None Span { start: 1, end: 4 }\nList { ordered: false } Span { start: 4, end: 20 }\n  item d0 Span { start: 4, end: 5 } None Span { start: 4, end: 20 }\n    List { ordered: false } Span { start: 6, end: 10 }\n      item d1 Span { start: 6, end: 7 } None Span { start: 6, end: 10 }\n        List { ordered: false } Span { start: 8, end: 10 }\n          item d2 Span { start: 8, end: 9 } None Span { start: 8, end: 10 }\n",
    ),
    (
        "[b\nc]: /u\n---\n1.\n\n",
        "comrak: setext-like line after definitions",
        "LinkDefinitions Span { start: 0, end: 10 }\nThematicBreak Span { start: 10, end: 14 }\nList { ordered: true } Span { start: 14, end: 17 }\n  item d0 Span { start: 14, end: 16 } None Span { start: 14, end: 17 }\n",
    ),
    (
        "1.  [b]:\n===\n<a b=\"c\">\n",
        "both: lazy setext-like / type-7",
        "List { ordered: true } Span { start: 0, end: 23 }\n  item d0 Span { start: 0, end: 2 } None Span { start: 0, end: 23 }\n    Paragraph Span { start: 13, end: 23 }\n",
    ),
    (
        "* [b]: /u\n  ---\n>\t-\n",
        "both: garbled list marker / setext-like line after definitions",
        "List { ordered: false } Span { start: 0, end: 16 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 16 }\n    ThematicBreak Span { start: 12, end: 16 }\nBlockQuote Span { start: 16, end: 20 }\n  List { ordered: false } Span { start: 17, end: 20 }\n    item d0 Span { start: 18, end: 19 } None Span { start: 17, end: 20 }\n",
    ),
    (
        "-\t    \\[e]: /u\n\r\n\t[b]:\n===\n",
        "both: lazy setext-like / trailing link definitions",
        "List { ordered: false } Span { start: 0, end: 27 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 27 }\n    indented Span { start: 4, end: 15 } [Span { start: 4, end: 14 }] Span { start: 4, end: 15 }\n",
    ),
    (
        "10) [b]:\n===\n>\t===\n- [b]: /u\n \t---\n> > ---\n",
        "both: lazy setext-like / setext-like line after definitions",
        "List { ordered: true } Span { start: 0, end: 13 }\n  item d0 Span { start: 0, end: 3 } None Span { start: 0, end: 13 }\nBlockQuote Span { start: 13, end: 19 }\n  Paragraph Span { start: 15, end: 19 }\nList { ordered: false } Span { start: 19, end: 35 }\n  item d0 Span { start: 19, end: 20 } None Span { start: 19, end: 35 }\n    ThematicBreak Span { start: 31, end: 35 }\nBlockQuote Span { start: 35, end: 43 }\n  BlockQuote Span { start: 37, end: 43 }\n    ThematicBreak Span { start: 39, end: 43 }\n",
    ),
    (
        "- - [b]:\n/u\n\n\n    - 2) \n\n```",
        "comrak: second blank line",
        "List { ordered: false } Span { start: 0, end: 24 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 24 }\n    List { ordered: false } Span { start: 2, end: 24 }\n      item d1 Span { start: 2, end: 3 } None Span { start: 2, end: 24 }\n        List { ordered: false } Span { start: 18, end: 24 }\n          item d2 Span { start: 18, end: 19 } None Span { start: 18, end: 24 }\n            List { ordered: true } Span { start: 20, end: 24 }\n              item d3 Span { start: 20, end: 22 } None Span { start: 20, end: 24 }\nfence None Span { start: 28, end: 28 } [] Span { start: 25, end: 28 }\n",
    ),
    (
        "- \t[b]:\n===\n      -\n<x-y>\nx\n",
        "LD+T7",
        "List { ordered: false } Span { start: 0, end: 28 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 28 }\n    Paragraph Span { start: 18, end: 28 }\n",
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n 10) [b]:\n===\n",
        "LD",
        "BlockQuote Span { start: 0, end: 23 }\n  Paragraph Span { start: 2, end: 23 }\nList { ordered: true } Span { start: 23, end: 37 }\n  item d0 Span { start: 24, end: 27 } None Span { start: 23, end: 37 }\n",
    ),
    (
        "> a\n10) b\n",
        "lazy line and list interruption ruling",
        "BlockQuote Span { start: 0, end: 4 }\n  Paragraph Span { start: 2, end: 4 }\nList { ordered: true } Span { start: 4, end: 10 }\n  item d0 Span { start: 4, end: 7 } None Span { start: 4, end: 10 }\n    Paragraph Span { start: 8, end: 10 }\n",
    ),
    (
        "- \t[b]:\n===\n      -\n<x-y>\n===\n",
        "LD+T7",
        "List { ordered: false } Span { start: 0, end: 30 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 30 }\n    Paragraph Span { start: 18, end: 30 }\n",
    ),
    (
        "> a\nlazy\n<a href=\"x\">\r\n\n-\t[b]:\n===\n",
        "LD",
        "BlockQuote Span { start: 0, end: 23 }\n  Paragraph Span { start: 2, end: 23 }\nList { ordered: false } Span { start: 24, end: 35 }\n  item d0 Span { start: 24, end: 25 } None Span { start: 24, end: 35 }\n",
    ),
    (
        ">\n\n- a\nlazy\n<x-y>\r\n>>  > 10) [b]:\n===\n    lazy\n    <div>    >\n    >\n&amp;",
        "LD+T7",
        "BlockQuote Span { start: 0, end: 2 }\nList { ordered: false } Span { start: 3, end: 19 }\n  item d0 Span { start: 3, end: 4 } None Span { start: 3, end: 19 }\n    Paragraph Span { start: 5, end: 19 }\nBlockQuote Span { start: 19, end: 73 }\n  BlockQuote Span { start: 20, end: 73 }\n    BlockQuote Span { start: 23, end: 73 }\n      List { ordered: true } Span { start: 25, end: 73 }\n        item d0 Span { start: 25, end: 28 } None Span { start: 25, end: 73 }\n          Paragraph Span { start: 42, end: 73 }\n",
    ),
    (
        "\\[e]: /u\n>[b]:\n/u\n[b]:\n===\n<x-y>\r\n-->> a\nlazy\n[a]: /u",
        "LD+T7",
        "Paragraph Span { start: 0, end: 9 }\nBlockQuote Span { start: 9, end: 53 }\n  Paragraph Span { start: 27, end: 53 }\n",
    ),
    (
        "$-\n\t?>]]>-\n<a\n(t)-\tlazy\n---0. \n\n*\n\t[b]:\n===\n\n\n    >\n> - lazy\n[b\nc]: /u\n> - > </div>```> -     >\n    \n\n  > *\n",
        "LD+DI",
        "Paragraph Span { start: 0, end: 31 }\nList { ordered: false } Span { start: 32, end: 52 }\n  item d0 Span { start: 32, end: 33 } None Span { start: 32, end: 52 }\n    BlockQuote Span { start: 50, end: 52 }\nBlockQuote Span { start: 52, end: 96 }\n  List { ordered: false } Span { start: 54, end: 96 }\n    item d0 Span { start: 54, end: 55 } None Span { start: 54, end: 71 }\n      Paragraph Span { start: 56, end: 71 }\n    item d0 Span { start: 73, end: 74 } None Span { start: 73, end: 96 }\n      BlockQuote Span { start: 75, end: 96 }\n        Html Span { start: 77, end: 96 }\nBlockQuote Span { start: 102, end: 108 }\n  List { ordered: false } Span { start: 106, end: 108 }\n    item d0 Span { start: 106, end: 107 } None Span { start: 106, end: 108 }\n",
    ),
    (
        "b c---``` x\n- > \r\n> a\nlazy\n</style> \"t\"</pre>[b]:\n/u\n'multi\nline'\n      >     >\n  > ---\n>\n\n[b\nc]: /u\n[c]: <u v> 't'\n\n\\[e]: /u\n]]>~~~~~~~- > #&amp;- - [b]:\n/u\n    >\n> - <!--<table>[b]:\n/u\n'multi\nline'\n> - ",
        "GT",
        "Paragraph Span { start: 0, end: 12 }\nList { ordered: false } Span { start: 12, end: 18 }\n  item d0 Span { start: 12, end: 13 } None Span { start: 12, end: 18 }\n    BlockQuote Span { start: 14, end: 18 }\nBlockQuote Span { start: 18, end: 90 }\n  h2 Span { start: 20, end: 79 } [Span { start: 20, end: 21 }, Span { start: 22, end: 26 }, Span { start: 27, end: 49 }, Span { start: 50, end: 52 }, Span { start: 53, end: 59 }, Span { start: 60, end: 65 }, Span { start: 72, end: 79 }] Span { start: 20, end: 88 }\nLinkDefinitions Span { start: 91, end: 116 }\nParagraph Span { start: 117, end: 164 }\nBlockQuote Span { start: 164, end: 184 }\n  List { ordered: false } Span { start: 166, end: 184 }\n    item d0 Span { start: 166, end: 167 } None Span { start: 166, end: 184 }\n      Html Span { start: 168, end: 184 }\nParagraph Span { start: 184, end: 200 }\nBlockQuote Span { start: 200, end: 204 }\n  List { ordered: false } Span { start: 202, end: 204 }\n    item d0 Span { start: 202, end: 203 } None Span { start: 202, end: 204 }\n",
    ),
    (
        "---\n-\n0. <a\n\\[e]: /u\n===\n0. [b]:\n===\n <a href=\"x\">\r\n\\[e]: /u\n```&amp;<![CDATA[~~~~",
        "LD+T7",
        "ThematicBreak Span { start: 0, end: 4 }\nList { ordered: false } Span { start: 4, end: 6 }\n  item d0 Span { start: 4, end: 5 } None Span { start: 4, end: 6 }\nList { ordered: true } Span { start: 6, end: 61 }\n  item d0 Span { start: 6, end: 8 } None Span { start: 6, end: 25 }\n    Paragraph Span { start: 9, end: 25 }\n  item d0 Span { start: 25, end: 27 } None Span { start: 25, end: 61 }\n    Paragraph Span { start: 38, end: 61 }\nfence Some(Span { start: 64, end: 82 }) Span { start: 82, end: 82 } [] Span { start: 61, end: 82 }\n",
    ),
    (
        ">[b]:\n===\n  > ===\n   </script>\n> > (t)\n- \t\n    x\n-\t<!--\n- > [a]: /u\n- \t<![CDATA[\n-\tc]: /u\n",
        "LD",
        "BlockQuote Span { start: 0, end: 39 }\n  Paragraph Span { start: 14, end: 31 }\n  BlockQuote Span { start: 33, end: 39 }\n    Paragraph Span { start: 35, end: 39 }\nList { ordered: false } Span { start: 39, end: 90 }\n  item d0 Span { start: 39, end: 40 } None Span { start: 39, end: 49 }\n    Paragraph Span { start: 47, end: 49 }\n  item d0 Span { start: 49, end: 50 } None Span { start: 49, end: 56 }\n    Html Span { start: 51, end: 56 }\n  item d0 Span { start: 56, end: 57 } None Span { start: 56, end: 68 }\n    BlockQuote Span { start: 58, end: 68 }\n  item d0 Span { start: 68, end: 69 } None Span { start: 68, end: 81 }\n    Html Span { start: 71, end: 81 }\n  item d0 Span { start: 81, end: 82 } None Span { start: 81, end: 90 }\n    Paragraph Span { start: 83, end: 90 }\n",
    ),
    (
        "- > <a b=\"c\">\n10) ```\n  > x\n10) \tx\n> [b]:\n===\n>\t-\n\t[b]: /u\n10) ===\n</script>\n  * * *\n- - x\n> - 2. x\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 14 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 14 }\n    BlockQuote Span { start: 2, end: 14 }\n      Html Span { start: 4, end: 14 }\nList { ordered: true } Span { start: 14, end: 22 }\n  item d0 Span { start: 14, end: 17 } None Span { start: 14, end: 22 }\n    fence None Span { start: 22, end: 22 } [] Span { start: 18, end: 22 }\nBlockQuote Span { start: 22, end: 28 }\n  Paragraph Span { start: 26, end: 28 }\nList { ordered: true } Span { start: 28, end: 35 }\n  item d0 Span { start: 28, end: 31 } None Span { start: 28, end: 35 }\n    indented Span { start: 33, end: 35 } [Span { start: 33, end: 34 }] Span { start: 33, end: 35 }\nBlockQuote Span { start: 35, end: 59 }\n  Paragraph Span { start: 48, end: 59 }\nList { ordered: true } Span { start: 59, end: 77 }\n  item d0 Span { start: 59, end: 62 } None Span { start: 59, end: 77 }\n    Paragraph Span { start: 63, end: 77 }\nThematicBreak Span { start: 77, end: 85 }\nList { ordered: false } Span { start: 85, end: 91 }\n  item d0 Span { start: 85, end: 86 } None Span { start: 85, end: 91 }\n    List { ordered: false } Span { start: 87, end: 91 }\n      item d1 Span { start: 87, end: 88 } None Span { start: 87, end: 91 }\n        Paragraph Span { start: 89, end: 91 }\nBlockQuote Span { start: 91, end: 100 }\n  List { ordered: false } Span { start: 93, end: 100 }\n    item d0 Span { start: 93, end: 94 } None Span { start: 93, end: 100 }\n      List { ordered: true } Span { start: 95, end: 100 }\n        item d1 Span { start: 95, end: 97 } None Span { start: 95, end: 100 }\n          Paragraph Span { start: 98, end: 100 }\n",
    ),
    (
        "- ~~~\n>\t[b]:\n===\n1. ?>\n\n    (t)\n  <a b=\"c\">\n     x\n   ]]>\n\t===\n* \tx\n>\n* * *\n",
        "LD+T7",
        "List { ordered: false } Span { start: 0, end: 6 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 6 }\n    fence None Span { start: 6, end: 6 } [] Span { start: 2, end: 6 }\nBlockQuote Span { start: 6, end: 17 }\nList { ordered: true } Span { start: 17, end: 63 }\n  item d0 Span { start: 17, end: 19 } None Span { start: 17, end: 63 }\n    Paragraph Span { start: 20, end: 23 }\n    h1 Span { start: 28, end: 57 } [Span { start: 28, end: 31 }, Span { start: 34, end: 43 }, Span { start: 49, end: 50 }, Span { start: 54, end: 57 }] Span { start: 28, end: 63 }\nList { ordered: false } Span { start: 63, end: 68 }\n  item d0 Span { start: 63, end: 64 } None Span { start: 63, end: 68 }\n    Paragraph Span { start: 66, end: 68 }\nBlockQuote Span { start: 68, end: 70 }\nThematicBreak Span { start: 70, end: 76 }\n",
    ),
    (
        "-\t\tx\n    [a]: /u\n> > *\n> [b]:\n===\n> -\n(t)\n   \"t\"\n><div>\n> - \tx\n* \n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 17 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 17 }\n    indented Span { start: 3, end: 5 } [LineSpan { start: 3, end: 4, leftover: 2 }] Span { start: 3, end: 5 }\nBlockQuote Span { start: 17, end: 63 }\n  BlockQuote Span { start: 19, end: 23 }\n    List { ordered: false } Span { start: 21, end: 23 }\n      item d0 Span { start: 21, end: 22 } None Span { start: 21, end: 23 }\n  Paragraph Span { start: 36, end: 49 }\n  Html Span { start: 50, end: 63 }\nList { ordered: false } Span { start: 63, end: 66 }\n  item d0 Span { start: 63, end: 64 } None Span { start: 63, end: 66 }\n",
    ),
    (
        "10) x\n1. \"t\"\n> -->\n1. ]]>\nline'\n- - [b]:\n===\n\t===\n</script>\n> - line'\n* \n",
        "LD",
        "List { ordered: true } Span { start: 0, end: 6 }\n  item d0 Span { start: 0, end: 3 } None Span { start: 0, end: 6 }\n    Paragraph Span { start: 4, end: 6 }\nList { ordered: true } Span { start: 6, end: 13 }\n  item d0 Span { start: 6, end: 8 } None Span { start: 6, end: 13 }\n    Paragraph Span { start: 9, end: 13 }\nBlockQuote Span { start: 13, end: 19 }\n  Paragraph Span { start: 15, end: 19 }\nList { ordered: true } Span { start: 19, end: 32 }\n  item d0 Span { start: 19, end: 21 } None Span { start: 19, end: 32 }\n    Paragraph Span { start: 22, end: 32 }\nList { ordered: false } Span { start: 32, end: 60 }\n  item d0 Span { start: 32, end: 33 } None Span { start: 32, end: 60 }\n    List { ordered: false } Span { start: 34, end: 60 }\n      item d1 Span { start: 34, end: 35 } None Span { start: 34, end: 60 }\n        Paragraph Span { start: 46, end: 60 }\nBlockQuote Span { start: 60, end: 70 }\n  List { ordered: false } Span { start: 62, end: 70 }\n    item d0 Span { start: 62, end: 63 } None Span { start: 62, end: 70 }\n      Paragraph Span { start: 64, end: 70 }\nList { ordered: false } Span { start: 70, end: 73 }\n  item d0 Span { start: 70, end: 71 } None Span { start: 70, end: 73 }\n",
    ),
    (
        "(t)\n  *\n- \t[b]:\n===\n      -\n<x-y>\n1. *\n>```\n  > -->\n\t<div>\n````\n> /u\n",
        "LD+T7",
        "Paragraph Span { start: 0, end: 8 }\nList { ordered: false } Span { start: 8, end: 34 }\n  item d0 Span { start: 8, end: 9 } None Span { start: 8, end: 34 }\n    Paragraph Span { start: 26, end: 34 }\nList { ordered: true } Span { start: 34, end: 39 }\n  item d0 Span { start: 34, end: 36 } None Span { start: 34, end: 39 }\n    List { ordered: false } Span { start: 37, end: 39 }\n      item d1 Span { start: 37, end: 38 } None Span { start: 37, end: 39 }\nBlockQuote Span { start: 39, end: 52 }\n  fence None Span { start: 44, end: 52 } [Span { start: 48, end: 51 }] Span { start: 40, end: 52 }\nindented Span { start: 53, end: 59 } [Span { start: 53, end: 58 }] Span { start: 52, end: 59 }\nfence None Span { start: 64, end: 69 } [Span { start: 64, end: 68 }] Span { start: 59, end: 69 }\n",
    ),
    (
        ">[b]: /u\n  'multi\n>     ]]>\n  ===\n>     line'\n10) <?\n",
        "LD",
        "BlockQuote Span { start: 0, end: 46 }\nList { ordered: true } Span { start: 46, end: 53 }\n  item d0 Span { start: 46, end: 49 } None Span { start: 46, end: 53 }\n    Html Span { start: 50, end: 53 }\n",
    ),
    (
        "- > 'multi\n- [b]: /u\n- \t[a]: /u\n      'multi\n  ===\nline'\n- - 2. x\n-\t*\n\t(t)\n- > ]]>\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 83 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 11 }\n    BlockQuote Span { start: 2, end: 11 }\n      Paragraph Span { start: 4, end: 11 }\n  item d0 Span { start: 11, end: 12 } None Span { start: 11, end: 21 }\n  item d0 Span { start: 21, end: 22 } None Span { start: 21, end: 57 }\n  item d0 Span { start: 57, end: 58 } None Span { start: 57, end: 66 }\n    List { ordered: false } Span { start: 59, end: 66 }\n      item d1 Span { start: 59, end: 60 } None Span { start: 59, end: 66 }\n        List { ordered: true } Span { start: 61, end: 66 }\n          item d2 Span { start: 61, end: 63 } None Span { start: 61, end: 66 }\n            Paragraph Span { start: 64, end: 66 }\n  item d0 Span { start: 66, end: 67 } None Span { start: 66, end: 75 }\n    List { ordered: false } Span { start: 68, end: 70 }\n      item d1 Span { start: 68, end: 69 } None Span { start: 68, end: 70 }\n    Paragraph Span { start: 71, end: 75 }\n  item d0 Span { start: 75, end: 76 } None Span { start: 75, end: 83 }\n    BlockQuote Span { start: 77, end: 83 }\n      Paragraph Span { start: 79, end: 83 }\n",
    ),
    (
        "- > [b]: /u\n  'multi\n\t===\n  line'\n> ===\n- - ~~~ rs\n>c]: /u\n> - * * *\n10) [b\n  > <a b=\"c\">\n1.  -\n> > 1) x\n- - line'\n",
        "LD",
        "List { ordered: false } Span { start: 0, end: 34 }\n  item d0 Span { start: 0, end: 1 } None Span { start: 0, end: 34 }\n    BlockQuote Span { start: 2, end: 34 }\nBlockQuote Span { start: 34, end: 40 }\n  Paragraph Span { start: 36, end: 40 }\nList { ordered: false } Span { start: 40, end: 51 }\n  item d0 Span { start: 40, end: 41 } None Span { start: 40, end: 51 }\n    List { ordered: false } Span { start: 42, end: 51 }\n      item d1 Span { start: 42, end: 43 } None Span { start: 42, end: 51 }\n        fence Some(Span { start: 48, end: 50 }) Span { start: 51, end: 51 } [] Span { start: 44, end: 51 }\nBlockQuote Span { start: 51, end: 69 }\n  Paragraph Span { start: 52, end: 59 }\n  List { ordered: false } Span { start: 61, end: 69 }\n    item d0 Span { start: 61, end: 62 } None Span { start: 61, end: 69 }\n      ThematicBreak Span { start: 63, end: 69 }\nList { ordered: true } Span { start: 69, end: 76 }\n  item d0 Span { start: 69, end: 72 } None Span { start: 69, end: 76 }\n    Paragraph Span { start: 73, end: 76 }\nBlockQuote Span { start: 76, end: 90 }\n  Html Span { start: 80, end: 90 }\nList { ordered: true } Span { start: 90, end: 96 }\n  item d0 Span { start: 90, end: 92 } None Span { start: 90, end: 96 }\n    List { ordered: false } Span { start: 94, end: 96 }\n      item d1 Span { start: 94, end: 95 } None Span { start: 94, end: 96 }\nBlockQuote Span { start: 96, end: 105 }\n  BlockQuote Span { start: 98, end: 105 }\n    List { ordered: true } Span { start: 100, end: 105 }\n      item d0 Span { start: 100, end: 102 } None Span { start: 100, end: 105 }\n        Paragraph Span { start: 103, end: 105 }\nList { ordered: false } Span { start: 105, end: 115 }\n  item d0 Span { start: 105, end: 106 } None Span { start: 105, end: 115 }\n    List { ordered: false } Span { start: 107, end: 115 }\n      item d1 Span { start: 107, end: 108 } None Span { start: 107, end: 115 }\n        Paragraph Span { start: 109, end: 115 }\n",
    ),
    (
        "1. -\n-\t[b]:\n    [b]:\n    'multi\n \t    x\n   ===\n \tline'\n-\t>\n-\t\"t\"\n",
        "LD",
        "List { ordered: true } Span { start: 0, end: 5 }\n  item d0 Span { start: 0, end: 2 } None Span { start: 0, end: 5 }\n    List { ordered: false } Span { start: 3, end: 5 }\n      item d1 Span { start: 3, end: 4 } None Span { start: 3, end: 5 }\nList { ordered: false } Span { start: 5, end: 65 }\n  item d0 Span { start: 5, end: 6 } None Span { start: 5, end: 55 }\n  item d0 Span { start: 55, end: 56 } None Span { start: 55, end: 59 }\n    BlockQuote Span { start: 57, end: 59 }\n  item d0 Span { start: 59, end: 60 } None Span { start: 59, end: 65 }\n    Paragraph Span { start: 61, end: 65 }\n",
    ),
    (
        "\t</a>\n+ <x-y>\n> [b]:\n>     ```\n>\t'multi\n===\n  line'\n- > ?>\n> >\n1. /u\n  'multi\n>     x\n- \tc]: /u\n* \"t\"\n> > - x\n",
        "LD",
        "indented Span { start: 1, end: 6 } [Span { start: 1, end: 5 }] Span { start: 0, end: 6 }\nList { ordered: false } Span { start: 6, end: 14 }\n  item d0 Span { start: 6, end: 7 } None Span { start: 6, end: 14 }\n    Html Span { start: 8, end: 14 }\nBlockQuote Span { start: 14, end: 52 }\nList { ordered: false } Span { start: 52, end: 59 }\n  item d0 Span { start: 52, end: 53 } None Span { start: 52, end: 59 }\n    BlockQuote Span { start: 54, end: 59 }\n      Paragraph Span { start: 56, end: 59 }\nBlockQuote Span { start: 59, end: 63 }\n  BlockQuote Span { start: 61, end: 63 }\nList { ordered: true } Span { start: 63, end: 78 }\n  item d0 Span { start: 63, end: 65 } None Span { start: 63, end: 78 }\n    Paragraph Span { start: 66, end: 78 }\nBlockQuote Span { start: 78, end: 86 }\n  indented Span { start: 84, end: 86 } [Span { start: 84, end: 85 }] Span { start: 84, end: 86 }\nList { ordered: false } Span { start: 86, end: 96 }\n  item d0 Span { start: 86, end: 87 } None Span { start: 86, end: 96 }\n    Paragraph Span { start: 89, end: 96 }\nList { ordered: false } Span { start: 96, end: 102 }\n  item d0 Span { start: 96, end: 97 } None Span { start: 96, end: 102 }\n    Paragraph Span { start: 98, end: 102 }\nBlockQuote Span { start: 102, end: 110 }\n  BlockQuote Span { start: 104, end: 110 }\n    List { ordered: false } Span { start: 106, end: 110 }\n      item d0 Span { start: 106, end: 107 } None Span { start: 106, end: 110 }\n        Paragraph Span { start: 108, end: 110 }\n",
    ),
    (
        "    </a>\n-\tx\n1.  >\n>[b]: /u\n>'multi\n   ===\n>     \tx\n        x\n>\tline'\n  line'\n  # h\n   ```\n",
        "LD",
        "indented Span { start: 4, end: 9 } [Span { start: 4, end: 8 }] Span { start: 0, end: 9 }\nList { ordered: false } Span { start: 9, end: 13 }\n  item d0 Span { start: 9, end: 10 } None Span { start: 9, end: 13 }\n    Paragraph Span { start: 11, end: 13 }\nList { ordered: true } Span { start: 13, end: 19 }\n  item d0 Span { start: 13, end: 15 } None Span { start: 13, end: 19 }\n    BlockQuote Span { start: 17, end: 19 }\nBlockQuote Span { start: 19, end: 78 }\n  Paragraph Span { start: 72, end: 78 }\nh1 Span { start: 82, end: 83 } [Span { start: 82, end: 83 }] Span { start: 78, end: 84 }\nfence None Span { start: 91, end: 91 } [] Span { start: 84, end: 91 }\n",
    ),
    (
        "    [b\n* [b]: /u\n> > [a]: /u\n   'multi\n   ===\n\t<x-y>\nline'\n    ]]>\n \t<![CDATA[\n10) <div>\n1. ]]>\n10)   x\n10) [b]:\n",
        "LD",
        "indented Span { start: 4, end: 7 } [Span { start: 4, end: 6 }] Span { start: 0, end: 7 }\nList { ordered: false } Span { start: 7, end: 17 }\n  item d0 Span { start: 7, end: 8 } None Span { start: 7, end: 17 }\nBlockQuote Span { start: 17, end: 79 }\n  BlockQuote Span { start: 19, end: 79 }\n    Paragraph Span { start: 63, end: 79 }\nList { ordered: true } Span { start: 79, end: 89 }\n  item d0 Span { start: 79, end: 82 } None Span { start: 79, end: 89 }\n    Html Span { start: 83, end: 89 }\nList { ordered: true } Span { start: 89, end: 96 }\n  item d0 Span { start: 89, end: 91 } None Span { start: 89, end: 96 }\n    Paragraph Span { start: 92, end: 96 }\nList { ordered: true } Span { start: 96, end: 113 }\n  item d0 Span { start: 96, end: 99 } None Span { start: 96, end: 104 }\n    Paragraph Span { start: 102, end: 104 }\n  item d0 Span { start: 104, end: 107 } None Span { start: 104, end: 113 }\n    Paragraph Span { start: 108, end: 113 }\n",
    ),
];

fn without_content_lines(line: &str) -> String {
    match (line.find(" ["), line.rfind("] ")) {
        (Some(a), Some(b)) if a < b => format!("{}{}", &line[..a], &line[b + 1..]),
        _ => line.to_owned(),
    }
}

#[test]
fn hand_checked_texts_parse_to_their_spec_trees() {
    let mut wrong = Vec::new();
    for text in crate::differential::HAND_CHECKED {
        if !SPEC_TREES.iter().any(|(t, _, _)| t == text) {
            wrong.push(format!("{text:?} is hand-checked but has no spec tree"));
        }
    }
    for (text, family, want) in SPEC_TREES {
        if !TRIAGED.iter().any(|(t, _, _)| t == text) {
            wrong.push(format!("{text:?} ({family}) is not triaged"));
        }
        let shown =
            crate::differential::show(text, &crate::differential::strip(&parse(text).blocks()));
        let deviates = crate::conformance::CONTENT_DEVIATIONS
            .iter()
            .any(|(t, _)| t == text);
        let got: String = shown
            .lines()
            .map(|l| {
                l.split_once("} \"")
                    .map_or(l.to_owned(), |(head, _)| format!("{head}}}"))
            })
            .map(|l| {
                if deviates {
                    without_content_lines(&l)
                } else {
                    l
                }
            })
            .map(|l| format!("{l}\n"))
            .collect();
        if got != *want {
            wrong.push(format!("{text:?} ({family}):\n{got}"));
        }
    }
    for (text, spec_lines) in crate::conformance::CONTENT_DEVIATIONS {
        if !SPEC_TREES.iter().any(|(t, _, _)| t == text) {
            continue;
        }
        let ours = crate::conformance::code_lines(&parse(text).blocks(), text);
        if ours.first().is_some_and(|l| l.as_slice() == *spec_lines) {
            wrong.push(format!(
                "{text:?}: code content now matches the spec; drop it from CONTENT_DEVIATIONS and assert its full tree"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_triaged_case_keeps_its_verdict() {
    let mut wrong = Vec::new();
    for (text, pulldown, comrak) in TRIAGED {
        if !matches!(pulldown, Expect::NotCompared) {
            wrong.extend(check("pulldown", text, pulldown_verdict(text), pulldown));
        }
        if !matches!(comrak, Expect::NotCompared) {
            wrong.extend(check("comrak", text, comrak_verdict(text), comrak));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn env_usize_returns_default_when_unset_and_parses_valid_values() {
    assert_eq!(
        parse_env_usize(
            "ANTHOLOGY_GATE_B_LINES",
            Err(std::env::VarError::NotPresent),
            4
        ),
        4
    );
    assert_eq!(
        parse_env_usize("ANTHOLOGY_GATE_B_CHUNK", Ok("200000".to_owned()), 1),
        200_000
    );
    assert_eq!(
        parse_env_usize("ANTHOLOGY_THREADS", Ok("1".to_owned()), 4),
        1
    );
    assert_eq!(env_usize("ANTHOLOGY_TEST_UNSET_ENV_USIZE", 42), 42);
}

#[test]
fn env_usize_refuses_zero_for_every_count() {
    for name in [
        "ANTHOLOGY_THREADS",
        "ANTHOLOGY_EXHAUSTIVE_LINES",
        "ANTHOLOGY_EXHAUSTIVE_REPARSE_LINES",
        "ANTHOLOGY_GATE_B_LINES",
        "ANTHOLOGY_GATE_B_CHUNK",
    ] {
        let zero = std::panic::catch_unwind(|| parse_env_usize(name, Ok("0".to_owned()), 4));
        let payload = zero.expect_err(name);
        assert_eq!(
            payload.downcast_ref::<String>().map(String::as_str),
            Some(
                format!(
                    "{name}=0 would run nothing or leave a part of the check out; it is 1 or more"
                )
                .as_str()
            )
        );
    }
}

#[test]
#[should_panic(expected = "ANTHOLOGY_GATE_B_LINES=\"5x\" is not a usize")]
fn env_usize_panics_on_unparseable_value() {
    parse_env_usize("ANTHOLOGY_GATE_B_LINES", Ok("5x".to_owned()), 4);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_GATE_B_CHUNK=\"\" is not a usize")]
fn env_usize_panics_on_empty_value() {
    parse_env_usize("ANTHOLOGY_GATE_B_CHUNK", Ok(String::new()), 200_000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_THREADS is not a usize")]
fn env_usize_panics_on_non_unicode_value() {
    parse_env_usize(
        "ANTHOLOGY_THREADS",
        Err(std::env::VarError::NotUnicode("x".into())),
        4,
    );
}
