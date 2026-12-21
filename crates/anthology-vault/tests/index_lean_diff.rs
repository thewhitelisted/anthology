#[path = "support/toy_index.rs"]
mod toy_index;

use std::io::{BufRead, BufReader, Write as _};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use std::collections::BTreeMap;

use anthology_vault::index::{
    Change, Edit, Event, Index, Kind, Meta, Msg, Path, Report, Write, Written, Wrote,
};
use toy_index::{
    Disk, Rng, Step, Toy, content, history, long_history, meta, path, show_history, show_out,
};

fn parse_path(s: &str) -> Path {
    if s == "." {
        path(&[])
    } else {
        let ns: Vec<u64> = s
            .split('/')
            .map(|n| n.parse().expect("names are numbers"))
            .collect();
        path(&ns)
    }
}

fn parse_kind(s: &str) -> Kind {
    match s {
        "f" => Kind::File,
        "d" => Kind::Dir,
        "s" => Kind::Symlink,
        _ => panic!("unknown kind {s}"),
    }
}

fn parse_list<T>(s: &str, f: impl Fn(&str) -> T) -> Vec<T> {
    if s == "-" {
        Vec::new()
    } else {
        s.split(',').map(f).collect()
    }
}

fn parse_meta(s: &str) -> Meta {
    let f: Vec<&str> = s.split(':').collect();
    let n = |x: &str| -> i128 { x.parse().expect("meta fields are numbers") };
    meta(n(f[0]) as u64, parse_kind(f[1]), n(f[2]), n(f[3]))
}

fn parse_event(s: &str) -> Event {
    let f: Vec<&str> = s.split('~').collect();
    match f[0] {
        "r" => Event::Removed(parse_path(f[1]), parse_kind(f[2])),
        "n" => Event::Renamed(
            parse_path(f[1]),
            parse_path(f[2]),
            parse_kind(f[3]),
            f[4] == "1",
        ),
        "c" => Event::Created(parse_path(f[1]), parse_kind(f[2])),
        "h" => Event::Changed(parse_path(f[1]), parse_kind(f[2])),
        _ => panic!("unknown event {s}"),
    }
}

fn parse_report(s: &str) -> Report {
    let (e, m) = s.split_once('@').expect("reports have a stat");
    Report {
        event: parse_event(e),
        stat: (m != "-").then(|| parse_meta(m)),
    }
}

fn parse_written(s: &str) -> Option<Written> {
    if s == "-" {
        return None;
    }
    let f: Vec<&str> = s.split('~').collect();
    let w: Vec<&str> = f[1].split('.').collect();
    let n = |x: &str| -> u64 { x.parse().expect("written fields are numbers") };
    let what = match w[0] {
        "s" => Wrote::Saved(content(n(w[1]))),
        "e" => Wrote::Edited {
            id: n(w[1]),
            base: content(n(w[2])),
            content: content(n(w[3])),
            edit: Edit {
                start: n(w[4]) as usize,
                old_len: n(w[5]) as usize,
                new_len: n(w[6]) as usize,
            },
        },
        "p" => Wrote::Stopped {
            id: n(w[1]),
            base: content(n(w[2])),
        },
        _ => panic!("unknown write {s}"),
    };
    Some(Written {
        path: parse_path(f[0]),
        what,
        since: f[2].parse().expect("since is a number"),
    })
}

fn parse_msg(s: &str) -> Msg {
    let f: Vec<&str> = s.split(' ').collect();
    match f[0] {
        "S" => Msg::Startup {
            table: parse_list(f[1], |e| {
                let (p, m) = e.split_once('=').expect("table entries have a meta");
                (parse_path(p), parse_meta(m))
            }),
            unreadable: parse_list(f[2], parse_path),
        },
        "B" => Msg::Batch {
            reports: parse_list(f[1], parse_report),
            rescanned: parse_list(f[2], parse_path),
            unreadable: parse_list(f[3], parse_path),
            listed: parse_list(f[4], parse_path),
        },
        "O" => Msg::Own {
            reports: parse_list(f[1], parse_report),
            written: parse_written(f[2]),
        },
        "T" => Msg::Tick,
        "L" => Msg::RootLost,
        _ => panic!("unknown message {s}"),
    }
}

fn parse_history(line: &str) -> Vec<Step> {
    line.split(" ; ")
        .map(|s| {
            let f: Vec<&str> = s.split(" | ").collect();
            Step {
                msg: parse_msg(f[0]),
                view: Disk(parse_list(f[1], |e| {
                    let g: Vec<&str> = e.split('=').collect();
                    (
                        parse_path(g[0]),
                        parse_meta(g[1]),
                        content(g[2].parse().expect("contents are numbers")),
                    )
                })),
                now: f[2].parse().expect("now is a number"),
            }
        })
        .collect()
}

fn run_history(steps: &[Step]) -> Vec<String> {
    let mut index = Index::new();
    steps
        .iter()
        .map(|s| {
            let out = index.step(&Toy, &s.view, &s.msg, s.now);
            show_out(&index, &out)
        })
        .collect()
}

fn model() -> PathBuf {
    let lean_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean");
    lake_build::lake_build(&lean_dir, &["anthology-index-model"]).expect("lake builds the models");
    lean_dir.join(".lake/build/bin/anthology-index-model")
}

fn scenarios(binary: &PathBuf) -> Vec<String> {
    let output = Command::new(binary)
        .arg("scenarios")
        .output()
        .expect("the model lists its scenarios");
    assert!(output.status.success());
    String::from_utf8(output.stdout)
        .expect("scenarios are UTF-8")
        .lines()
        .map(str::to_owned)
        .collect()
}

fn ask(binary: &PathBuf, lines: &[String]) -> Vec<Vec<String>> {
    let mut child = Command::new(binary)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("model binary starts");
    let mut stdin = child.stdin.take().expect("piped stdin");
    let input: String = lines.iter().map(|l| format!("{l}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).expect("write"));
    let mut answers = Vec::new();
    let mut current = Vec::new();
    for line in BufReader::new(child.stdout.take().expect("piped stdout")).lines() {
        let line = line.expect("utf-8 output");
        if line == "end" {
            answers.push(std::mem::take(&mut current));
        } else {
            current.push(line);
        }
    }
    writer.join().expect("writer thread");
    assert!(child.wait().expect("model exits").success());
    answers
}

fn compare(binary: &PathBuf, histories: &[String]) -> (usize, Vec<String>) {
    let answers = ask(binary, histories);
    assert_eq!(answers.len(), histories.len());
    let mut steps = 0;
    let mut mismatches = Vec::new();
    for (line, lean) in histories.iter().zip(&answers) {
        let rust = run_history(&parse_history(line));
        steps += rust.len();
        if &rust != lean {
            let at = rust
                .iter()
                .zip(lean)
                .position(|(r, l)| r != l)
                .unwrap_or(rust.len().min(lean.len()));
            mismatches.push(format!(
                "{line}\n  step {at}\n  rust: {}\n  lean: {}",
                rust.get(at).map(String::as_str).unwrap_or("<none>"),
                lean.get(at).map(String::as_str).unwrap_or("<none>")
            ));
        }
    }
    (steps, mismatches)
}

fn branches(histories: &[Vec<Step>]) -> BTreeMap<&'static str, usize> {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut tally = |name: &'static str, hit: bool| {
        *seen.entry(name).or_default() += usize::from(hit);
    };
    for steps in histories {
        let mut index = Index::new();
        for s in steps {
            let out = index.step(&Toy, &s.view, &s.msg, s.now);
            tally("read", !out.reads.is_empty());
            tally("two paths of one inode read", {
                let mut inos: Vec<u64> = out
                    .reads
                    .iter()
                    .filter_map(|p| index.file(p).map(|m| m.ino))
                    .collect();
                let n = inos.len();
                inos.sort();
                inos.dedup();
                inos.len() < n
            });
            for w in &out.writes {
                tally(
                    match w {
                        Write::Put(_, r) if r.content.is_none() => "put name only",
                        Write::Put(_, r) if r.links.iter().any(|l| l.1.is_some()) => {
                            "put with a resolved link"
                        }
                        Write::Put(..) => "put",
                        Write::Stale(_, true) => "mark stale",
                        Write::Stale(_, false) => "clear stale",
                        Write::Link(_, _, Some(_)) => "set link",
                        Write::Link(_, _, None) => "clear link",
                        Write::Drop(_) => "drop",
                    },
                    true,
                );
            }
            for c in &out.agenda {
                tally(
                    match c {
                        Change::External { .. } => "agenda external",
                        Change::Ours { .. } => "agenda ours",
                        Change::Failed { .. } => "agenda failed",
                    },
                    true,
                );
            }
            tally("agenda around a write-back", out.agenda.len() > 2);
            for (_, k) in index.memory() {
                tally("memory borrowed", k.borrowed);
                tally("memory doubted", k.stat.is_none());
            }
            for (p, r) in index.rows() {
                tally("row stale", r.stale);
                tally("row name only", r.content.is_none());
                tally(
                    "row shows inherited content",
                    r.content.is_some()
                        && index
                            .file(p)
                            .and_then(|m| index.known(m.ino))
                            .is_some_and(|k| k.stat.is_none()),
                );
            }
            tally("folders", index.folders().next().is_some());
            tally("unreadable", !index.unreadable().is_empty());
        }
    }
    seen
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_index_model_matches_rust() {
    let binary = model();
    let named = scenarios(&binary);
    assert!(named.len() >= 80, "{} scenarios", named.len());
    let (named_steps, named_mismatches) = compare(&binary, &named);
    let mut rng = Rng(test_knobs::generator_seed(0x5eed_1de0_0000_0001));
    let short = test_knobs::scaled(20_000);
    let mut generated: Vec<Vec<Step>> = (0..short).map(|_| history(&mut rng)).collect();
    generated.extend((0..test_knobs::scaled(2_000)).map(|_| long_history(&mut rng)));
    let rescans = generated
        .iter()
        .flatten()
        .filter(|s| matches!(&s.msg, Msg::Batch { rescanned, .. } if !rescanned.is_empty()))
        .count();
    let seen = branches(&generated);
    println!("index lean differential branches: {seen:?}");
    let random: Vec<String> = generated.iter().map(|h| show_history(h)).collect();
    let (random_steps, random_mismatches) = compare(&binary, &random);
    for (name, set) in [
        ("short", &generated[..short]),
        ("long", &generated[short..]),
    ] {
        let kinds = |f: fn(&Msg) -> bool| set.iter().flatten().filter(|s| f(&s.msg)).count();
        let lengths: Vec<usize> = set.iter().map(Vec::len).collect();
        println!(
            "index lean differential, {name} random histories: {} histories of {} to {} steps, {} steps: {} startups, {} batches, {} own writes, {} ticks, {} root lost",
            set.len(),
            lengths.iter().min().unwrap_or(&0),
            lengths.iter().max().unwrap_or(&0),
            lengths.iter().sum::<usize>(),
            kinds(|m| matches!(m, Msg::Startup { .. })),
            kinds(|m| matches!(m, Msg::Batch { .. })),
            kinds(|m| matches!(m, Msg::Own { .. })),
            kinds(|m| matches!(m, Msg::Tick)),
            kinds(|m| matches!(m, Msg::RootLost)),
        );
    }
    println!(
        "index lean differential: {} named histories ({named_steps} steps), {} random histories ({random_steps} steps, {rescans} rescans), {} mismatches",
        named.len(),
        random.len(),
        named_mismatches.len() + random_mismatches.len()
    );
    let all: Vec<String> = named_mismatches
        .into_iter()
        .chain(random_mismatches)
        .collect();
    assert!(
        all.is_empty(),
        "{}",
        all.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
    let missed: Vec<&&str> = seen
        .iter()
        .filter(|(_, n)| **n == 0)
        .map(|(b, _)| b)
        .collect();
    assert!(missed.is_empty(), "random histories never reach {missed:?}");
}
