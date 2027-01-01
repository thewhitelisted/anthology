use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anthology_git::{AttemptOutcome, Cadence, CadenceEvent, Cause, Purpose};

struct LeanOracle {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl LeanOracle {
    fn spawn() -> Self {
        let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        lake_build::lake_build(&lean_dir, &["anthology-versions-model"])
            .expect("lake builds anthology-versions-model");
        let mut child = Command::new(lean_dir.join(".lake/build/bin/anthology-versions-model"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn anthology-versions-model");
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

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % n
    }
}

const KINDS: [(&str, CadenceEvent); 13] = [
    ("edit", CadenceEvent::Edit),
    ("tick", CadenceEvent::Tick),
    ("idle", CadenceEvent::Trigger(Cause::Idle)),
    ("blur", CadenceEvent::Trigger(Cause::Blur)),
    ("tab", CadenceEvent::Trigger(Cause::TabSwitch)),
    ("quit", CadenceEvent::Trigger(Cause::Quit)),
    ("close", CadenceEvent::Trigger(Cause::WindowClose)),
    ("restore", CadenceEvent::Trigger(Cause::BeforeRestore)),
    ("replace", CadenceEvent::Trigger(Cause::BeforeReplace)),
    ("manual", CadenceEvent::Trigger(Cause::Manual)),
    (
        "changed",
        CadenceEvent::Finished(AttemptOutcome::TreeChanged),
    ),
    ("same", CadenceEvent::Finished(AttemptOutcome::TreeSame)),
    ("failed", CadenceEvent::Finished(AttemptOutcome::Failed)),
];

const BASE: u64 = 1_000;
const INTERVAL: u64 = 10;
const STARTS: [Option<u64>; 5] = [
    None,
    Some(BASE),
    Some(BASE - INTERVAL + 1),
    Some(BASE - INTERVAL),
    Some(BASE + 7),
];

#[derive(Default)]
struct Coverage {
    runs: usize,
    changes: usize,
    restore_points: usize,
    may_restore: usize,
    unmarked: usize,
    clock_steps_back: usize,
    stray_finishes: usize,
    began_by_finish: usize,
    wakes: usize,
}

fn show_purpose(purpose: Option<Purpose>) -> &'static str {
    match purpose {
        None => "-",
        Some(Purpose::Changes) => "c",
        Some(Purpose::RestorePoint) => "r",
    }
}

fn compare(
    oracle: &mut LeanOracle,
    coverage: &mut Coverage,
    interval: u64,
    last: Option<u64>,
    run: &[(usize, u64)],
) {
    let shown_last = last.map_or_else(|| "-".to_owned(), |last| last.to_string());
    let mut query = format!("CADENCE {interval} {BASE} {shown_last}");
    let mut cadence = Cadence::start(interval, BASE, last);
    let mut answers = Vec::with_capacity(run.len());
    let mut before = BASE;
    for &(kind, now) in run {
        let (name, event) = KINDS[kind];
        query.push_str(&format!(" {name}:{now}"));
        let finish = matches!(event, CadenceEvent::Finished(_));
        coverage.stray_finishes += usize::from(finish && !cadence.is_in_flight());
        coverage.clock_steps_back += usize::from(now < before);
        before = now;
        let decision = cadence.step(event, now);
        coverage.changes += usize::from(decision.began == Some(Purpose::Changes));
        coverage.restore_points += usize::from(decision.began == Some(Purpose::RestorePoint));
        coverage.may_restore += usize::from(decision.may_restore);
        coverage.unmarked += usize::from(decision.recorded == Some(Purpose::Changes));
        coverage.began_by_finish += usize::from(finish && decision.began.is_some());
        let wake = cadence.wake_after();
        coverage.wakes += usize::from(wake.is_some());
        answers.push(format!(
            "{}:{}:{}:{}",
            show_purpose(decision.began),
            show_purpose(decision.recorded),
            u8::from(decision.may_restore),
            wake.map_or_else(|| "-".to_owned(), |wake| wake.to_string())
        ));
    }
    coverage.runs += 1;
    assert_eq!(answers.join(" "), oracle.ask(&query), "{query}");
}

#[test]
#[ignore = "builds and queries the Lean anthology-versions-model"]
fn lean_cadence_model_matches_rust() {
    let mut oracle = LeanOracle::spawn();
    let mut coverage = Coverage::default();

    let mut runs: Vec<Vec<(usize, u64)>> = vec![Vec::new()];
    for _ in 0..3 {
        runs = runs
            .iter()
            .flat_map(|run| {
                let now = run.last().map_or(BASE, |&(_, now)| now);
                (0..KINDS.len()).flat_map(move |kind| {
                    [now, now + INTERVAL, now - 3].map(|then| {
                        let mut longer = run.clone();
                        longer.push((kind, then));
                        longer
                    })
                })
            })
            .collect();
        for (index, run) in runs.iter().enumerate() {
            let last = STARTS[index % STARTS.len()];
            compare(&mut oracle, &mut coverage, INTERVAL, last, run);
        }
    }

    let mut rng = Lcg(0x5eed_0181);
    for _ in 0..20_000 {
        let interval = [0, 1, INTERVAL, INTERVAL, 300_000][rng.below(5) as usize];
        let last = match rng.below(4) {
            0 => None,
            1 => Some(BASE + rng.below(20)),
            _ => Some(BASE - rng.below(20)),
        };
        let mut now = BASE;
        let run: Vec<(usize, u64)> = (0..1 + rng.below(40))
            .map(|_| {
                now = match rng.below(10) {
                    0 => now.saturating_sub(rng.below(2 * INTERVAL)),
                    1 => now + interval,
                    2 => now + interval.saturating_sub(1),
                    _ => now + rng.below(4),
                };
                let kind = match rng.below(4) {
                    0 => 0,
                    1 => 10 + rng.below(3) as usize,
                    _ => rng.below(KINDS.len() as u64) as usize,
                };
                (kind, now)
            })
            .collect();
        compare(&mut oracle, &mut coverage, interval, last, &run);
    }

    assert!(coverage.runs >= 80_000, "{}", coverage.runs);
    for (name, seen) in [
        ("changes", coverage.changes),
        ("restore points", coverage.restore_points),
        ("may restore", coverage.may_restore),
        ("unmarked versions", coverage.unmarked),
        ("clock steps back", coverage.clock_steps_back),
        ("stray finishes", coverage.stray_finishes),
        ("begun by a finish", coverage.began_by_finish),
        ("wakes", coverage.wakes),
    ] {
        assert!(seen >= 5_000, "{name}: {seen}");
    }
}
