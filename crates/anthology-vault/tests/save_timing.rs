use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anthology_vault::disk_guard::{DiskHash, save_guarded};
use anthology_vault::save_batch::{HostDisk, SaveBatch};
use anthology_vault::watcher::disk::{DiskView, Volume};
use anthology_vault::watcher::{Meta, Watcher};

const NOTES: usize = 200;
const ROUNDS: usize = 40;
const CROWD: usize = 10_000;

fn median_and_slowest_twentieth(mut samples: Vec<Duration>) -> String {
    samples.sort_unstable();
    let median = samples[samples.len() / 2];
    let slow = samples[samples.len() * 95 / 100];
    format!("median {median:>9.2?}  slowest 5% from {slow:>9.2?}")
}

fn seed(root: &Path, folders: usize) -> Vec<PathBuf> {
    (0..NOTES)
        .map(|number| {
            let dir = root.join(format!("folder-{}", number % folders));
            fs::create_dir_all(&dir).expect("folder");
            let path = dir.join(format!("note-{number}.md"));
            fs::write(&path, text(number, 0)).expect("note");
            path
        })
        .collect()
}

fn text(number: usize, round: usize) -> Vec<u8> {
    let line = format!("Note {number} links to [a note](<../round {round}.md>).\n");
    line.repeat(4096 / line.len()).into_bytes()
}

fn round_texts(round: usize) -> Vec<(DiskHash, Vec<u8>)> {
    (0..NOTES)
        .map(|n| (DiskHash::of_bytes(&text(n, round)), text(n, round + 1)))
        .collect()
}

fn one_at_a_time(paths: &[PathBuf]) -> (Vec<Duration>, Vec<Duration>) {
    let (mut each, mut all) = (Vec::new(), Vec::new());
    for round in 0..ROUNDS {
        let texts = round_texts(round);
        let started = Instant::now();
        for (path, (expected, new)) in paths.iter().zip(&texts) {
            let one = Instant::now();
            save_guarded(path, *expected, new).expect("saved");
            each.push(one.elapsed());
        }
        all.push(started.elapsed());
    }
    (each, all)
}

fn in_one_batch(paths: &[PathBuf]) -> [Vec<Duration>; 4] {
    let mut steps: [Vec<Duration>; 4] = Default::default();
    for round in ROUNDS..2 * ROUNDS {
        let texts = round_texts(round);
        let started = Instant::now();
        let mut batch = SaveBatch::new(&HostDisk);
        for (path, (expected, new)) in paths.iter().zip(&texts) {
            batch.prepare(path, *expected, new).expect("prepared");
        }
        let prepared = started.elapsed();
        let saves = batch.flush().expect("flushed");
        let flushed = started.elapsed();
        for save in saves {
            save.put_in_place().expect("saved");
        }
        let done = started.elapsed();
        steps[0].push(prepared);
        steps[1].push(flushed - prepared);
        steps[2].push(done - flushed);
        steps[3].push(done);
    }
    steps
}

#[test]
#[ignore = "timing of 200 saves; run in release with --ignored --nocapture --test-threads 1"]
fn save_timing_one_at_a_time_and_in_one_batch() {
    for folders in [1, NOTES] {
        let dir = tempfile::tempdir().expect("temp dir");
        let paths = seed(dir.path(), folders);
        println!("{NOTES} notes of 4 KB in {folders} folder(s), {ROUNDS} rounds");
        let (each, all) = one_at_a_time(&paths);
        println!("  one save        {}", median_and_slowest_twentieth(each));
        println!("  all, separately {}", median_and_slowest_twentieth(all));
        let names = ["prepare", "flush", "put in place", "the whole batch"];
        for (name, samples) in names.iter().zip(in_one_batch(&paths)) {
            println!("  {name:<15} {}", median_and_slowest_twentieth(samples));
        }
    }
}

#[test]
#[ignore = "timing in a folder of 10,000 notes; run in release with --ignored --nocapture --test-threads 1"]
fn recorder_timing_in_a_large_folder() {
    let dir = tempfile::tempdir().expect("temp dir");
    for number in 0..CROWD {
        fs::write(dir.path().join(format!("note-{number}.md")), "x").expect("note");
    }
    let (watcher, _messages) = Watcher::start(dir.path()).expect("watcher");
    let view = DiskView::new(dir.path()).expect("view");
    let writes: Vec<(PathBuf, Meta)> = (0..NOTES)
        .map(|n| {
            let name = PathBuf::from(format!("note-{}.md", n * (CROWD / NOTES)));
            let (meta, _) = view.host().lstat(&name).expect("note");
            (name, meta)
        })
        .collect();
    let (mut separate, mut shared) = (Vec::new(), Vec::new());
    for _ in 0..10 {
        let started = Instant::now();
        for (name, meta) in &writes {
            let mut own = watcher.own_writes().expect("own writes");
            own.wrote(name, *meta).expect("recorded");
        }
        separate.push(started.elapsed());

        let started = Instant::now();
        let mut own = watcher.own_writes().expect("own writes");
        own.wrote_all(&writes).expect("recorded");
        drop(own);
        shared.push(started.elapsed());
    }
    println!("{NOTES} writes recorded in a folder of {CROWD} notes, 10 rounds");
    println!(
        "  one call each    {}",
        median_and_slowest_twentieth(separate)
    );
    println!(
        "  one call for all {}",
        median_and_slowest_twentieth(shared)
    );
}
