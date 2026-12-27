use std::env;
use std::fs;
use std::path::Path;

use anthology_git::{DirtyPath, NoopVersionSink, SnapshotEngine, SnapshotOptions, StatCache};
use criterion::{Criterion, black_box, criterion_group, criterion_main};
use tempfile::TempDir;

const DEFAULT_BENCH_GIT_FILES: usize = 2_000;
const DIRTY_BATCH_SIZE: usize = 5;
const BASE_TIME_NS: i128 = 1_765_000_000_000_000_000;
const STEP_NS: i128 = 5_000_000_000;

fn bench_file_count() -> usize {
    env::var("ANTHOLOGY_BENCH_GIT_FILES")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n >= DIRTY_BATCH_SIZE)
        .unwrap_or(DEFAULT_BENCH_GIT_FILES)
}

fn populate_repo(vault_root: &Path, count: usize) -> Vec<String> {
    let folders = 20usize;
    for f in 0..folders {
        fs::create_dir_all(vault_root.join(format!("dir-{f:02}"))).expect("create dir");
    }
    let mut rel_paths = Vec::with_capacity(count);
    for i in 0..count {
        let folder = i % folders;
        let rel = format!("dir-{folder:02}/note-{i:05}.md");
        let body = format!(
            "# Note {i}\n\nBody paragraph for note {i} with [link](note-{:05}.md).\n",
            (i + 1) % count
        );
        fs::write(vault_root.join(&rel), body).expect("write note");
        rel_paths.push(rel);
    }
    rel_paths
}

fn bench_git_snapshot(c: &mut Criterion) {
    let file_count = bench_file_count();
    let dir = TempDir::new().expect("temp dir");
    let vault_root = dir.path().join("vault");
    let repo_dir = dir.path().join("repo.git");
    fs::create_dir_all(&vault_root).expect("create vault root");

    let rel_paths = populate_repo(&vault_root, file_count);
    let mut engine = SnapshotEngine::open_or_init(&vault_root, &repo_dir, StatCache::new())
        .expect("init snapshot engine");
    let mut sink = NoopVersionSink;

    let init_outcome = engine
        .snapshot_full(&SnapshotOptions::at(BASE_TIME_NS), &mut sink)
        .expect("initial full snapshot");
    assert_eq!(init_outcome.files_hashed, file_count);

    let step = file_count / DIRTY_BATCH_SIZE;
    let dirty_paths: Vec<String> = (0..DIRTY_BATCH_SIZE)
        .map(|k| rel_paths[k * step].clone())
        .collect();
    let dirty_entries: Vec<DirtyPath> = dirty_paths.iter().map(DirtyPath::file).collect();

    let mut iter_count = 0i128;
    let mut group = c.benchmark_group("anthology_git");
    group.sample_size(20);
    group.bench_function(
        format!("incremental_snapshot_5_dirty_{file_count}_files"),
        |b| {
            b.iter(|| {
                iter_count += 1;
                for (slot, rel) in dirty_paths.iter().enumerate() {
                    let body =
                        format!("# Note dirty {slot}\n\nRevision {iter_count} updated content.\n");
                    fs::write(vault_root.join(rel), body).expect("update dirty file");
                }
                let opts = SnapshotOptions::at(BASE_TIME_NS + iter_count * STEP_NS);
                let outcome = engine
                    .snapshot_dirty(black_box(&dirty_entries), &opts, &mut sink)
                    .expect("incremental snapshot");
                assert_eq!(outcome.files_hashed, DIRTY_BATCH_SIZE);
                black_box(outcome.commit_oid)
            });
        },
    );
    group.finish();
}

criterion_group!(benches, bench_git_snapshot);
criterion_main!(benches);
