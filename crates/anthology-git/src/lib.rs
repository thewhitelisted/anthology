pub mod error;
pub mod history;
pub mod repo;
pub mod snapshot;
pub mod stat_cache;
pub mod traits;
pub mod tree;

pub use error::GitError;
pub use history::{
    DEFAULT_HEAD_HISTORY_LIMIT, LineDiffStats, VersionEntry, VersionSource, diff_blob_stats,
    last_snapshot_paths_at, list_file_snapshots, list_head_commits, read_blob, read_blob_utf8,
    rebuild_versions_from_ref, snapshot_count_at,
};
pub use repo::{
    DEFAULT_AUTHOR_EMAIL, DEFAULT_AUTHOR_NAME, RepoKind, SNAPSHOT_REF, SnapshotRepo,
    external_repo_path, normalize_vault_rel,
};
pub use snapshot::{
    MAX_NON_MARKDOWN_BYTES, SkipReason, SkippedFile, SnapshotEngine, SnapshotOptions,
    SnapshotOutcome, commit_tree_cas, is_git_metadata_path, is_markdown_path,
    update_snapshot_ref_cas,
};
pub use stat_cache::{DiskStat, StatCache, StatCacheEntry, is_racy_clean, lstat_path};
pub use traits::{
    DirtyEntry, DirtyPath, EntryKind, FileVersionRecord, MemoryVersionSink, NoopVersionSink,
    VersionSink,
};
pub use tree::{TreeChange, apply_tree_changes, collect_tree_blob_paths, lookup_blob_in_tree};
