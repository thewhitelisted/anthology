use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use anthology_git::{
    CommitGate, DEFAULT_HEAD_HISTORY_LIMIT, DirtyPath, FileVersionRecord, GitError, LineDiffStats,
    RepoKind, SkipReason, SkippedFile, SnapshotEngine, SnapshotOptions, SnapshotOutcome, StatCache,
    VersionEntry, VersionSink, VersionSource, diff_blob_stats, list_head_commits, read_blob,
    read_blob_utf8, rebuild_versions_from_ref,
};
use anthology_vault::db::{DbError, FileVersion, VaultDb};
use jiff::Timestamp;
use jiff::tz::TimeZone;

use crate::version_queue::Attempt;

pub const IDLE_SNAPSHOT_DELAY: Duration = Duration::from_secs(45);
pub const QUIT_SNAPSHOT_TIMEOUT: Duration = Duration::from_secs(2);
pub const SIDE_PANEL_W: f32 = 300.0;
pub const PANEL_HEADER_H: f32 = 38.0;
pub const VERSION_ROW_H: f32 = 42.0;

pub struct VaultDbVersionSink<'a> {
    db: &'a mut VaultDb,
}

impl<'a> VaultDbVersionSink<'a> {
    pub fn new(db: &'a mut VaultDb) -> Self {
        Self { db }
    }
}

impl VersionSink for VaultDbVersionSink<'_> {
    type Error = DbError;

    fn record_versions(&mut self, versions: &[FileVersionRecord]) -> Result<(), Self::Error> {
        let entries: Vec<FileVersion> = versions
            .iter()
            .map(|record| FileVersion {
                path: record.path.clone(),
                commit_oid: record.commit_oid.clone(),
                blob_oid: record.blob_oid.clone(),
                timestamp: record.timestamp,
                restore_point: record.restore_point,
            })
            .collect();
        self.db.record_file_versions(&entries)
    }

    fn clear(&mut self) -> Result<(), Self::Error> {
        self.db.clear_file_versions()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VersionListItem {
    pub path: String,
    pub commit_oid: String,
    pub blob_oid: String,
    pub prev_blob_oid: Option<String>,
    pub timestamp: i64,
    pub summary: String,
    pub source: VersionSource,
    pub stats: Option<LineDiffStats>,
    pub restore_point: bool,
}

impl VersionListItem {
    pub fn short_oid(&self) -> &str {
        let end = self.commit_oid.len().min(7);
        &self.commit_oid[..end]
    }

    pub fn source_label(&self) -> &'static str {
        match self.source {
            VersionSource::Snapshot => "auto-snapshot",
            VersionSource::GitCommit => "git commit",
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct VersionsPanelState {
    rel_path: Option<String>,
    indexing: bool,
    snapshots: Vec<VersionListItem>,
    git_commits: Vec<VersionListItem>,
    selected: usize,
    large_files: Vec<SkippedFile>,
    large_files_expanded: bool,
}

impl VersionsPanelState {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn rel_path(&self) -> Option<&str> {
        self.rel_path.as_deref()
    }

    pub fn is_indexing(&self) -> bool {
        self.indexing
    }

    pub fn set_indexing(&mut self, indexing: bool) {
        self.indexing = indexing;
    }

    pub fn snapshots(&self) -> &[VersionListItem] {
        &self.snapshots
    }

    pub fn git_commits(&self) -> &[VersionListItem] {
        &self.git_commits
    }

    pub fn large_files(&self) -> &[SkippedFile] {
        &self.large_files
    }

    pub fn large_files_expanded(&self) -> bool {
        self.large_files_expanded
    }

    pub fn toggle_large_files(&mut self) {
        if !self.large_files.is_empty() {
            self.large_files_expanded = !self.large_files_expanded;
        }
    }

    pub fn expand_large_files(&mut self) {
        if !self.large_files.is_empty() {
            self.large_files_expanded = true;
        }
    }

    pub fn collapse_large_files(&mut self) {
        self.large_files_expanded = false;
    }

    pub fn total_items(&self) -> usize {
        self.snapshots.len() + self.git_commits.len()
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn set_entries(
        &mut self,
        rel_path: Option<String>,
        snapshots: Vec<VersionListItem>,
        git_commits: Vec<VersionListItem>,
        large_files: Vec<SkippedFile>,
    ) {
        let same_path = self.rel_path == rel_path;
        self.rel_path = rel_path;
        self.snapshots = snapshots;
        self.git_commits = git_commits;
        self.large_files = large_files;
        if self.large_files.is_empty() {
            self.large_files_expanded = false;
        }
        let total = self.total_items();
        if total == 0 || !same_path {
            self.selected = 0;
        } else if self.selected >= total {
            self.selected = total - 1;
        }
    }

    pub fn item_at(&self, index: usize) -> Option<&VersionListItem> {
        if index < self.snapshots.len() {
            self.snapshots.get(index)
        } else {
            self.git_commits.get(index - self.snapshots.len())
        }
    }

    pub fn selected_item(&self) -> Option<&VersionListItem> {
        self.item_at(self.selected)
    }

    pub fn select(&mut self, index: usize) {
        let total = self.total_items();
        if total == 0 {
            self.selected = 0;
        } else {
            self.selected = index.min(total - 1);
        }
    }

    pub fn move_up(&mut self) {
        if self.selected > 0 {
            self.selected -= 1;
        }
    }

    pub fn move_down(&mut self) {
        let total = self.total_items();
        if total > 0 && self.selected + 1 < total {
            self.selected += 1;
        }
    }

    pub fn select_first(&mut self) {
        self.selected = 0;
    }

    pub fn select_last(&mut self) {
        let total = self.total_items();
        if total > 0 {
            self.selected = total - 1;
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct Listed {
    pub(crate) snapshots: Vec<VersionListItem>,
    pub(crate) git_commits: Vec<VersionListItem>,
    pub(crate) large_files: Vec<SkippedFile>,
}

pub struct SnapshotService {
    engine: SnapshotEngine,
    db: VaultDb,
    stat_cache_path: Option<PathBuf>,
    last_snapshot_at: Option<i64>,
    cached_branch_name: Option<String>,
    last_skipped_large: Vec<SkippedFile>,
    head_commits_cache: HashMap<(String, Option<String>), Vec<VersionEntry>>,
    diff_stats_cache: HashMap<(Option<String>, String), LineDiffStats>,
}

impl SnapshotService {
    pub fn open_for_vault(
        vault_root: &Path,
        external_repo_dir: &Path,
        db_path: &Path,
        stat_cache_path: Option<PathBuf>,
    ) -> Result<Self, String> {
        let stat_cache = match stat_cache_path.as_deref() {
            Some(path) => StatCache::load(path).unwrap_or_default(),
            None => StatCache::new(),
        };
        let engine = SnapshotEngine::open_or_init(vault_root, external_repo_dir, stat_cache)
            .map_err(|err| err.to_string())?;
        let (db, _) = VaultDb::open(db_path).map_err(|err| err.to_string())?;
        let last_snapshot_at = Self::read_tip_timestamp(&engine);
        let cached_branch_name = Self::read_branch_name(&engine);
        Ok(Self {
            engine,
            db,
            stat_cache_path,
            last_snapshot_at,
            cached_branch_name,
            last_skipped_large: Vec::new(),
            head_commits_cache: HashMap::new(),
            diff_stats_cache: HashMap::new(),
        })
    }

    pub fn open_in_memory_db(vault_root: &Path, external_repo_dir: &Path) -> Result<Self, String> {
        let engine = SnapshotEngine::open_or_init(vault_root, external_repo_dir, StatCache::new())
            .map_err(|err| err.to_string())?;
        let (db, _) = VaultDb::open_in_memory().map_err(|err| err.to_string())?;
        let last_snapshot_at = Self::read_tip_timestamp(&engine);
        let cached_branch_name = Self::read_branch_name(&engine);
        Ok(Self {
            engine,
            db,
            stat_cache_path: None,
            last_snapshot_at,
            cached_branch_name,
            last_skipped_large: Vec::new(),
            head_commits_cache: HashMap::new(),
            diff_stats_cache: HashMap::new(),
        })
    }

    fn read_branch_name(engine: &SnapshotEngine) -> Option<String> {
        if !matches!(engine.snapshot_repo().kind(), RepoKind::Existing { .. }) {
            return None;
        }
        let head = engine.snapshot_repo().repo().head().ok()?;
        head.shorthand().map(str::to_owned)
    }

    fn read_tip_timestamp(engine: &SnapshotEngine) -> Option<i64> {
        let tip = engine.snapshot_repo().snapshot_tip().ok().flatten()?;
        let commit = engine.snapshot_repo().repo().find_commit(tip).ok()?;
        Some(commit.time().seconds())
    }

    pub fn engine(&self) -> &SnapshotEngine {
        &self.engine
    }

    pub fn db(&self) -> &VaultDb {
        &self.db
    }

    pub fn db_mut(&mut self) -> &mut VaultDb {
        &mut self.db
    }

    pub fn last_snapshot_at(&self) -> Option<i64> {
        self.last_snapshot_at
    }

    pub fn large_skipped_files(&self) -> &[SkippedFile] {
        &self.last_skipped_large
    }

    pub fn current_branch_name(&self) -> Option<String> {
        self.cached_branch_name.clone()
    }

    pub fn refresh_branch_name(&mut self) {
        self.cached_branch_name = Self::read_branch_name(&self.engine);
    }

    fn next_snapshot_ns(&self) -> i128 {
        let now = now_epoch_ns();
        let min_ns = self
            .last_snapshot_at
            .map(|prev| i128::from(prev.saturating_add(1)) * 1_000_000_000)
            .unwrap_or(0);
        now.max(min_ns)
    }

    pub fn record(
        &mut self,
        attempt: &Attempt,
        timeout: Option<Duration>,
        gate: Option<Arc<CommitGate>>,
    ) -> Result<SnapshotOutcome, GitError> {
        let mut options = SnapshotOptions::at(self.next_snapshot_ns());
        options.timeout = timeout;
        options.gate = gate;
        options.texts = attempt.texts.clone();
        options.restore_point = attempt.restore.clone();
        self.snapshot_paths(&attempt.paths, &options)
    }

    pub fn record_paths(&mut self, paths: &[&str]) -> Result<SnapshotOutcome, GitError> {
        let options = SnapshotOptions::at(self.next_snapshot_ns());
        self.snapshot_paths(paths, &options)
    }

    fn snapshot_paths<P: AsRef<str>>(
        &mut self,
        paths: &[P],
        options: &SnapshotOptions,
    ) -> Result<SnapshotOutcome, GitError> {
        let batch: Vec<DirtyPath> = paths
            .iter()
            .map(|path| DirtyPath::file(path.as_ref()))
            .collect();
        let mut sink = VaultDbVersionSink::new(&mut self.db);
        let outcome = self.engine.snapshot_dirty(&batch, options, &mut sink)?;
        self.record_outcome(&outcome, options.now_ns);
        Ok(outcome)
    }

    pub fn snapshot_full_now(
        &mut self,
        timeout: Option<Duration>,
    ) -> Result<SnapshotOutcome, GitError> {
        let mut options = SnapshotOptions::at(self.next_snapshot_ns());
        options.timeout = timeout;
        let mut sink = VaultDbVersionSink::new(&mut self.db);
        let outcome = self.engine.snapshot_full(&options, &mut sink)?;
        self.record_outcome(&outcome, options.now_ns);
        Ok(outcome)
    }

    fn record_outcome(&mut self, outcome: &SnapshotOutcome, now_ns: i128) {
        if let Some(commit) = outcome.commit_oid.as_deref() {
            if outcome.index_error.is_none() {
                self.extend_index_to(commit);
            }
            self.last_snapshot_at =
                Some(i64::try_from(now_ns.div_euclid(1_000_000_000)).unwrap_or(0));
        }
        let large: Vec<SkippedFile> = outcome
            .skipped
            .iter()
            .filter(|item| item.reason == SkipReason::ExceedsSizeLimit)
            .cloned()
            .collect();
        if !large.is_empty() {
            self.last_skipped_large = large;
        }
        if let Some(path) = self.stat_cache_path.as_deref() {
            let _ = self.engine.stat_cache().save(path);
        }
        self.refresh_branch_name();
    }

    pub fn rebuild_versions_cache(&mut self) -> Result<usize, GitError> {
        let tip = self.tip()?;
        let mut sink = VaultDbVersionSink::new(&mut self.db);
        let count = rebuild_versions_from_ref(self.engine.snapshot_repo(), &mut sink)?;
        if let Some(tip) = tip {
            self.db
                .set_indexed_version_tip(&tip)
                .map_err(|err| GitError::VersionSink(err.to_string()))?;
        }
        self.last_snapshot_at = Self::read_tip_timestamp(&self.engine);
        self.refresh_branch_name();
        Ok(count)
    }

    pub fn ensure_versions_indexed(&mut self) -> Result<bool, GitError> {
        let indexed = self.db.indexed_version_tip().ok().flatten();
        if indexed == self.tip()? {
            return Ok(false);
        }
        self.rebuild_versions_cache()?;
        Ok(true)
    }

    fn tip(&self) -> Result<Option<String>, GitError> {
        let tip = self.engine.snapshot_repo().snapshot_tip()?;
        Ok(tip.map(|oid| oid.to_string()))
    }

    fn extend_index_to(&mut self, commit_oid: &str) {
        let Ok(indexed) = self.db.indexed_version_tip() else {
            return;
        };
        if self
            .parent_of(commit_oid)
            .is_ok_and(|parent| parent == indexed)
            && let Err(error) = self.db.set_indexed_version_tip(commit_oid)
        {
            eprintln!("anthology: the version list will be rebuilt: {error}");
        }
    }

    fn parent_of(&self, commit_oid: &str) -> Result<Option<String>, GitError> {
        let repo = self.engine.snapshot_repo().repo();
        let commit = repo.find_commit_by_prefix(commit_oid)?;
        Ok(commit.parent_id(0).ok().map(|oid| oid.to_string()))
    }

    pub(crate) fn list(&mut self, rel_path: &str) -> Listed {
        let loaded = self.load_versions_for_path(rel_path, DEFAULT_HEAD_HISTORY_LIMIT);
        let (snapshots, git_commits) = loaded.unwrap_or_else(|error| {
            eprintln!("anthology: versions not listed: {error}");
            (Vec::new(), Vec::new())
        });
        Listed {
            snapshots,
            git_commits,
            large_files: self.last_skipped_large.clone(),
        }
    }

    pub fn load_versions_for_path(
        &mut self,
        rel_path: &str,
        limit: usize,
    ) -> Result<(Vec<VersionListItem>, Vec<VersionListItem>), GitError> {
        self.ensure_versions_indexed()?;
        let db_rows = self
            .db
            .list_file_versions_limited(rel_path, limit)
            .map_err(|err| GitError::VersionSink(err.to_string()))?;

        let mut snapshots = Vec::with_capacity(db_rows.len());
        for (idx, row) in db_rows.iter().enumerate() {
            let prev_blob = db_rows.get(idx + 1).map(|prev| prev.blob_oid.clone());
            let stats = self.diff_stats_cached(prev_blob.as_deref(), &row.blob_oid);
            snapshots.push(VersionListItem {
                path: row.path.clone(),
                commit_oid: row.commit_oid.clone(),
                blob_oid: row.blob_oid.clone(),
                prev_blob_oid: prev_blob,
                timestamp: row.timestamp,
                summary: "Auto-snapshot".to_owned(),
                source: VersionSource::Snapshot,
                stats,
                restore_point: row.restore_point,
            });
        }

        let head_oid = self
            .engine
            .snapshot_repo()
            .repo()
            .head()
            .ok()
            .and_then(|head| head.target())
            .map(|oid| oid.to_string());
        let cache_key = (rel_path.to_owned(), head_oid);
        let head_entries = if let Some(cached) = self.head_commits_cache.get(&cache_key) {
            cached.clone()
        } else {
            let fetched = list_head_commits(
                self.engine.snapshot_repo(),
                rel_path,
                limit.min(DEFAULT_HEAD_HISTORY_LIMIT),
            )?;
            self.head_commits_cache.insert(cache_key, fetched.clone());
            fetched
        };

        let mut git_commits = Vec::with_capacity(head_entries.len());
        for (idx, entry) in head_entries.iter().enumerate() {
            let prev_blob = head_entries.get(idx + 1).map(|prev| prev.blob_oid.clone());
            let stats = self.diff_stats_cached(prev_blob.as_deref(), &entry.blob_oid);
            git_commits.push(VersionListItem {
                path: entry.path.clone(),
                commit_oid: entry.commit_oid.clone(),
                blob_oid: entry.blob_oid.clone(),
                prev_blob_oid: prev_blob,
                timestamp: entry.timestamp,
                summary: entry.summary.clone(),
                source: VersionSource::GitCommit,
                stats,
                restore_point: false,
            });
        }

        Ok((snapshots, git_commits))
    }

    fn diff_stats_cached(
        &mut self,
        prev_blob_oid: Option<&str>,
        blob_oid: &str,
    ) -> Option<LineDiffStats> {
        let key = (prev_blob_oid.map(str::to_owned), blob_oid.to_owned());
        if let Some(&stats) = self.diff_stats_cache.get(&key) {
            return Some(stats);
        }
        let stats = diff_blob_stats(self.engine.snapshot_repo(), prev_blob_oid, blob_oid).ok()?;
        self.diff_stats_cache.insert(key, stats);
        Some(stats)
    }

    pub fn read_version_bytes(&self, blob_oid: &str) -> Result<Vec<u8>, GitError> {
        read_blob(self.engine.snapshot_repo(), blob_oid)
    }

    pub fn read_version_utf8(&self, blob_oid: &str) -> Result<String, GitError> {
        read_blob_utf8(self.engine.snapshot_repo(), blob_oid)
    }
}

pub fn now_epoch_secs() -> i64 {
    crate::clock::local_now().timestamp().as_second()
}

pub fn now_epoch_ns() -> i128 {
    crate::clock::local_now().timestamp().as_nanosecond()
}

pub fn format_relative_snapshot_age(timestamp_secs: i64, now_secs: i64) -> String {
    let delta = now_secs.saturating_sub(timestamp_secs);
    if delta < 60 {
        "just now".to_owned()
    } else if delta < 3600 {
        format!("{} min ago", delta / 60)
    } else if delta < 86_400 {
        let hours = delta / 3600;
        if hours == 1 {
            "1 hr ago".to_owned()
        } else {
            format!("{hours} hrs ago")
        }
    } else {
        let days = delta / 86_400;
        if days == 1 {
            "1 day ago".to_owned()
        } else {
            format!("{days} days ago")
        }
    }
}

pub fn format_version_timestamp(timestamp_secs: i64, now_secs: i64) -> String {
    let tz = TimeZone::system();
    let Ok(ts) = Timestamp::from_second(timestamp_secs) else {
        return format!("{timestamp_secs}");
    };
    let zoned = ts.to_zoned_datetime(tz.clone());
    let time_str = format!("{:02}:{:02}", zoned.hour(), zoned.minute());
    if let Ok(now_ts) = Timestamp::from_second(now_secs) {
        let now_zoned = now_ts.to_zoned_datetime(tz);
        if zoned.date() == now_zoned.date() {
            return format!("Today {time_str}");
        }
        if let Ok(yesterday) = now_zoned.date().yesterday()
            && zoned.date() == yesterday
        {
            return format!("Yesterday {time_str}");
        }
    }
    format!(
        "{:04}-{:02}-{:02} {time_str}",
        zoned.year(),
        zoned.month(),
        zoned.day()
    )
}

pub fn format_byte_size(bytes: u64) -> String {
    const MIB: f64 = 1024.0 * 1024.0;
    if bytes >= 1024 * 1024 {
        format!("{:.1} MiB", bytes as f64 / MIB)
    } else if bytes >= 1024 {
        format!("{} KiB", bytes / 1024)
    } else {
        format!("{bytes} B")
    }
}
