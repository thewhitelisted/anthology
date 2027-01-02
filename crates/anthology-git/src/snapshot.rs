use std::collections::{BTreeMap, HashSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use git2::{ErrorCode, Oid, Repository};

use crate::error::GitError;
use crate::gate::CommitGate;
use crate::history::{message_with_restore_point, version_records};
use crate::repo::{SNAPSHOT_REF, SnapshotRepo};
use crate::stat_cache::{DiskStat, StatCache, StatCacheEntry, lstat_path};
use crate::traits::{DirtyEntry, EntryKind, VersionSink};
use crate::tree::{
    TreeChange, apply_tree_changes_with_diff, collect_tree_blob_paths, lookup_blob_in_tree,
};

pub const MAX_NON_MARKDOWN_BYTES: u64 = 10 * 1024 * 1024;
const NANOS_PER_SEC: i128 = 1_000_000_000;
const REGULAR_FILE_MODE: i32 = 0o100_644;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SkipReason {
    ExceedsSizeLimit,
    OnlineOnly,
    Symlink,
    GitMetadata,
    Ignored,
    Directory,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedFile {
    pub path: String,
    pub size: Option<u64>,
    pub reason: SkipReason,
}

#[derive(Debug, Clone)]
pub struct SnapshotOptions {
    pub now_ns: i128,
    pub timeout: Option<Duration>,
    pub max_cas_retries: usize,
    pub message: Option<String>,
    pub restore_point: Option<String>,
    pub texts: BTreeMap<String, Arc<[u8]>>,
    pub gate: Option<Arc<CommitGate>>,
}

impl SnapshotOptions {
    pub fn at(now_ns: i128) -> Self {
        Self {
            now_ns,
            timeout: None,
            max_cas_retries: 3,
            message: None,
            restore_point: None,
            texts: BTreeMap::new(),
            gate: None,
        }
    }

    pub fn at_seconds(timestamp_secs: i64) -> Self {
        Self::at(i128::from(timestamp_secs) * NANOS_PER_SEC)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnapshotOutcome {
    pub commit_oid: Option<String>,
    pub tree_oid: String,
    pub files_hashed: usize,
    pub cache_hits: usize,
    pub versions_recorded: usize,
    pub skipped: Vec<SkippedFile>,
    pub index_error: Option<String>,
}

pub fn is_markdown_path(rel_path: &str) -> bool {
    Path::new(rel_path)
        .extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
}

pub fn is_git_metadata_path(rel_path: &str) -> bool {
    rel_path
        .split('/')
        .any(|component| component.eq_ignore_ascii_case(".git"))
}

pub fn update_snapshot_ref_cas(
    repo: &Repository,
    expected_parent: Option<Oid>,
    new_commit: Oid,
    reflog_message: &str,
) -> Result<(), GitError> {
    let expected_oid = expected_parent.unwrap_or_else(Oid::zero);
    match repo.reference_matching(SNAPSHOT_REF, new_commit, true, expected_oid, reflog_message) {
        Ok(_) => Ok(()),
        Err(err)
            if matches!(
                err.code(),
                ErrorCode::Modified | ErrorCode::Exists | ErrorCode::Locked
            ) =>
        {
            let actual = match repo.find_reference(SNAPSHOT_REF) {
                Ok(reference) => reference.target().map(|oid| oid.to_string()),
                Err(find_err) if find_err.code() == ErrorCode::NotFound => None,
                Err(_) => None,
            };
            Err(GitError::CasConflict {
                expected: expected_parent.map(|oid| oid.to_string()),
                actual,
            })
        }
        Err(err) => Err(GitError::Git(err)),
    }
}

pub fn commit_tree_cas(
    snapshot_repo: &SnapshotRepo,
    expected_parent: Option<Oid>,
    tree_oid: Oid,
    timestamp_secs: i64,
    message: &str,
) -> Result<Oid, GitError> {
    let repo = snapshot_repo.repo();
    let tree = repo.find_tree(tree_oid)?;
    let sig = snapshot_repo.signature(timestamp_secs)?;
    let parent_commit = match expected_parent {
        Some(oid) => Some(repo.find_commit(oid)?),
        None => None,
    };
    let parents: Vec<&git2::Commit<'_>> = parent_commit.iter().collect();
    let commit_oid = repo.commit(None, &sig, &sig, message, &tree, &parents)?;
    update_snapshot_ref_cas(repo, expected_parent, commit_oid, message)?;
    Ok(commit_oid)
}

pub struct SnapshotEngine {
    repo: SnapshotRepo,
    stat_cache: StatCache,
}

impl SnapshotEngine {
    pub fn open_or_init(
        vault_root: &Path,
        external_repo_dir: &Path,
        stat_cache: StatCache,
    ) -> Result<Self, GitError> {
        let repo = SnapshotRepo::open_or_init(vault_root, external_repo_dir)?;
        Ok(Self { repo, stat_cache })
    }

    pub fn from_parts(repo: SnapshotRepo, stat_cache: StatCache) -> Self {
        Self { repo, stat_cache }
    }

    pub fn snapshot_repo(&self) -> &SnapshotRepo {
        &self.repo
    }

    pub fn stat_cache(&self) -> &StatCache {
        &self.stat_cache
    }

    pub fn stat_cache_mut(&mut self) -> &mut StatCache {
        &mut self.stat_cache
    }

    pub fn snapshot_dirty<D: DirtyEntry, S: VersionSink>(
        &mut self,
        dirty: &[D],
        options: &SnapshotOptions,
        sink: &mut S,
    ) -> Result<SnapshotOutcome, GitError> {
        let deadline = options.timeout.map(|timeout| Instant::now() + timeout);
        let now_ns = options.now_ns;
        let timestamp_secs = i64::try_from(now_ns.div_euclid(NANOS_PER_SEC)).unwrap_or(0);
        let message = options
            .message
            .as_deref()
            .unwrap_or("anthology: auto-snapshot");

        if dirty.is_empty() && options.restore_point.is_none() && options.texts.is_empty() {
            let tree_oid = match self.repo.snapshot_tree_oid()? {
                Some(oid) => oid,
                None => self.repo.repo().treebuilder(None)?.write()?,
            };
            return Ok(SnapshotOutcome {
                commit_oid: None,
                tree_oid: tree_oid.to_string(),
                files_hashed: 0,
                cache_hits: 0,
                versions_recorded: 0,
                skipped: Vec::new(),
                index_error: None,
            });
        }

        let mut changes: BTreeMap<String, TreeChange> = BTreeMap::new();
        let mut skipped: Vec<SkippedFile> = Vec::new();
        let mut files_hashed = 0usize;
        let mut cache_hits = 0usize;

        for (rel_path, bytes) in &options.texts {
            check_deadline(deadline)?;
            self.process_text(rel_path, bytes, &mut changes, &mut skipped)?;
            files_hashed += 1;
        }

        for entry in dirty {
            check_deadline(deadline)?;
            let rel_path = entry.rel_path();
            if options.texts.contains_key(rel_path) {
                continue;
            }
            if is_git_metadata_path(rel_path) {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::GitMetadata,
                });
                continue;
            }
            if entry.is_online_only() {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::OnlineOnly,
                });
                continue;
            }
            if entry.is_symlink() {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::Symlink,
                });
                continue;
            }
            if entry.kind() == EntryKind::Directory {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::Directory,
                });
                continue;
            }

            let repo_path = self.repo.to_repo_path(rel_path)?;

            if entry.kind() == EntryKind::Deleted {
                self.stat_cache.remove(&repo_path);
                changes.insert(repo_path, TreeChange::Remove);
                continue;
            }

            if self.repo.is_ignored(rel_path) {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::Ignored,
                });
                continue;
            }

            self.process_file_on_disk(
                rel_path,
                &repo_path,
                now_ns,
                &mut changes,
                &mut skipped,
                &mut files_hashed,
                &mut cache_hits,
            )?;
        }

        self.commit_changes_with_cas(
            &changes,
            options,
            timestamp_secs,
            message,
            deadline,
            files_hashed,
            cache_hits,
            skipped,
            sink,
        )
    }

    pub fn snapshot_full<S: VersionSink>(
        &mut self,
        options: &SnapshotOptions,
        sink: &mut S,
    ) -> Result<SnapshotOutcome, GitError> {
        let deadline = options.timeout.map(|timeout| Instant::now() + timeout);
        let now_ns = options.now_ns;
        let timestamp_secs = i64::try_from(now_ns.div_euclid(NANOS_PER_SEC)).unwrap_or(0);
        let message = options
            .message
            .as_deref()
            .unwrap_or("anthology: auto-snapshot");

        let mut changes: BTreeMap<String, TreeChange> = BTreeMap::new();
        let mut skipped: Vec<SkippedFile> = Vec::new();
        let mut seen_repo_paths: HashSet<String> = HashSet::new();
        let mut files_hashed = 0usize;
        let mut cache_hits = 0usize;

        let vault_root = self.repo.vault_root().to_path_buf();
        self.walk_dir(
            &vault_root,
            "",
            now_ns,
            deadline,
            &mut changes,
            &mut skipped,
            &mut seen_repo_paths,
            &mut files_hashed,
            &mut cache_hits,
        )?;

        if let Some(prev_tree_oid) = self.repo.snapshot_tree_oid()? {
            let prev_paths = collect_tree_blob_paths(self.repo.repo(), prev_tree_oid)?;
            for repo_path in prev_paths.keys() {
                if self.repo.from_repo_path(repo_path).is_some()
                    && !seen_repo_paths.contains(repo_path)
                {
                    self.stat_cache.remove(repo_path);
                    changes.insert(repo_path.clone(), TreeChange::Remove);
                }
            }
        }

        self.commit_changes_with_cas(
            &changes,
            options,
            timestamp_secs,
            message,
            deadline,
            files_hashed,
            cache_hits,
            skipped,
            sink,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_dir(
        &mut self,
        dir: &Path,
        rel_prefix: &str,
        now_ns: i128,
        deadline: Option<Instant>,
        changes: &mut BTreeMap<String, TreeChange>,
        skipped: &mut Vec<SkippedFile>,
        seen_repo_paths: &mut HashSet<String>,
        files_hashed: &mut usize,
        cache_hits: &mut usize,
    ) -> Result<(), GitError> {
        check_deadline(deadline)?;
        let mut entries: Vec<_> = fs::read_dir(dir)?.collect::<Result<Vec<_>, _>>()?;
        entries.sort_by_key(|entry| entry.file_name());

        for entry in entries {
            check_deadline(deadline)?;
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                continue;
            };
            let rel_path = if rel_prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{rel_prefix}/{name}")
            };
            if is_git_metadata_path(&rel_path) {
                continue;
            }

            let abs_path = entry.path();
            let Some(stat) = lstat_path(&abs_path)? else {
                continue;
            };
            if stat.is_symlink {
                skipped.push(SkippedFile {
                    path: rel_path,
                    size: None,
                    reason: SkipReason::Symlink,
                });
                continue;
            }
            if self.repo.is_ignored(&rel_path) {
                skipped.push(SkippedFile {
                    path: rel_path,
                    size: None,
                    reason: SkipReason::Ignored,
                });
                continue;
            }
            if stat.is_dir {
                self.walk_dir(
                    &abs_path,
                    &rel_path,
                    now_ns,
                    deadline,
                    changes,
                    skipped,
                    seen_repo_paths,
                    files_hashed,
                    cache_hits,
                )?;
                continue;
            }

            let repo_path = self.repo.to_repo_path(&rel_path)?;
            seen_repo_paths.insert(repo_path.clone());

            if stat.online_only {
                skipped.push(SkippedFile {
                    path: rel_path,
                    size: Some(stat.size),
                    reason: SkipReason::OnlineOnly,
                });
                continue;
            }

            self.process_file_with_stat(
                &rel_path,
                &repo_path,
                &abs_path,
                stat,
                now_ns,
                changes,
                skipped,
                files_hashed,
                cache_hits,
            )?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn process_file_on_disk(
        &mut self,
        rel_path: &str,
        repo_path: &str,
        now_ns: i128,
        changes: &mut BTreeMap<String, TreeChange>,
        skipped: &mut Vec<SkippedFile>,
        files_hashed: &mut usize,
        cache_hits: &mut usize,
    ) -> Result<(), GitError> {
        let (abs_path, stat) = match lstat_checked_path(self.repo.vault_root(), rel_path)? {
            CheckedPath::Symlink => {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: None,
                    reason: SkipReason::Symlink,
                });
                return Ok(());
            }
            CheckedPath::Missing => {
                self.stat_cache.remove(repo_path);
                changes.insert(repo_path.to_owned(), TreeChange::Remove);
                return Ok(());
            }
            CheckedPath::Present(path, stat) => (path, stat),
        };
        if stat.online_only {
            skipped.push(SkippedFile {
                path: rel_path.to_owned(),
                size: Some(stat.size),
                reason: SkipReason::OnlineOnly,
            });
            return Ok(());
        }
        if stat.is_dir {
            skipped.push(SkippedFile {
                path: rel_path.to_owned(),
                size: None,
                reason: SkipReason::Directory,
            });
            return Ok(());
        }
        self.process_file_with_stat(
            rel_path,
            repo_path,
            &abs_path,
            stat,
            now_ns,
            changes,
            skipped,
            files_hashed,
            cache_hits,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn process_file_with_stat(
        &mut self,
        rel_path: &str,
        repo_path: &str,
        abs_path: &Path,
        stat: crate::stat_cache::DiskStat,
        now_ns: i128,
        changes: &mut BTreeMap<String, TreeChange>,
        skipped: &mut Vec<SkippedFile>,
        files_hashed: &mut usize,
        cache_hits: &mut usize,
    ) -> Result<(), GitError> {
        let is_md = is_markdown_path(rel_path);
        if !is_md && stat.size > MAX_NON_MARKDOWN_BYTES {
            skipped.push(SkippedFile {
                path: rel_path.to_owned(),
                size: Some(stat.size),
                reason: SkipReason::ExceedsSizeLimit,
            });
            return Ok(());
        }

        if let Some((oid, mode)) = self.stat_cache.lookup_clean(repo_path, &stat) {
            *cache_hits += 1;
            changes.insert(
                repo_path.to_owned(),
                TreeChange::Upsert {
                    oid,
                    file_mode: mode as i32,
                },
            );
            return Ok(());
        }

        let bytes = if is_md {
            fs::read(abs_path)?
        } else {
            let file = File::open(abs_path)?;
            let mut limited = file.take(MAX_NON_MARKDOWN_BYTES + 1);
            let mut buf = Vec::new();
            limited.read_to_end(&mut buf)?;
            if buf.len() as u64 > MAX_NON_MARKDOWN_BYTES {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: Some(buf.len() as u64),
                    reason: SkipReason::ExceedsSizeLimit,
                });
                return Ok(());
            }
            buf
        };

        let blob_oid = self.repo.repo().blob(&bytes)?;
        *files_hashed += 1;

        self.stat_cache.insert(
            repo_path.to_owned(),
            StatCacheEntry {
                mtime_ns: stat.mtime_ns,
                ctime_ns: stat.ctime_ns,
                size: stat.size,
                inode: stat.inode,
                file_mode: stat.file_mode,
                blob_oid: blob_oid.to_string(),
                recorded_at_ns: now_ns,
            },
        );
        changes.insert(
            repo_path.to_owned(),
            TreeChange::Upsert {
                oid: blob_oid,
                file_mode: stat.file_mode as i32,
            },
        );
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn commit_changes_with_cas<S: VersionSink>(
        &self,
        changes: &BTreeMap<String, TreeChange>,
        options: &SnapshotOptions,
        timestamp_secs: i64,
        message: &str,
        deadline: Option<Instant>,
        files_hashed: usize,
        cache_hits: usize,
        skipped: Vec<SkippedFile>,
        sink: &mut S,
    ) -> Result<SnapshotOutcome, GitError> {
        let restore_path = match options.restore_point.as_deref() {
            Some(rel_path) => Some(self.restore_point_path(rel_path, &skipped)?),
            None => None,
        };
        let message = match restore_path.as_deref() {
            Some(repo_path) => message_with_restore_point(message, repo_path)?,
            None => message.to_owned(),
        };
        let mut attempt = 0usize;
        loop {
            check_deadline(deadline)?;
            let parent_oid = self.repo.snapshot_tip()?;
            let prev_tree_oid = match parent_oid {
                Some(oid) => Some(self.repo.repo().find_commit(oid)?.tree_id()),
                None => None,
            };

            let (new_tree_oid, changed_blobs) =
                apply_tree_changes_with_diff(self.repo.repo(), prev_tree_oid, changes)?;

            let no_initial_content = prev_tree_oid.is_none()
                && changes
                    .values()
                    .all(|change| matches!(change, TreeChange::Remove));
            if restore_path.is_none() && (prev_tree_oid == Some(new_tree_oid) || no_initial_content)
            {
                return Ok(SnapshotOutcome {
                    commit_oid: None,
                    tree_oid: new_tree_oid.to_string(),
                    files_hashed,
                    cache_hits,
                    versions_recorded: 0,
                    skipped,
                    index_error: None,
                });
            }
            let restored = match restore_path.as_deref() {
                Some(repo_path) => {
                    let blob = lookup_blob_in_tree(self.repo.repo(), new_tree_oid, repo_path)?;
                    let (oid, _) = blob.ok_or_else(|| GitError::RestorePointMissing {
                        path: repo_path.to_owned(),
                    })?;
                    Some((repo_path, oid))
                }
                None => None,
            };

            check_deadline(deadline)?;
            if options.gate.as_ref().is_some_and(|gate| !gate.enter()) {
                return Err(GitError::Abandoned);
            }
            match commit_tree_cas(
                &self.repo,
                parent_oid,
                new_tree_oid,
                timestamp_secs,
                &message,
            ) {
                Ok(commit_oid) => {
                    let versions = version_records(
                        &self.repo,
                        changed_blobs,
                        restored,
                        commit_oid,
                        timestamp_secs,
                    );
                    let parent = parent_oid.map(|oid| oid.to_string());
                    let index_error = sink
                        .record_commit(&versions, parent.as_deref(), &commit_oid.to_string())
                        .err()
                        .map(|err| err.to_string());
                    return Ok(SnapshotOutcome {
                        commit_oid: Some(commit_oid.to_string()),
                        tree_oid: new_tree_oid.to_string(),
                        files_hashed,
                        cache_hits,
                        versions_recorded: versions.len(),
                        skipped,
                        index_error,
                    });
                }
                Err(GitError::CasConflict { .. }) if attempt < options.max_cas_retries => {
                    attempt += 1;
                }
                Err(err) => return Err(err),
            }
        }
    }

    fn restore_point_path(
        &self,
        rel_path: &str,
        skipped: &[SkippedFile],
    ) -> Result<String, GitError> {
        if let Some(file) = skipped.iter().find(|file| file.path == rel_path) {
            return Err(GitError::RestorePointSkipped {
                path: rel_path.to_owned(),
                reason: format!("{:?}", file.reason),
            });
        }
        self.repo.to_repo_path(rel_path)
    }

    fn process_text(
        &self,
        rel_path: &str,
        bytes: &[u8],
        changes: &mut BTreeMap<String, TreeChange>,
        skipped: &mut Vec<SkippedFile>,
    ) -> Result<(), GitError> {
        let size = bytes.len() as u64;
        let reason = if is_git_metadata_path(rel_path) {
            Some(SkipReason::GitMetadata)
        } else if self.repo.is_ignored(rel_path) {
            Some(SkipReason::Ignored)
        } else if !is_markdown_path(rel_path) && size > MAX_NON_MARKDOWN_BYTES {
            Some(SkipReason::ExceedsSizeLimit)
        } else {
            None
        };
        if let Some(reason) = reason {
            skipped.push(SkippedFile {
                path: rel_path.to_owned(),
                size: Some(size),
                reason,
            });
            return Ok(());
        }
        let file_mode = match lstat_checked_path(self.repo.vault_root(), rel_path)? {
            CheckedPath::Symlink => {
                skipped.push(SkippedFile {
                    path: rel_path.to_owned(),
                    size: Some(size),
                    reason: SkipReason::Symlink,
                });
                return Ok(());
            }
            CheckedPath::Present(_, stat) if !stat.is_dir => stat.file_mode as i32,
            CheckedPath::Present(..) | CheckedPath::Missing => REGULAR_FILE_MODE,
        };
        changes.insert(
            self.repo.to_repo_path(rel_path)?,
            TreeChange::Upsert {
                oid: self.repo.repo().blob(bytes)?,
                file_mode,
            },
        );
        Ok(())
    }
}

enum CheckedPath {
    Symlink,
    Missing,
    Present(std::path::PathBuf, DiskStat),
}

fn lstat_checked_path(vault_root: &Path, rel_path: &str) -> Result<CheckedPath, GitError> {
    let mut current = vault_root.to_path_buf();
    let mut last_stat = None;
    for component in rel_path.split('/') {
        current.push(component);
        match lstat_path(&current)? {
            Some(stat) if stat.is_symlink => return Ok(CheckedPath::Symlink),
            Some(stat) => last_stat = Some(stat),
            None => return Ok(CheckedPath::Missing),
        }
    }
    match last_stat {
        Some(stat) => Ok(CheckedPath::Present(current, stat)),
        None => Ok(CheckedPath::Missing),
    }
}

fn check_deadline(deadline: Option<Instant>) -> Result<(), GitError> {
    if let Some(limit) = deadline
        && Instant::now() >= limit
    {
        return Err(GitError::Timeout);
    }
    Ok(())
}
