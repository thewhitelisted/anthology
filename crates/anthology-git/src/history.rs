use std::path::Path;

use git2::{Delta, ErrorCode, Oid, Patch, Repository, Sort, Tree};

use crate::error::GitError;
use crate::repo::{SNAPSHOT_REF, SnapshotRepo};
use crate::traits::{FileVersionRecord, VersionSink};
use crate::tree::{collect_tree_blob_paths, lookup_blob_in_tree};

pub const DEFAULT_HEAD_HISTORY_LIMIT: usize = 50;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VersionSource {
    Snapshot,
    GitCommit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VersionEntry {
    pub path: String,
    pub commit_oid: String,
    pub blob_oid: String,
    pub timestamp: i64,
    pub summary: String,
    pub source: VersionSource,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LineDiffStats {
    pub added: usize,
    pub removed: usize,
}

pub fn list_file_snapshots(
    snapshot_repo: &SnapshotRepo,
    vault_rel_path: &str,
    limit: usize,
) -> Result<Vec<VersionEntry>, GitError> {
    let Some(tip) = snapshot_repo.snapshot_tip()? else {
        return Ok(Vec::new());
    };
    list_file_history_from(
        snapshot_repo,
        tip,
        vault_rel_path,
        limit,
        VersionSource::Snapshot,
    )
}

pub fn list_head_commits(
    snapshot_repo: &SnapshotRepo,
    vault_rel_path: &str,
    limit: usize,
) -> Result<Vec<VersionEntry>, GitError> {
    let head_oid = match snapshot_repo.repo().head() {
        Ok(head) => match head.peel_to_commit() {
            Ok(commit) => commit.id(),
            Err(err)
                if matches!(
                    err.code(),
                    ErrorCode::UnbornBranch | ErrorCode::NotFound | ErrorCode::InvalidSpec
                ) =>
            {
                return Ok(Vec::new());
            }
            Err(err) => return Err(GitError::Git(err)),
        },
        Err(err) if matches!(err.code(), ErrorCode::UnbornBranch | ErrorCode::NotFound) => {
            return Ok(Vec::new());
        }
        Err(err) => return Err(GitError::Git(err)),
    };
    list_file_history_from(
        snapshot_repo,
        head_oid,
        vault_rel_path,
        limit,
        VersionSource::GitCommit,
    )
}

fn list_file_history_from(
    snapshot_repo: &SnapshotRepo,
    start_oid: Oid,
    vault_rel_path: &str,
    limit: usize,
    source: VersionSource,
) -> Result<Vec<VersionEntry>, GitError> {
    if limit == 0 {
        return Ok(Vec::new());
    }
    let repo_path = snapshot_repo.to_repo_path(vault_rel_path)?;
    let repo = snapshot_repo.repo();
    let mut revwalk = repo.revwalk()?;
    revwalk.set_sorting(Sort::TOPOLOGICAL | Sort::TIME)?;
    revwalk.push(start_oid)?;

    let mut entries = Vec::new();
    for oid_result in revwalk {
        let commit_oid = oid_result?;
        let commit = repo.find_commit(commit_oid)?;
        let current_blob =
            lookup_blob_in_tree(repo, commit.tree_id(), &repo_path)?.map(|(id, _)| id);
        let parent_blob = match commit.parent(0) {
            Ok(parent) => {
                lookup_blob_in_tree(repo, parent.tree_id(), &repo_path)?.map(|(id, _)| id)
            }
            Err(_) => None,
        };
        if let Some(blob_oid) = current_blob
            && current_blob != parent_blob
        {
            entries.push(VersionEntry {
                path: vault_rel_path.to_owned(),
                commit_oid: commit_oid.to_string(),
                blob_oid: blob_oid.to_string(),
                timestamp: commit.time().seconds(),
                summary: commit.summary().unwrap_or_default().to_owned(),
                source,
            });
            if entries.len() >= limit {
                break;
            }
        }
    }
    Ok(entries)
}

pub fn diff_blob_stats(
    snapshot_repo: &SnapshotRepo,
    old_blob_oid: Option<&str>,
    new_blob_oid: &str,
) -> Result<LineDiffStats, GitError> {
    let repo = snapshot_repo.repo();
    let old_bytes = match old_blob_oid {
        Some(oid_str) => {
            let oid =
                Oid::from_str(oid_str).map_err(|_| GitError::InvalidOid(oid_str.to_owned()))?;
            repo.find_blob(oid)?.content().to_vec()
        }
        None => Vec::new(),
    };
    let new_oid =
        Oid::from_str(new_blob_oid).map_err(|_| GitError::InvalidOid(new_blob_oid.to_owned()))?;
    let new_blob = repo.find_blob(new_oid)?;
    let new_bytes = new_blob.content();

    let patch = Patch::from_buffers(&old_bytes, None, new_bytes, None, None)?;
    let (_context, added, removed) = patch.line_stats()?;
    Ok(LineDiffStats { added, removed })
}

pub fn read_blob(snapshot_repo: &SnapshotRepo, blob_oid: &str) -> Result<Vec<u8>, GitError> {
    let oid = Oid::from_str(blob_oid).map_err(|_| GitError::InvalidOid(blob_oid.to_owned()))?;
    let blob = snapshot_repo.repo().find_blob(oid)?;
    Ok(blob.content().to_vec())
}

pub fn read_blob_utf8(snapshot_repo: &SnapshotRepo, blob_oid: &str) -> Result<String, GitError> {
    let bytes = read_blob(snapshot_repo, blob_oid)?;
    String::from_utf8(bytes).map_err(|_| GitError::NonUtf8Blob {
        oid: blob_oid.to_owned(),
    })
}

pub fn rebuild_versions_from_ref<S: VersionSink>(
    snapshot_repo: &SnapshotRepo,
    sink: &mut S,
) -> Result<usize, GitError> {
    sink.clear()
        .map_err(|err| GitError::VersionSink(err.to_string()))?;

    let Some(tip) = snapshot_repo.snapshot_tip()? else {
        return Ok(0);
    };

    let repo = snapshot_repo.repo();
    let mut chain = Vec::new();
    let mut current = Some(tip);
    while let Some(oid) = current {
        let commit = repo.find_commit(oid)?;
        chain.push(oid);
        current = commit.parent_id(0).ok();
    }
    chain.reverse();

    let mut total = 0usize;
    let mut prev_tree_oid: Option<Oid> = None;
    for commit_oid in chain {
        let commit = repo.find_commit(commit_oid)?;
        let tree_oid = commit.tree_id();
        let prev_tree = match prev_tree_oid {
            Some(oid) => Some(repo.find_tree(oid)?),
            None => None,
        };
        let tree = repo.find_tree(tree_oid)?;
        let records = diff_tree_versions(
            snapshot_repo,
            prev_tree.as_ref(),
            &tree,
            commit_oid,
            commit.time().seconds(),
        )?;
        if !records.is_empty() {
            total += records.len();
            sink.record_versions(&records)
                .map_err(|err| GitError::VersionSink(err.to_string()))?;
        }
        prev_tree_oid = Some(tree_oid);
    }

    Ok(total)
}

pub(crate) fn diff_tree_versions(
    snapshot_repo: &SnapshotRepo,
    parent_tree: Option<&Tree<'_>>,
    commit_tree: &Tree<'_>,
    commit_oid: Oid,
    timestamp: i64,
) -> Result<Vec<FileVersionRecord>, GitError> {
    let diff = snapshot_repo
        .repo()
        .diff_tree_to_tree(parent_tree, Some(commit_tree), None)?;
    let commit_oid_str = commit_oid.to_string();
    let mut records = Vec::new();
    for delta in diff.deltas() {
        if !matches!(
            delta.status(),
            Delta::Added | Delta::Modified | Delta::Typechange | Delta::Copied | Delta::Renamed
        ) {
            continue;
        }
        let new_file = delta.new_file();
        let Some(repo_rel) = new_file.path().and_then(|p| p.to_str()) else {
            continue;
        };
        let Some(vault_rel) = snapshot_repo.from_repo_path(repo_rel) else {
            continue;
        };
        let blob_oid = new_file.id();
        if blob_oid.is_zero() {
            continue;
        }
        records.push(FileVersionRecord {
            path: vault_rel,
            commit_oid: commit_oid_str.clone(),
            blob_oid: blob_oid.to_string(),
            timestamp,
        });
    }
    Ok(records)
}

fn open_existing_snapshot_repo(
    external_repo_dir: &Path,
    vault_root: Option<&Path>,
) -> Option<(Repository, Option<String>)> {
    if let Some(root) = vault_root
        && let Ok(canonical_vault) = std::fs::canonicalize(root)
        && let Ok(repo) = Repository::discover(&canonical_vault)
        && !repo.is_worktree()
        && let Some(workdir) = repo.workdir()
        && let Ok(canonical_workdir) = std::fs::canonicalize(workdir)
        && let Ok(rel) = canonical_vault.strip_prefix(&canonical_workdir)
    {
        let prefix = if rel.as_os_str().is_empty() {
            None
        } else {
            Some(rel.to_string_lossy().replace('\\', "/"))
        };
        return Some((repo, prefix));
    }
    if external_repo_dir.exists()
        && let Ok(repo) = Repository::open_bare(external_repo_dir)
    {
        return Some((repo, None));
    }
    None
}

pub fn snapshot_count_at(external_repo_dir: &Path, vault_root: Option<&Path>) -> usize {
    let Some((repo, _)) = open_existing_snapshot_repo(external_repo_dir, vault_root) else {
        return 0;
    };
    let Ok(reference) = repo.find_reference(SNAPSHOT_REF) else {
        return 0;
    };
    let Some(tip) = reference.target() else {
        return 0;
    };
    let Ok(mut revwalk) = repo.revwalk() else {
        return 0;
    };
    if revwalk.push(tip).is_err() {
        return 0;
    }
    revwalk.filter_map(Result::ok).count()
}

pub fn last_snapshot_paths_at(external_repo_dir: &Path, vault_root: Option<&Path>) -> Vec<String> {
    let Some((repo, prefix)) = open_existing_snapshot_repo(external_repo_dir, vault_root) else {
        return Vec::new();
    };
    let Ok(reference) = repo.find_reference(SNAPSHOT_REF) else {
        return Vec::new();
    };
    let Some(tip) = reference.target() else {
        return Vec::new();
    };
    let Ok(commit) = repo.find_commit(tip) else {
        return Vec::new();
    };
    let Ok(blobs) = collect_tree_blob_paths(&repo, commit.tree_id()) else {
        return Vec::new();
    };
    match prefix {
        None => blobs.into_keys().collect(),
        Some(prefix) => {
            let lead = format!("{prefix}/");
            blobs
                .into_keys()
                .filter_map(|p| p.strip_prefix(&lead).map(str::to_owned))
                .collect()
        }
    }
}
