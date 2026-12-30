use std::fs;
use std::path::{Component, Path, PathBuf};

use git2::{ErrorCode, Oid, Repository, Signature, Time};
use unicode_normalization::UnicodeNormalization;

use crate::error::GitError;

pub const SNAPSHOT_REF: &str = "refs/anthology/snapshots";
pub const DEFAULT_AUTHOR_NAME: &str = "Anthology";
pub const DEFAULT_AUTHOR_EMAIL: &str = "anthology@localhost";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RepoKind {
    Existing { git_dir: PathBuf, workdir: PathBuf },
    ExternalBare { repo_dir: PathBuf },
}

pub fn external_repo_path(app_support_dir: &Path, vault_id: &str) -> PathBuf {
    app_support_dir
        .join("vaults")
        .join(vault_id)
        .join("repo.git")
}

pub struct SnapshotRepo {
    repo: Repository,
    kind: RepoKind,
    vault_root: PathBuf,
    vault_prefix: Option<String>,
    precompose_unicode: bool,
}

impl SnapshotRepo {
    pub fn open_or_init(vault_root: &Path, external_repo_dir: &Path) -> Result<Self, GitError> {
        let canonical_vault = fs::canonicalize(vault_root)
            .map_err(|_| GitError::InvalidVaultRoot(vault_root.to_path_buf()))?;
        if !canonical_vault.is_dir() {
            return Err(GitError::InvalidVaultRoot(canonical_vault));
        }

        match Repository::discover(&canonical_vault) {
            Ok(repo) => {
                if repo.is_worktree() {
                    return Err(GitError::LinkedWorktree(canonical_vault));
                }
                if let Some(workdir) = repo.workdir() {
                    let canonical_workdir = fs::canonicalize(workdir)?;
                    if let Ok(rel) = canonical_vault.strip_prefix(&canonical_workdir) {
                        let precompose_unicode = read_precompose_unicode(&repo, false);
                        let vault_prefix = if rel.as_os_str().is_empty() {
                            None
                        } else {
                            Some(normalize_rel_components(rel, precompose_unicode)?)
                        };
                        let kind = RepoKind::Existing {
                            git_dir: repo.path().to_path_buf(),
                            workdir: canonical_workdir,
                        };
                        return Ok(Self {
                            repo,
                            kind,
                            vault_root: canonical_vault,
                            vault_prefix,
                            precompose_unicode,
                        });
                    }
                }
                open_or_init_external(canonical_vault, external_repo_dir)
            }
            Err(err) if err.code() == ErrorCode::NotFound => {
                open_or_init_external(canonical_vault, external_repo_dir)
            }
            Err(err) => Err(GitError::Git(err)),
        }
    }

    pub fn repo(&self) -> &Repository {
        &self.repo
    }

    pub fn kind(&self) -> &RepoKind {
        &self.kind
    }

    pub fn vault_root(&self) -> &Path {
        &self.vault_root
    }

    pub fn precompose_unicode(&self) -> bool {
        self.precompose_unicode
    }

    pub fn snapshot_tip(&self) -> Result<Option<Oid>, GitError> {
        match self.repo.find_reference(SNAPSHOT_REF) {
            Ok(reference) => Ok(reference.target()),
            Err(err) if err.code() == ErrorCode::NotFound => Ok(None),
            Err(err) => Err(GitError::Git(err)),
        }
    }

    pub fn snapshot_tree_oid(&self) -> Result<Option<Oid>, GitError> {
        let Some(tip) = self.snapshot_tip()? else {
            return Ok(None);
        };
        let commit = self.repo.find_commit(tip)?;
        Ok(Some(commit.tree_id()))
    }

    pub fn signature(&self, timestamp_secs: i64) -> Result<Signature<'static>, GitError> {
        let (name, email) = self.resolve_identity();
        let time = Time::new(timestamp_secs, 0);
        Ok(Signature::new(&name, &email, &time)?)
    }

    pub fn resolve_identity(&self) -> (String, String) {
        let config = self.repo.config().ok();
        let name = config
            .as_ref()
            .and_then(|cfg| cfg.get_string("user.name").ok())
            .map(|value| value.trim().to_owned())
            .filter(|value| !value.is_empty())
            .unwrap_or_else(|| DEFAULT_AUTHOR_NAME.to_owned());
        let email = config
            .as_ref()
            .and_then(|cfg| cfg.get_string("user.email").ok())
            .map(|value| value.trim().to_owned())
            .filter(|value| !value.is_empty())
            .unwrap_or_else(|| DEFAULT_AUTHOR_EMAIL.to_owned());
        (name, email)
    }

    pub fn to_repo_path(&self, vault_rel: &str) -> Result<String, GitError> {
        let normalized = normalize_vault_rel(vault_rel, self.precompose_unicode)?;
        Ok(match &self.vault_prefix {
            Some(prefix) => format!("{prefix}/{normalized}"),
            None => normalized,
        })
    }

    pub fn from_repo_path(&self, repo_rel: &str) -> Option<String> {
        match &self.vault_prefix {
            Some(prefix) => repo_rel
                .strip_prefix(prefix)
                .and_then(|rest| rest.strip_prefix('/'))
                .map(str::to_owned),
            None => Some(repo_rel.to_owned()),
        }
    }

    pub fn is_ignored(&self, vault_rel: &str) -> bool {
        match &self.kind {
            RepoKind::Existing { .. } => {
                let Ok(repo_rel) = self.to_repo_path(vault_rel) else {
                    return false;
                };
                self.repo
                    .is_path_ignored(Path::new(&repo_rel))
                    .unwrap_or(false)
            }
            RepoKind::ExternalBare { .. } => false,
        }
    }
}

fn open_or_init_external(
    canonical_vault: PathBuf,
    external_repo_dir: &Path,
) -> Result<SnapshotRepo, GitError> {
    let repo = if external_repo_dir.exists() {
        Repository::open_bare(external_repo_dir)?
    } else {
        fs::create_dir_all(external_repo_dir)?;
        let repo = Repository::init_bare(external_repo_dir)?;
        let mut config = repo.config()?;
        config.set_bool("core.precomposeUnicode", true)?;
        repo
    };
    let precompose_unicode = read_precompose_unicode(&repo, true);
    let canonical_repo = fs::canonicalize(external_repo_dir)?;
    Ok(SnapshotRepo {
        repo,
        kind: RepoKind::ExternalBare {
            repo_dir: canonical_repo,
        },
        vault_root: canonical_vault,
        vault_prefix: None,
        precompose_unicode,
    })
}

fn read_precompose_unicode(repo: &Repository, default: bool) -> bool {
    repo.config()
        .ok()
        .and_then(|cfg| cfg.get_bool("core.precomposeUnicode").ok())
        .unwrap_or(default)
}

pub fn normalize_vault_rel(rel: &str, precompose_unicode: bool) -> Result<String, GitError> {
    if rel.is_empty() || rel.contains('\0') {
        return Err(GitError::InvalidRelativePath(rel.to_owned()));
    }
    if rel.is_ascii()
        && !rel.starts_with('/')
        && !rel.ends_with('/')
        && !rel.contains("//")
        && !rel.contains('\\')
        && rel
            .split('/')
            .all(|c| !c.is_empty() && c != "." && c != "..")
    {
        return Ok(rel.to_owned());
    }
    normalize_rel_components(Path::new(rel), precompose_unicode)
}

fn normalize_rel_components(path: &Path, precompose_unicode: bool) -> Result<String, GitError> {
    let mut parts = Vec::new();
    for component in path.components() {
        match component {
            Component::Normal(part) => {
                let text = part
                    .to_str()
                    .ok_or_else(|| GitError::InvalidRelativePath(path.display().to_string()))?;
                if text.is_empty() || text.contains('\0') {
                    return Err(GitError::InvalidRelativePath(path.display().to_string()));
                }
                if precompose_unicode {
                    parts.push(text.nfc().collect::<String>());
                } else {
                    parts.push(text.to_owned());
                }
            }
            Component::CurDir
            | Component::ParentDir
            | Component::RootDir
            | Component::Prefix(_) => {
                return Err(GitError::InvalidRelativePath(path.display().to_string()));
            }
        }
    }
    if parts.is_empty() {
        return Err(GitError::InvalidRelativePath(path.display().to_string()));
    }
    Ok(parts.join("/"))
}
