use std::collections::BTreeMap;
use std::path::Path;

use git2::{ErrorCode, ObjectType, Oid, Repository};

use crate::error::GitError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TreeChange {
    Upsert { oid: Oid, file_mode: i32 },
    Remove,
}

pub fn apply_tree_changes(
    repo: &Repository,
    base_tree: Option<Oid>,
    changes: &BTreeMap<String, TreeChange>,
) -> Result<Oid, GitError> {
    let entries: Vec<(&str, TreeChange)> = changes.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    match apply_tree_changes_inner(repo, base_tree, &entries, "", true, None)? {
        Some(oid) => Ok(oid),
        None => Ok(repo.treebuilder(None)?.write()?),
    }
}

pub(crate) fn apply_tree_changes_with_diff(
    repo: &Repository,
    base_tree: Option<Oid>,
    changes: &BTreeMap<String, TreeChange>,
) -> Result<(Oid, Vec<(String, Oid)>), GitError> {
    let entries: Vec<(&str, TreeChange)> = changes.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    let mut changed_blobs = Vec::with_capacity(entries.len());
    let oid = match apply_tree_changes_inner(
        repo,
        base_tree,
        &entries,
        "",
        true,
        Some(&mut changed_blobs),
    )? {
        Some(oid) => oid,
        None => repo.treebuilder(None)?.write()?,
    };
    Ok((oid, changed_blobs))
}

fn apply_tree_changes_inner(
    repo: &Repository,
    base_tree: Option<Oid>,
    changes: &[(&str, TreeChange)],
    prefix: &str,
    is_root: bool,
    mut changed_blobs: Option<&mut Vec<(String, Oid)>>,
) -> Result<Option<Oid>, GitError> {
    if changes.is_empty() {
        return Ok(base_tree);
    }

    let base_tree_obj = match base_tree {
        Some(oid) => Some(repo.find_tree(oid)?),
        None => None,
    };
    let mut builder = repo.treebuilder(base_tree_obj.as_ref())?;

    let mut direct: Vec<(&str, TreeChange)> = Vec::new();
    let mut nested: BTreeMap<&str, Vec<(&str, TreeChange)>> = BTreeMap::new();

    for &(path, change) in changes {
        if let Some((head, tail)) = path.split_once('/') {
            nested.entry(head).or_default().push((tail, change));
        } else {
            direct.push((path, change));
        }
    }

    for (name, change) in direct {
        match change {
            TreeChange::Upsert { oid, file_mode } => {
                if let Some(out) = changed_blobs.as_deref_mut() {
                    let unchanged = builder.get(name)?.is_some_and(|entry| {
                        entry.kind() == Some(ObjectType::Blob)
                            && entry.id() == oid
                            && entry.filemode() == file_mode
                    });
                    if !unchanged && !oid.is_zero() {
                        let full = if prefix.is_empty() {
                            name.to_owned()
                        } else {
                            format!("{prefix}/{name}")
                        };
                        out.push((full, oid));
                    }
                }
                builder.insert(name, oid, file_mode)?;
            }
            TreeChange::Remove => {
                if builder.get(name)?.is_some() {
                    builder.remove(name)?;
                }
            }
        }
    }

    for (dir_name, sub_changes) in nested {
        let existing_sub = builder.get(dir_name)?.and_then(|entry| {
            if entry.kind() == Some(ObjectType::Tree) {
                Some(entry.id())
            } else {
                None
            }
        });
        let sub_prefix = if prefix.is_empty() {
            dir_name.to_owned()
        } else {
            format!("{prefix}/{dir_name}")
        };
        match apply_tree_changes_inner(
            repo,
            existing_sub,
            &sub_changes,
            &sub_prefix,
            false,
            changed_blobs.as_deref_mut(),
        )? {
            Some(sub_oid) => {
                builder.insert(dir_name, sub_oid, 0o040000)?;
            }
            None => {
                if existing_sub.is_some() {
                    builder.remove(dir_name)?;
                }
            }
        }
    }

    if !is_root && builder.is_empty() {
        return Ok(None);
    }

    Ok(Some(builder.write()?))
}

pub fn lookup_blob_in_tree(
    repo: &Repository,
    tree_oid: Oid,
    repo_path: &str,
) -> Result<Option<(Oid, i32)>, GitError> {
    let tree = repo.find_tree(tree_oid)?;
    match tree.get_path(Path::new(repo_path)) {
        Ok(entry) if entry.kind() == Some(ObjectType::Blob) => {
            Ok(Some((entry.id(), entry.filemode())))
        }
        Ok(_) => Ok(None),
        Err(err) if err.code() == ErrorCode::NotFound => Ok(None),
        Err(err) => Err(GitError::Git(err)),
    }
}

pub fn collect_tree_blob_paths(
    repo: &Repository,
    tree_oid: Oid,
) -> Result<BTreeMap<String, Oid>, GitError> {
    let mut paths = BTreeMap::new();
    collect_tree_recursive(repo, tree_oid, "", &mut paths)?;
    Ok(paths)
}

fn collect_tree_recursive(
    repo: &Repository,
    tree_oid: Oid,
    prefix: &str,
    out: &mut BTreeMap<String, Oid>,
) -> Result<(), GitError> {
    let tree = repo.find_tree(tree_oid)?;
    for entry in &tree {
        let Some(name) = entry.name() else {
            continue;
        };
        let full = if prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{prefix}/{name}")
        };
        match entry.kind() {
            Some(ObjectType::Blob) => {
                out.insert(full, entry.id());
            }
            Some(ObjectType::Tree) => {
                collect_tree_recursive(repo, entry.id(), &full, out)?;
            }
            _ => {}
        }
    }
    Ok(())
}
