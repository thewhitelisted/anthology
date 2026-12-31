use std::collections::HashMap;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use anthology_parse::{Inline, line_content, parse};

use crate::db::{
    Backlink, DbError, FileRecord, FtsHit, IndexedTask, LinkRecord, StoredFileMeta, TaskRecord,
    VaultDb,
};
use crate::disk_guard::{DiskHash, read_guarded};
use crate::links::{FilePath, Volume, link_key};
use crate::tasks::task_lines_from_doc;
use crate::watcher::{is_hidden, is_vault_relative};

const UTF8_BOM: &[u8] = &[0xEF, 0xBB, 0xBF];

pub struct VaultIndex {
    db: VaultDb,
    volume: Volume,
}

impl VaultIndex {
    pub fn open(db_path: &Path) -> Result<Self, DbError> {
        let mut may_recreate = true;
        let (db, _) = VaultDb::open_or_recreate(db_path, &mut may_recreate)?;
        Ok(Self {
            db,
            volume: Volume {
                case_sensitive: false,
            },
        })
    }

    pub fn open_in_memory() -> Result<Self, DbError> {
        let (db, _) = VaultDb::open_in_memory()?;
        Ok(Self {
            db,
            volume: Volume {
                case_sensitive: false,
            },
        })
    }

    pub fn from_db(db: VaultDb) -> Self {
        Self {
            db,
            volume: Volume {
                case_sensitive: false,
            },
        }
    }

    pub fn db(&self) -> &VaultDb {
        &self.db
    }

    pub fn db_mut(&mut self) -> &mut VaultDb {
        &mut self.db
    }

    pub fn volume(&self) -> Volume {
        self.volume
    }

    pub fn sync_vault_root(&mut self, root: &Path) -> Result<(), DbError> {
        let canonical = fs::canonicalize(root).map_err(|source| DbError::Io {
            path: root.to_path_buf(),
            source,
        })?;
        if !canonical.is_dir() {
            return Err(DbError::InvalidInput {
                message: format!("{} is not a directory", canonical.display()),
            });
        }

        let mut existing: HashMap<String, StoredFileMeta> = self
            .db
            .all_file_metas()?
            .into_iter()
            .map(|meta| (meta.path.clone(), meta))
            .collect();
        let mut to_upsert: Vec<FileRecord> = Vec::new();

        let mut stack = vec![PathBuf::new()];
        while let Some(folder) = stack.pop() {
            let dir_path = if folder.as_os_str().is_empty() {
                canonical.clone()
            } else {
                canonical.join(&folder)
            };
            let Ok(entries) = fs::read_dir(&dir_path) else {
                continue;
            };
            for entry in entries.flatten() {
                let name = entry.file_name();
                let rel = if folder.as_os_str().is_empty() {
                    PathBuf::from(&name)
                } else {
                    folder.join(&name)
                };
                let Ok(meta) = fs::symlink_metadata(entry.path()) else {
                    continue;
                };
                if meta.file_type().is_symlink() || !is_vault_relative(&rel) || is_hidden(&rel) {
                    continue;
                }
                if meta.is_dir() {
                    stack.push(rel);
                    continue;
                }
                if !meta.is_file() || !is_markdown_path(&rel) {
                    continue;
                }

                let path_str = normalize_rel_path(&rel);
                let mtime_ns = meta.mtime() * 1_000_000_000 + meta.mtime_nsec();
                let ctime_ns = meta.ctime() * 1_000_000_000 + meta.ctime_nsec();
                let size = meta.len();
                let inode = meta.ino();

                if let Some(prev) = existing.get(&path_str)
                    && prev.mtime_ns != 0
                    && prev.mtime_ns == mtime_ns
                    && prev.ctime_ns == ctime_ns
                    && prev.size == size
                    && prev.inode == inode
                {
                    existing.remove(&path_str);
                    continue;
                }

                let full_path = canonical.join(&rel);
                let Ok(read) = read_guarded(&full_path) else {
                    continue;
                };
                if let Some(record) = build_file_record(
                    &path_str,
                    &read.bytes,
                    read.disk_hash,
                    mtime_ns,
                    ctime_ns,
                    inode,
                    self.volume,
                ) {
                    existing.remove(&path_str);
                    to_upsert.push(record);
                }
            }
        }

        for removed_path in existing.keys() {
            let _ = self.db.delete_file(removed_path);
        }

        for record in to_upsert {
            let _ = self.db.upsert_file(&record);
        }

        Ok(())
    }

    fn canonical_path(&self, rel_path: &Path) -> String {
        let path_str = normalize_rel_path(rel_path);
        if !self.volume.case_sensitive {
            let folded = self.volume.key(&path_str);
            if let Ok(Some(existing)) = self.db.canonical_path_for_folded(&folded) {
                return existing;
            }
        }
        path_str
    }

    pub fn upsert_file_from_disk(
        &mut self,
        rel_path: &Path,
        full_path: &Path,
    ) -> Result<(), DbError> {
        let Ok(read) = read_guarded(full_path) else {
            let _ = self.remove_file(rel_path);
            return Ok(());
        };
        let (mtime_ns, ctime_ns, inode) = match fs::symlink_metadata(full_path) {
            Ok(meta) => (
                meta.mtime() * 1_000_000_000 + meta.mtime_nsec(),
                meta.ctime() * 1_000_000_000 + meta.ctime_nsec(),
                meta.ino(),
            ),
            Err(_) => (0, 0, 0),
        };
        let path_str = self.canonical_path(rel_path);
        if let Some(record) = build_file_record(
            &path_str,
            &read.bytes,
            read.disk_hash,
            mtime_ns,
            ctime_ns,
            inode,
            self.volume,
        ) {
            self.db.upsert_file(&record)?;
        } else {
            let _ = self.remove_file(rel_path);
        }
        Ok(())
    }

    pub fn upsert_file_from_bytes(
        &mut self,
        rel_path: &Path,
        bytes: &[u8],
        disk_hash: DiskHash,
    ) -> Result<(), DbError> {
        let path_str = self.canonical_path(rel_path);
        if let Some(record) = build_file_record(&path_str, bytes, disk_hash, 0, 0, 0, self.volume) {
            self.db.upsert_file(&record)?;
        }
        Ok(())
    }

    pub fn upsert_file_text(&mut self, rel_path: &Path, body: &str) -> Result<(), DbError> {
        let bytes = body.as_bytes();
        let disk_hash = DiskHash::of_bytes(bytes);
        self.upsert_file_from_bytes(rel_path, bytes, disk_hash)
    }

    pub fn remove_file(&mut self, rel_path: &Path) -> Result<bool, DbError> {
        let path_str = self.canonical_path(rel_path);
        self.db.delete_file(&path_str)
    }

    pub fn search_fts_with_body(
        &self,
        query: &str,
        limit: usize,
    ) -> Result<Vec<(FtsHit, String)>, DbError> {
        self.db.search_fts_with_body(query, limit)
    }

    pub fn backlinks_with_body(
        &self,
        target_rel_path: &Path,
    ) -> Result<Vec<(Backlink, String)>, DbError> {
        let path_str = normalize_rel_path(target_rel_path);
        let Ok(file_path) = FilePath::new(&path_str) else {
            return Ok(Vec::new());
        };
        let folded = self.volume.key(file_path.as_str());
        self.db.backlinks_with_body(&folded)
    }

    pub fn load_open_tasks(&self) -> Result<Vec<IndexedTask>, DbError> {
        self.db.load_open_tasks()
    }

    pub fn tasks_for_path(&self, rel_path: &Path) -> Result<Vec<IndexedTask>, DbError> {
        let path_str = self.canonical_path(rel_path);
        self.db.tasks_for_path(&path_str)
    }

    pub fn file_bytes(&self, rel_path: &Path) -> Result<Option<Vec<u8>>, DbError> {
        let path_str = self.canonical_path(rel_path);
        let Some((bom_len, body)) = self.db.file_body(&path_str)? else {
            return Ok(None);
        };
        let mut bytes = Vec::with_capacity(usize::from(bom_len) + body.len());
        if bom_len == 3 {
            bytes.extend_from_slice(UTF8_BOM);
        }
        bytes.extend_from_slice(body.as_bytes());
        Ok(Some(bytes))
    }
}

pub fn normalize_rel_path(rel_path: &Path) -> String {
    let raw = rel_path.to_string_lossy().replace('\\', "/");
    raw.trim_start_matches("./").to_owned()
}

fn is_markdown_path(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
}

fn build_file_record(
    path_str: &str,
    bytes: &[u8],
    disk_hash: DiskHash,
    mtime_ns: i64,
    ctime_ns: i64,
    inode: u64,
    volume: Volume,
) -> Option<FileRecord> {
    let (bom_len, raw) = if let Some(stripped) = bytes.strip_prefix(UTF8_BOM) {
        (3u8, stripped)
    } else {
        (0u8, bytes)
    };
    let body = std::str::from_utf8(raw).ok()?;
    let folded_path = volume.key(path_str);
    let source_file_path = FilePath::new(path_str).ok();

    let doc = parse(body);

    let mut links = Vec::new();
    for block in doc.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Link {
                    span,
                    label,
                    target,
                    ..
                } = inline
                    && let Some(raw_target) = target.slice(body)
                {
                    let label_text = label.slice(body).unwrap_or("").to_owned();
                    let target_folded = source_file_path
                        .as_ref()
                        .and_then(|src| link_key(volume, src, raw_target.as_bytes()))
                        .unwrap_or_default();
                    links.push(LinkRecord {
                        target_raw: raw_target.to_owned(),
                        target_folded,
                        label: label_text,
                        byte_start: span.start,
                        byte_end: span.end,
                    });
                }
            }
        }
    }

    let parsed_tasks = task_lines_from_doc(body, &doc);
    let mut tasks = Vec::with_capacity(parsed_tasks.len());
    for task in parsed_tasks {
        let line_range = line_content(body, task.byte_offset);
        let line_hash = *DiskHash::of_bytes(body[line_range].as_bytes()).as_bytes();
        tasks.push(TaskRecord {
            byte_offset: task.byte_offset,
            line_hash,
            status: task.state,
            text: task.text,
            parent_heading: None,
            dates: task.dates,
            repeat: task.repeat,
            priority: task.priority,
            flagged: task.invalid_tokens != 0 || task.repeat_past_max,
            inline_tags: Vec::new(),
        });
    }

    Some(FileRecord {
        path: path_str.to_owned(),
        folded_path,
        disk_hash,
        mtime_ns,
        ctime_ns,
        size: bytes.len() as u64,
        inode,
        bom_len,
        stale: false,
        indexed_at: 0,
        body: body.to_owned(),
        aliases: Vec::new(),
        links,
        tags: Vec::new(),
        tasks,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unified_index_serves_search_backlinks_and_tasks_from_one_sync() {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::create_dir_all(dir.path().join("projects")).expect("mkdir");
        fs::write(
            dir.path().join("projects/core.md"),
            "# Core\n\n- [ ] Ship engine @due(2026-12-15) !high #backend\n",
        )
        .expect("write core");
        fs::write(
            dir.path().join("overview.md"),
            "# Overview\n\nSee [Core](projects/core.md) for details.\n",
        )
        .expect("write overview");

        let db_path = dir.path().join(".index.db");
        let mut index = VaultIndex::open(&db_path).expect("open db");
        index.sync_vault_root(dir.path()).expect("sync vault");

        let hits = index
            .search_fts_with_body("engine", 10)
            .expect("fts search");
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].0.path, "projects/core.md");

        let backlinks = index
            .backlinks_with_body(Path::new("projects/core.md"))
            .expect("backlinks");
        assert_eq!(backlinks.len(), 1);
        assert_eq!(backlinks[0].0.source_path, "overview.md");
        assert_eq!(backlinks[0].0.label, "Core");

        let tasks = index.load_open_tasks().expect("tasks");
        assert_eq!(tasks.len(), 1);
        assert_eq!(tasks[0].path, "projects/core.md");
        assert_eq!(tasks[0].text, "Ship engine #backend");

        drop(index);

        let reopened = VaultIndex::open(&db_path).expect("reopen db");
        assert_eq!(
            reopened
                .search_fts_with_body("engine", 10)
                .expect("persisted fts")
                .len(),
            1
        );
        assert_eq!(
            reopened
                .backlinks_with_body(Path::new("projects/core.md"))
                .expect("persisted backlinks")
                .len(),
            1
        );
        assert_eq!(
            reopened.load_open_tasks().expect("persisted tasks").len(),
            1
        );
    }

    #[test]
    fn case_only_rename_preserves_backlinks_from_unchanged_note() {
        let dir = tempfile::tempdir().expect("tempdir");
        let upper = dir.path().join("Notes.md");
        let tmp = dir.path().join("Notes.tmp");
        let lower = dir.path().join("notes.md");
        fs::write(&upper, "# Notes\n").expect("write Notes.md");
        fs::write(
            dir.path().join("overview.md"),
            "# Overview\n\nSee [Notes](Notes.md).\n",
        )
        .expect("write overview.md");

        let mut index = VaultIndex::open_in_memory().expect("open");
        index.sync_vault_root(dir.path()).expect("initial sync");
        let before = index
            .backlinks_with_body(Path::new("Notes.md"))
            .expect("before");
        assert_eq!(before.len(), 1);
        assert_eq!(before[0].0.source_path, "overview.md");

        fs::rename(&upper, &tmp).expect("rename to tmp");
        fs::rename(&tmp, &lower).expect("rename to lowercase");
        index
            .sync_vault_root(dir.path())
            .expect("sync after rename");

        let after_lower = index
            .backlinks_with_body(Path::new("notes.md"))
            .expect("after lower");
        assert_eq!(after_lower.len(), 1);
        assert_eq!(after_lower[0].0.source_path, "overview.md");

        let after_upper = index
            .backlinks_with_body(Path::new("Notes.md"))
            .expect("after upper");
        assert_eq!(after_upper.len(), 1);
        assert_eq!(after_upper[0].0.source_path, "overview.md");
    }

    #[test]
    fn sync_removes_file_that_becomes_invalid_utf8() {
        let dir = tempfile::tempdir().expect("tempdir");
        let note = dir.path().join("note.md");
        fs::write(&note, "searchable alpha\n").expect("write note");

        let mut index = VaultIndex::open_in_memory().expect("open");
        index.sync_vault_root(dir.path()).expect("initial sync");
        assert_eq!(
            index.search_fts_with_body("alpha", 10).expect("fts").len(),
            1
        );

        fs::write(&note, [0xFFu8, 0xFE, 0xFD]).expect("write invalid utf8");
        index.sync_vault_root(dir.path()).expect("resync");
        assert!(
            index
                .search_fts_with_body("alpha", 10)
                .expect("fts after invalid")
                .is_empty()
        );
        assert!(
            index
                .file_bytes(Path::new("note.md"))
                .expect("file_bytes")
                .is_none()
        );
    }
}
