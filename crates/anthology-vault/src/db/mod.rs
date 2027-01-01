pub mod schema;
pub mod types;

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::mem;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};

use rusqlite::types::ValueRef;
use rusqlite::{Connection, OptionalExtension, Row, TransactionBehavior, params};

use crate::agenda::{Priority, TaskState, priority_rank};
use crate::dates::{Interval, RepeatRule, Unit, format_date, parse_date};
use crate::disk_guard::DiskHash;
use crate::repeat::TaskDates;

pub use schema::SCHEMA_VERSION;
pub use types::{
    Backlink, DbError, FileRecord, FileVersion, FtsHit, IndexedTask, LinkRecord, OpenState,
    OutboundLink, StoredFileMeta, TagRecord, TagSource, TaskRecord,
};

pub struct VaultDb {
    conn: Connection,
}

impl VaultDb {
    pub fn open(path: impl AsRef<Path>) -> Result<(VaultDb, OpenState), DbError> {
        let path = path.as_ref();
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|source| DbError::Io {
                path: parent.to_path_buf(),
                source,
            })?;
        }
        let mut conn = Connection::open(path)?;
        let previous_version = read_user_version(&conn)?;
        match initialize(&mut conn).map_err(DbError::from) {
            Ok(state) => Ok((VaultDb { conn }, state)),
            Err(err)
                if err.is_damage()
                    && previous_version != 0
                    && previous_version != SCHEMA_VERSION =>
            {
                drop(conn);
                let (db, _) = VaultDb::recreate(path)?;
                Ok((db, OpenState::Recreated { previous_version }))
            }
            Err(err) => Err(err),
        }
    }

    pub fn recreate(path: impl AsRef<Path>) -> Result<(VaultDb, OpenState), DbError> {
        let path = path.as_ref();
        remove_db_files(path)?;
        VaultDb::open(path)
    }

    pub fn open_or_recreate(
        path: impl AsRef<Path>,
        may_recreate: &mut bool,
    ) -> Result<(VaultDb, OpenState), DbError> {
        let path = path.as_ref();
        VaultDb::open(path).or_else(|err| VaultDb::recreate_once(path, err, may_recreate))
    }

    pub fn recreate_once(
        path: impl AsRef<Path>,
        reason: DbError,
        may_recreate: &mut bool,
    ) -> Result<(VaultDb, OpenState), DbError> {
        if !reason.is_damage() || !mem::take(may_recreate) {
            return Err(reason);
        }
        let previous_version = 0;
        let (db, _) = VaultDb::recreate(path)?;
        Ok((db, OpenState::Recreated { previous_version }))
    }

    pub fn open_in_memory() -> Result<(VaultDb, OpenState), DbError> {
        let mut conn = Connection::open_in_memory()?;
        let state = initialize(&mut conn)?;
        Ok((VaultDb { conn }, state))
    }

    pub fn schema_version(&self) -> Result<i32, DbError> {
        Ok(read_user_version(&self.conn)?)
    }

    pub fn check_integrity(&self) -> Result<(), DbError> {
        let status: String = self
            .conn
            .query_row("PRAGMA quick_check(1)", [], |row| row.get(0))?;
        if status == "ok" {
            Ok(())
        } else {
            Err(DbError::IntegrityFailed { detail: status })
        }
    }

    pub fn connection(&self) -> &Connection {
        &self.conn
    }

    pub(crate) fn connection_mut(&mut self) -> &mut Connection {
        &mut self.conn
    }

    pub fn upsert_file(&mut self, record: &FileRecord) -> Result<i64, DbError> {
        validate_file_record(record)?;
        let size = usize_or_u64_to_i64(record.size, "files.size")?;
        let inode = record.inode as i64;
        let bom_len = i64::from(record.bom_len);
        let stale = i64::from(record.stale);

        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;

        let existing: Option<(i64, String)> = tx
            .query_row(
                "SELECT id, folded_path FROM files WHERE path = ?1",
                params![&record.path],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )
            .optional()?;

        let file_id = match existing {
            Some((existing_id, old_folded_path)) => {
                tx.execute(
                    "UPDATE files
                     SET folded_path = ?1,
                         disk_hash = ?2,
                         mtime_ns = ?3,
                         ctime_ns = ?4,
                         size = ?5,
                         inode = ?6,
                         bom_len = ?7,
                         stale = ?8,
                         indexed_at = ?9
                     WHERE id = ?10",
                    params![
                        &record.folded_path,
                        record.disk_hash.as_bytes().as_slice(),
                        record.mtime_ns,
                        record.ctime_ns,
                        size,
                        inode,
                        bom_len,
                        stale,
                        record.indexed_at,
                        existing_id,
                    ],
                )?;
                tx.execute(
                    "DELETE FROM aliases WHERE file_id = ?1",
                    params![existing_id],
                )?;
                tx.execute(
                    "DELETE FROM links WHERE source_file_id = ?1",
                    params![existing_id],
                )?;
                tx.execute("DELETE FROM tags WHERE file_id = ?1", params![existing_id])?;
                tx.execute("DELETE FROM tasks WHERE file_id = ?1", params![existing_id])?;
                tx.execute(
                    "DELETE FROM fts_notes WHERE rowid = ?1",
                    params![existing_id],
                )?;
                if old_folded_path != record.folded_path {
                    tx.execute(
                        "UPDATE links
                         SET target_file_id = NULL
                         WHERE target_file_id = ?1 AND target_folded != ?2",
                        params![existing_id, &record.folded_path],
                    )?;
                    tx.execute(
                        "UPDATE links
                         SET target_file_id = ?1
                         WHERE target_folded = ?2 AND target_file_id IS NULL",
                        params![existing_id, &record.folded_path],
                    )?;
                }
                existing_id
            }
            None => {
                tx.execute(
                    "INSERT INTO files (
                         path,
                         folded_path,
                         disk_hash,
                         mtime_ns,
                         ctime_ns,
                         size,
                         inode,
                         bom_len,
                         stale,
                         indexed_at
                     ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
                    params![
                        &record.path,
                        &record.folded_path,
                        record.disk_hash.as_bytes().as_slice(),
                        record.mtime_ns,
                        record.ctime_ns,
                        size,
                        inode,
                        bom_len,
                        stale,
                        record.indexed_at,
                    ],
                )?;
                let new_id = tx.last_insert_rowid();
                tx.execute(
                    "UPDATE links
                     SET target_file_id = ?1
                     WHERE target_folded = ?2 AND target_file_id IS NULL",
                    params![new_id, &record.folded_path],
                )?;
                new_id
            }
        };

        if !record.aliases.is_empty() {
            let mut stmt =
                tx.prepare_cached("INSERT INTO aliases (file_id, alias) VALUES (?1, ?2)")?;
            for alias in &record.aliases {
                stmt.execute(params![file_id, alias])?;
            }
        }

        if !record.links.is_empty() {
            let mut lookup_stmt = tx.prepare_cached(
                "SELECT id FROM files WHERE folded_path = ?1 ORDER BY id ASC LIMIT 1",
            )?;
            let mut insert_stmt = tx.prepare_cached(
                "INSERT INTO links (
                     source_file_id,
                     target_raw,
                     target_folded,
                     target_file_id,
                     label,
                     byte_start,
                     byte_end
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
            )?;
            for link in &record.links {
                let target_file_id: Option<i64> = lookup_stmt
                    .query_row(params![&link.target_folded], |row| row.get(0))
                    .optional()?;
                let byte_start = usize_to_i64(link.byte_start, "links.byte_start")?;
                let byte_end = usize_to_i64(link.byte_end, "links.byte_end")?;
                insert_stmt.execute(params![
                    file_id,
                    &link.target_raw,
                    &link.target_folded,
                    target_file_id,
                    &link.label,
                    byte_start,
                    byte_end,
                ])?;
            }
        }

        if !record.tags.is_empty() {
            let mut stmt = tx.prepare_cached(
                "INSERT INTO tags (file_id, tag, source, byte_start, byte_end)
                 VALUES (?1, ?2, ?3, ?4, ?5)",
            )?;
            for tag in &record.tags {
                let byte_start = match tag.byte_start {
                    Some(v) => Some(usize_to_i64(v, "tags.byte_start")?),
                    None => None,
                };
                let byte_end = match tag.byte_end {
                    Some(v) => Some(usize_to_i64(v, "tags.byte_end")?),
                    None => None,
                };
                stmt.execute(params![
                    file_id,
                    &tag.tag,
                    tag.source.as_str(),
                    byte_start,
                    byte_end,
                ])?;
            }
        }

        if !record.tasks.is_empty() {
            let mut stmt = tx.prepare_cached(
                "INSERT INTO tasks (
                     file_id,
                     byte_offset,
                     line_hash,
                     status,
                     text,
                     parent_heading,
                     sched,
                     due,
                     repeat_kind,
                     repeat_unit,
                     repeat_count,
                     priority,
                     flagged,
                     inline_tags
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14)",
            )?;
            for task in &record.tasks {
                let byte_offset = usize_to_i64(task.byte_offset, "tasks.byte_offset")?;
                let sched = task.dates.sched.map(format_date);
                let due = task.dates.due.map(format_date);
                let (repeat_kind, repeat_unit, repeat_count) = encode_repeat(task.repeat);
                let priority = i64::from(priority_rank(task.priority));
                let flagged = i64::from(task.flagged);
                let inline_tags = encode_inline_tags(&task.inline_tags)?;
                stmt.execute(params![
                    file_id,
                    byte_offset,
                    task.line_hash.as_slice(),
                    encode_task_status(task.status),
                    &task.text,
                    task.parent_heading.as_deref(),
                    sched.as_deref(),
                    due.as_deref(),
                    repeat_kind,
                    repeat_unit,
                    repeat_count,
                    priority,
                    flagged,
                    inline_tags,
                ])?;
            }
        }

        let aliases_joined = record.aliases.join("\n");
        tx.execute(
            "INSERT INTO fts_notes (rowid, path, aliases, body) VALUES (?1, ?2, ?3, ?4)",
            params![file_id, &record.path, aliases_joined, &record.body],
        )?;

        tx.commit()?;
        Ok(file_id)
    }

    pub fn delete_file(&mut self, path: &str) -> Result<bool, DbError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let existing: Option<i64> = tx
            .query_row(
                "SELECT id FROM files WHERE path = ?1",
                params![path],
                |row| row.get(0),
            )
            .optional()?;
        let Some(file_id) = existing else {
            return Ok(false);
        };
        tx.execute("DELETE FROM fts_notes WHERE rowid = ?1", params![file_id])?;
        tx.execute("DELETE FROM files WHERE id = ?1", params![file_id])?;
        tx.commit()?;
        Ok(true)
    }

    pub fn set_file_stale(&mut self, path: &str, stale: bool) -> Result<bool, DbError> {
        let updated = self.conn.execute(
            "UPDATE files SET stale = ?1 WHERE path = ?2",
            params![i64::from(stale), path],
        )?;
        Ok(updated > 0)
    }

    pub fn load_open_tasks(&self) -> Result<Vec<IndexedTask>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 t.id,
                 t.file_id,
                 f.path,
                 f.folded_path,
                 t.byte_offset,
                 t.line_hash,
                 t.status,
                 t.text,
                 t.parent_heading,
                 t.sched,
                 t.due,
                 t.repeat_kind,
                 t.repeat_unit,
                 t.repeat_count,
                 t.priority,
                 t.flagged,
                 t.inline_tags
             FROM tasks t
             INNER JOIN files f ON f.id = t.file_id
             WHERE t.status = 'open'",
        )?;
        let mut rows = stmt.query([])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_indexed_task(row)?);
        }
        Ok(out)
    }

    pub fn tasks_for_file(&self, file_id: i64) -> Result<Vec<IndexedTask>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 t.id,
                 t.file_id,
                 f.path,
                 f.folded_path,
                 t.byte_offset,
                 t.line_hash,
                 t.status,
                 t.text,
                 t.parent_heading,
                 t.sched,
                 t.due,
                 t.repeat_kind,
                 t.repeat_unit,
                 t.repeat_count,
                 t.priority,
                 t.flagged,
                 t.inline_tags
             FROM tasks t
             INNER JOIN files f ON f.id = t.file_id
             WHERE t.file_id = ?1
             ORDER BY t.byte_offset ASC",
        )?;
        let mut rows = stmt.query(params![file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_indexed_task(row)?);
        }
        Ok(out)
    }

    pub fn tasks_for_path(&self, path: &str) -> Result<Vec<IndexedTask>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 t.id,
                 t.file_id,
                 f.path,
                 f.folded_path,
                 t.byte_offset,
                 t.line_hash,
                 t.status,
                 t.text,
                 t.parent_heading,
                 t.sched,
                 t.due,
                 t.repeat_kind,
                 t.repeat_unit,
                 t.repeat_count,
                 t.priority,
                 t.flagged,
                 t.inline_tags
             FROM tasks t
             INNER JOIN files f ON f.id = t.file_id
             WHERE f.path = ?1
             ORDER BY t.byte_offset ASC",
        )?;
        let mut rows = stmt.query(params![path])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_indexed_task(row)?);
        }
        Ok(out)
    }

    pub fn canonical_path_for_folded(&self, folded_path: &str) -> Result<Option<String>, DbError> {
        self.conn
            .prepare_cached(
                "SELECT path FROM files WHERE folded_path = ?1 ORDER BY id ASC LIMIT 1",
            )?
            .query_row(params![folded_path], |row| row.get(0))
            .optional()
            .map_err(DbError::from)
    }

    pub fn file_body(&self, path: &str) -> Result<Option<(u8, String)>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT f.bom_len, n.body
             FROM files f
             INNER JOIN fts_notes n ON n.rowid = f.id
             WHERE f.path = ?1",
        )?;
        let mut rows = stmt.query(params![path])?;
        match rows.next()? {
            Some(row) => {
                let bom_i64: i64 = row.get(0)?;
                let bom_len = match bom_i64 {
                    0 => 0u8,
                    3 => 3u8,
                    other => {
                        return Err(DbError::InvalidStoredData {
                            column: "files.bom_len",
                            detail: format!("unexpected bom_len {other}"),
                        });
                    }
                };
                let body: String = row.get(1)?;
                Ok(Some((bom_len, body)))
            }
            None => Ok(None),
        }
    }

    pub fn backlinks_with_body(
        &self,
        target_folded: &str,
    ) -> Result<Vec<(Backlink, String)>, DbError> {
        let target_file_id: Option<i64> = self
            .conn
            .prepare_cached("SELECT id FROM files WHERE folded_path = ?1 ORDER BY id ASC LIMIT 1")?
            .query_row(params![target_folded], |row| row.get(0))
            .optional()?;
        let Some(target_file_id) = target_file_id else {
            return Ok(Vec::new());
        };
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 l.id,
                 l.source_file_id,
                 f.path,
                 f.folded_path,
                 l.target_raw,
                 l.target_folded,
                 l.target_file_id,
                 l.label,
                 l.byte_start,
                 l.byte_end,
                 n.body
             FROM links l
             INNER JOIN files f ON f.id = l.source_file_id
             INNER JOIN fts_notes n ON n.rowid = f.id
             WHERE l.target_file_id = ?1
             ORDER BY f.path ASC, l.byte_start ASC",
        )?;
        let mut rows = stmt.query(params![target_file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            let backlink = decode_backlink(row)?;
            let body: String = row.get(10)?;
            out.push((backlink, body));
        }
        Ok(out)
    }

    pub fn backlinks_for(&self, target_folded: &str) -> Result<Vec<Backlink>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 l.id,
                 l.source_file_id,
                 f.path,
                 f.folded_path,
                 l.target_raw,
                 l.target_folded,
                 l.target_file_id,
                 l.label,
                 l.byte_start,
                 l.byte_end
             FROM links l
             INNER JOIN files f ON f.id = l.source_file_id
             WHERE l.target_folded = ?1
             ORDER BY f.folded_path ASC, f.path ASC, l.byte_start ASC",
        )?;
        let mut rows = stmt.query(params![target_folded])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_backlink(row)?);
        }
        Ok(out)
    }

    pub fn backlinks_for_file_id(&self, target_file_id: i64) -> Result<Vec<Backlink>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 l.id,
                 l.source_file_id,
                 f.path,
                 f.folded_path,
                 l.target_raw,
                 l.target_folded,
                 l.target_file_id,
                 l.label,
                 l.byte_start,
                 l.byte_end
             FROM links l
             INNER JOIN files f ON f.id = l.source_file_id
             WHERE l.target_file_id = ?1
             ORDER BY f.folded_path ASC, f.path ASC, l.byte_start ASC",
        )?;
        let mut rows = stmt.query(params![target_file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_backlink(row)?);
        }
        Ok(out)
    }

    pub fn outbound_links(&self, file_id: i64) -> Result<Vec<OutboundLink>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 id,
                 source_file_id,
                 target_raw,
                 target_folded,
                 target_file_id,
                 label,
                 byte_start,
                 byte_end
             FROM links
             WHERE source_file_id = ?1
             ORDER BY byte_start ASC",
        )?;
        let mut rows = stmt.query(params![file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            let (byte_start, byte_end) = decode_span(row, 6, LINK_SPAN)?;
            out.push(OutboundLink {
                id: row.get(0)?,
                source_file_id: row.get(1)?,
                target_raw: row.get(2)?,
                target_folded: row.get(3)?,
                target_file_id: row.get(4)?,
                label: row.get(5)?,
                byte_start,
                byte_end,
            });
        }
        Ok(out)
    }

    pub fn search_fts(&self, query: &str, limit: usize) -> Result<Vec<FtsHit>, DbError> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        let Some(sanitized) = sanitize_fts_query(query) else {
            return Ok(Vec::new());
        };
        let limit_i64 = i64::try_from(limit).unwrap_or(i64::MAX);
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 rowid,
                 path,
                 snippet(fts_notes, 2, '[', ']', '...', 16),
                 bm25(fts_notes)
             FROM fts_notes
             WHERE fts_notes MATCH ?1
             ORDER BY bm25(fts_notes) ASC, rowid ASC
             LIMIT ?2",
        )?;
        let mut rows = stmt.query(params![sanitized, limit_i64])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(FtsHit {
                file_id: row.get(0)?,
                path: row.get(1)?,
                snippet: row.get(2)?,
                rank: row.get(3)?,
            });
        }
        Ok(out)
    }

    pub fn search_fts_with_body(
        &self,
        query: &str,
        limit: usize,
    ) -> Result<Vec<(FtsHit, String)>, DbError> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        let Some(sanitized) = sanitize_fts_query(query) else {
            return Ok(Vec::new());
        };
        let limit_i64 = i64::try_from(limit).unwrap_or(i64::MAX);
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 rowid,
                 path,
                 snippet(fts_notes, 2, '[', ']', '...', 16),
                 bm25(fts_notes),
                 body
             FROM fts_notes
             WHERE fts_notes MATCH ?1
             ORDER BY bm25(fts_notes) ASC, rowid ASC
             LIMIT ?2",
        )?;
        let mut rows = stmt.query(params![sanitized, limit_i64])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            let hit = FtsHit {
                file_id: row.get(0)?,
                path: row.get(1)?,
                snippet: row.get(2)?,
                rank: row.get(3)?,
            };
            let body: String = row.get(4)?;
            out.push((hit, body));
        }
        Ok(out)
    }

    pub fn record_file_version(&mut self, entry: &FileVersion) -> Result<(), DbError> {
        self.conn.execute(
            "INSERT INTO file_versions (path, commit_oid, blob_oid, timestamp, restore_point)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(path, commit_oid) DO UPDATE SET
                 blob_oid = excluded.blob_oid,
                 timestamp = excluded.timestamp,
                 restore_point = excluded.restore_point",
            params![
                &entry.path,
                &entry.commit_oid,
                &entry.blob_oid,
                entry.timestamp,
                entry.restore_point,
            ],
        )?;
        Ok(())
    }

    pub fn record_file_versions(&mut self, entries: &[FileVersion]) -> Result<(), DbError> {
        if entries.is_empty() {
            return Ok(());
        }
        let tx = self.conn.transaction()?;
        {
            let mut stmt = tx.prepare_cached(
                "INSERT INTO file_versions (path, commit_oid, blob_oid, timestamp, restore_point)
                 VALUES (?1, ?2, ?3, ?4, ?5)
                 ON CONFLICT(path, commit_oid) DO UPDATE SET
                     blob_oid = excluded.blob_oid,
                     timestamp = excluded.timestamp,
                 restore_point = excluded.restore_point",
            )?;
            for entry in entries {
                stmt.execute(params![
                    &entry.path,
                    &entry.commit_oid,
                    &entry.blob_oid,
                    entry.timestamp,
                    entry.restore_point,
                ])?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    pub fn clear_file_versions(&mut self) -> Result<(), DbError> {
        self.conn.execute("DELETE FROM file_versions", [])?;
        Ok(())
    }

    pub fn count_file_versions(&self) -> Result<usize, DbError> {
        let count: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM file_versions", [], |row| row.get(0))?;
        Ok(usize::try_from(count).unwrap_or(0))
    }

    pub fn list_file_versions(&self, path: &str) -> Result<Vec<FileVersion>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT path, commit_oid, blob_oid, timestamp, restore_point
             FROM file_versions
             WHERE path = ?1
             ORDER BY timestamp DESC, commit_oid ASC",
        )?;
        let mut rows = stmt.query(params![path])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(FileVersion {
                path: row.get(0)?,
                commit_oid: row.get(1)?,
                blob_oid: row.get(2)?,
                timestamp: row.get(3)?,
                restore_point: row.get(4)?,
            });
        }
        Ok(out)
    }

    pub fn list_file_versions_limited(
        &self,
        path: &str,
        limit: usize,
    ) -> Result<Vec<FileVersion>, DbError> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        let limit_i64 = i64::try_from(limit).unwrap_or(i64::MAX);
        let mut stmt = self.conn.prepare_cached(
            "SELECT path, commit_oid, blob_oid, timestamp, restore_point
             FROM file_versions
             WHERE path = ?1
             ORDER BY timestamp DESC, commit_oid ASC
             LIMIT ?2",
        )?;
        let mut rows = stmt.query(params![path, limit_i64])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(FileVersion {
                path: row.get(0)?,
                commit_oid: row.get(1)?,
                blob_oid: row.get(2)?,
                timestamp: row.get(3)?,
                restore_point: row.get(4)?,
            });
        }
        Ok(out)
    }

    pub fn all_file_metas(&self) -> Result<Vec<StoredFileMeta>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 id,
                 path,
                 folded_path,
                 disk_hash,
                 mtime_ns,
                 ctime_ns,
                 size,
                 inode,
                 bom_len,
                 stale,
                 indexed_at
             FROM files
             ORDER BY path ASC",
        )?;
        let mut rows = stmt.query([])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(decode_file_meta(row)?);
        }
        Ok(out)
    }

    pub fn file_by_path(&self, path: &str) -> Result<Option<StoredFileMeta>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT
                 id,
                 path,
                 folded_path,
                 disk_hash,
                 mtime_ns,
                 ctime_ns,
                 size,
                 inode,
                 bom_len,
                 stale,
                 indexed_at
             FROM files
             WHERE path = ?1",
        )?;
        let mut rows = stmt.query(params![path])?;
        match rows.next()? {
            Some(row) => Ok(Some(decode_file_meta(row)?)),
            None => Ok(None),
        }
    }

    pub fn aliases_for(&self, file_id: i64) -> Result<Vec<String>, DbError> {
        let mut stmt = self
            .conn
            .prepare_cached("SELECT alias FROM aliases WHERE file_id = ?1 ORDER BY rowid ASC")?;
        let mut rows = stmt.query(params![file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            out.push(row.get(0)?);
        }
        Ok(out)
    }

    pub fn tags_for(&self, file_id: i64) -> Result<Vec<TagRecord>, DbError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT tag, source, byte_start, byte_end
             FROM tags
             WHERE file_id = ?1
             ORDER BY rowid ASC",
        )?;
        let mut rows = stmt.query(params![file_id])?;
        let mut out = Vec::new();
        while let Some(row) = rows.next()? {
            let source_str: String = row.get(1)?;
            let span = match (row.get_ref(2)?, row.get_ref(3)?) {
                (ValueRef::Null, ValueRef::Null) => None,
                _ => Some(decode_span(row, 2, TAG_SPAN)?),
            };
            out.push(TagRecord {
                tag: row.get(0)?,
                source: TagSource::parse(&source_str)?,
                byte_start: span.map(|(start, _)| start),
                byte_end: span.map(|(_, end)| end),
            });
        }
        Ok(out)
    }
}

fn configure_connection(conn: &Connection) -> Result<(), rusqlite::Error> {
    conn.execute_batch(
        "PRAGMA busy_timeout = 5000;
         PRAGMA journal_mode = WAL;
         PRAGMA foreign_keys = ON;
         PRAGMA synchronous = NORMAL;
         PRAGMA wal_autocheckpoint = 100;
         PRAGMA journal_size_limit = 1048576;",
    )
}

fn read_user_version(conn: &Connection) -> Result<i32, rusqlite::Error> {
    conn.query_row("PRAGMA user_version", [], |row| row.get(0))
}

fn count_user_objects(conn: &Connection) -> Result<i64, rusqlite::Error> {
    conn.query_row(
        "SELECT COUNT(*) FROM sqlite_master
         WHERE type IN ('table', 'view', 'index', 'trigger')
           AND name NOT LIKE 'sqlite_%'",
        [],
        |row| row.get(0),
    )
}

fn has_all_required_tables(conn: &Connection) -> Result<bool, rusqlite::Error> {
    let mut stmt = conn.prepare(
        "SELECT name FROM sqlite_master
         WHERE type = 'table' AND name NOT LIKE 'sqlite_%'",
    )?;
    let mut rows = stmt.query([])?;
    let mut names = BTreeSet::new();
    while let Some(row) = rows.next()? {
        let name: String = row.get(0)?;
        names.insert(name);
    }
    Ok(schema::REQUIRED_TABLES
        .iter()
        .all(|required| names.contains(*required)))
}

fn initialize(conn: &mut Connection) -> Result<OpenState, rusqlite::Error> {
    configure_connection(conn)?;
    if is_current(conn)? {
        return Ok(OpenState::Ready);
    }
    conn.execute_batch("PRAGMA foreign_keys = OFF;")?;
    let state = build_schema(conn)?;
    conn.execute_batch("PRAGMA foreign_keys = ON;")?;
    Ok(state)
}

fn is_current(conn: &Connection) -> Result<bool, rusqlite::Error> {
    Ok(read_user_version(conn)? == SCHEMA_VERSION && has_all_required_tables(conn)?)
}

fn build_schema(conn: &mut Connection) -> Result<OpenState, rusqlite::Error> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    if is_current(&tx)? {
        return Ok(OpenState::Ready);
    }
    let previous_version = read_user_version(&tx)?;
    let state = if previous_version == 0 && count_user_objects(&tx)? == 0 {
        OpenState::Fresh
    } else {
        OpenState::Recreated { previous_version }
    };
    drop_objects(&tx, "view", "DROP VIEW IF EXISTS")?;
    drop_objects(&tx, "trigger", "DROP TRIGGER IF EXISTS")?;
    drop_objects(&tx, "table", "DROP TABLE IF EXISTS")?;
    tx.execute_batch(schema::CREATE_SCHEMA_SQL)?;
    tx.execute_batch(&format!("PRAGMA user_version = {SCHEMA_VERSION};"))?;
    tx.commit()?;
    Ok(state)
}

fn drop_objects(conn: &Connection, kind: &str, drop_prefix: &str) -> Result<(), rusqlite::Error> {
    let mut stmt = conn.prepare(
        "SELECT name FROM sqlite_master
         WHERE type = ?1 AND name NOT LIKE 'sqlite_%'",
    )?;
    let mut rows = stmt.query(params![kind])?;
    let mut names = Vec::new();
    while let Some(row) = rows.next()? {
        names.push(row.get::<_, String>(0)?);
    }
    drop(rows);
    drop(stmt);
    for name in names {
        let escaped = escape_identifier(&name);
        conn.execute_batch(&format!("{drop_prefix} \"{escaped}\";"))?;
    }
    Ok(())
}

fn escape_identifier(ident: &str) -> String {
    ident.replace('"', "\"\"")
}

fn sidecar_path(base: &Path, suffix: &str) -> PathBuf {
    let mut os = base.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

fn remove_file_if_exists(path: &Path) -> Result<(), DbError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(source) => Err(DbError::Io {
            path: path.to_path_buf(),
            source,
        }),
    }
}

fn remove_db_files(path: &Path) -> Result<(), DbError> {
    remove_file_if_exists(path)?;
    remove_file_if_exists(&sidecar_path(path, "-wal"))?;
    remove_file_if_exists(&sidecar_path(path, "-shm"))?;
    Ok(())
}

fn validate_file_record(record: &FileRecord) -> Result<(), DbError> {
    if record.bom_len != 0 && record.bom_len != 3 {
        return Err(DbError::InvalidInput {
            message: format!("bom_len must be 0 or 3, got {}", record.bom_len),
        });
    }
    for link in &record.links {
        if link.byte_end < link.byte_start {
            return Err(DbError::InvalidInput {
                message: format!(
                    "link byte_end ({}) < byte_start ({})",
                    link.byte_end, link.byte_start
                ),
            });
        }
    }
    for tag in &record.tags {
        match (tag.byte_start, tag.byte_end) {
            (None, None) => {}
            (Some(start), Some(end)) if end >= start => {}
            (Some(start), Some(end)) => {
                return Err(DbError::InvalidInput {
                    message: format!("tag byte_end ({end}) < byte_start ({start})"),
                });
            }
            (Some(_), None) => {
                return Err(DbError::InvalidInput {
                    message: "tag byte_start set without byte_end".to_owned(),
                });
            }
            (None, Some(_)) => {
                return Err(DbError::InvalidInput {
                    message: "tag byte_end set without byte_start".to_owned(),
                });
            }
        }
    }
    Ok(())
}

fn usize_to_i64(value: usize, field: &'static str) -> Result<i64, DbError> {
    i64::try_from(value).map_err(|_| DbError::InvalidInput {
        message: format!("{field} value {value} exceeds SQLite INTEGER range"),
    })
}

fn usize_or_u64_to_i64(value: u64, field: &'static str) -> Result<i64, DbError> {
    i64::try_from(value).map_err(|_| DbError::InvalidInput {
        message: format!("{field} value {value} exceeds SQLite INTEGER range"),
    })
}

fn i64_to_usize(value: i64, column: &'static str) -> Result<usize, DbError> {
    usize::try_from(value).map_err(|_| DbError::InvalidStoredData {
        column,
        detail: format!("negative or out-of-range integer {value}"),
    })
}

const LINK_SPAN: [&str; 2] = ["links.byte_start", "links.byte_end"];
const TAG_SPAN: [&str; 2] = ["tags.byte_start", "tags.byte_end"];

fn decode_span(
    row: &Row<'_>,
    at: usize,
    [start_column, end_column]: [&'static str; 2],
) -> Result<(usize, usize), DbError> {
    let start = i64_to_usize(row.get(at)?, start_column)?;
    let end = i64_to_usize(row.get(at + 1)?, end_column)?;
    if end < start {
        return Err(DbError::InvalidStoredData {
            column: end_column,
            detail: format!("{end} is before the start {start}"),
        });
    }
    Ok((start, end))
}

fn encode_task_status(status: TaskState) -> &'static str {
    match status {
        TaskState::Open => "open",
        TaskState::Done => "done",
        TaskState::Cancelled => "cancelled",
    }
}

fn decode_task_status(raw: &str) -> Result<TaskState, DbError> {
    match raw {
        "open" => Ok(TaskState::Open),
        "done" => Ok(TaskState::Done),
        "cancelled" => Ok(TaskState::Cancelled),
        other => Err(DbError::InvalidStoredData {
            column: "tasks.status",
            detail: format!("unexpected status {other:?}"),
        }),
    }
}

fn encode_repeat(
    repeat: Option<RepeatRule>,
) -> (Option<&'static str>, Option<&'static str>, Option<i64>) {
    let Some(rule) = repeat else {
        return (None, None, None);
    };
    let (kind, interval) = match rule {
        RepeatRule::Every(interval) => ("every", interval),
        RepeatRule::After(interval) => ("after", interval),
    };
    let unit = match interval.unit {
        Unit::Day => "d",
        Unit::Week => "w",
        Unit::Month => "m",
        Unit::Year => "y",
    };
    (
        Some(kind),
        Some(unit),
        Some(i64::from(interval.count.get())),
    )
}

fn decode_repeat(
    kind: Option<String>,
    unit: Option<String>,
    count: Option<i64>,
) -> Result<Option<RepeatRule>, DbError> {
    match (kind, unit, count) {
        (None, None, None) => Ok(None),
        (Some(kind), Some(unit), Some(count)) => {
            let count_u32 = u32::try_from(count).map_err(|_| DbError::InvalidStoredData {
                column: "tasks.repeat_count",
                detail: format!("repeat_count out of range: {count}"),
            })?;
            let count = NonZeroU32::new(count_u32).ok_or_else(|| DbError::InvalidStoredData {
                column: "tasks.repeat_count",
                detail: "repeat_count must be positive".to_owned(),
            })?;
            let unit = match unit.as_str() {
                "d" => Unit::Day,
                "w" => Unit::Week,
                "m" => Unit::Month,
                "y" => Unit::Year,
                other => {
                    return Err(DbError::InvalidStoredData {
                        column: "tasks.repeat_unit",
                        detail: format!("unexpected repeat_unit {other:?}"),
                    });
                }
            };
            let interval = Interval { count, unit };
            match kind.as_str() {
                "every" => Ok(Some(RepeatRule::Every(interval))),
                "after" => Ok(Some(RepeatRule::After(interval))),
                other => Err(DbError::InvalidStoredData {
                    column: "tasks.repeat_kind",
                    detail: format!("unexpected repeat_kind {other:?}"),
                }),
            }
        }
        _ => Err(DbError::InvalidStoredData {
            column: "tasks.repeat_kind",
            detail: "incomplete repeat tuple".to_owned(),
        }),
    }
}

fn decode_priority(raw: i64) -> Result<Option<Priority>, DbError> {
    match raw {
        0 => Ok(Some(Priority::High)),
        1 => Ok(Some(Priority::Med)),
        2 => Ok(None),
        3 => Ok(Some(Priority::Low)),
        other => Err(DbError::InvalidStoredData {
            column: "tasks.priority",
            detail: format!("unexpected priority rank {other}"),
        }),
    }
}

fn encode_inline_tags(tags: &[String]) -> Result<String, DbError> {
    if tags.is_empty() {
        return Ok("[]".to_owned());
    }
    serde_json::to_string(tags).map_err(|err| DbError::InvalidInput {
        message: format!("failed to serialize inline_tags: {err}"),
    })
}

fn decode_inline_tags(raw: &str) -> Result<Vec<String>, DbError> {
    if raw == "[]" {
        return Ok(Vec::new());
    }
    serde_json::from_str(raw).map_err(|err| DbError::InvalidStoredData {
        column: "tasks.inline_tags",
        detail: err.to_string(),
    })
}

fn decode_hash32(bytes: &[u8], column: &'static str) -> Result<[u8; 32], DbError> {
    bytes.try_into().map_err(|_| DbError::InvalidStoredData {
        column,
        detail: format!("expected 32 bytes, got {}", bytes.len()),
    })
}

fn decode_file_meta(row: &Row<'_>) -> Result<StoredFileMeta, DbError> {
    let hash_bytes: Vec<u8> = row.get(3)?;
    let disk_hash = DiskHash::from_bytes(decode_hash32(&hash_bytes, "files.disk_hash")?);
    let size_i64: i64 = row.get(6)?;
    let size = u64::try_from(size_i64).map_err(|_| DbError::InvalidStoredData {
        column: "files.size",
        detail: format!("negative file size {size_i64}"),
    })?;
    let inode_i64: i64 = row.get(7)?;
    let bom_i64: i64 = row.get(8)?;
    let bom_len = match bom_i64 {
        0 => 0u8,
        3 => 3u8,
        other => {
            return Err(DbError::InvalidStoredData {
                column: "files.bom_len",
                detail: format!("unexpected bom_len {other}"),
            });
        }
    };
    let stale_i64: i64 = row.get(9)?;
    let stale = match stale_i64 {
        0 => false,
        1 => true,
        other => {
            return Err(DbError::InvalidStoredData {
                column: "files.stale",
                detail: format!("unexpected stale flag {other}"),
            });
        }
    };
    Ok(StoredFileMeta {
        id: row.get(0)?,
        path: row.get(1)?,
        folded_path: row.get(2)?,
        disk_hash,
        mtime_ns: row.get(4)?,
        ctime_ns: row.get(5)?,
        size,
        inode: inode_i64 as u64,
        bom_len,
        stale,
        indexed_at: row.get(10)?,
    })
}

fn decode_indexed_task(row: &Row<'_>) -> Result<IndexedTask, DbError> {
    let byte_offset = i64_to_usize(row.get(4)?, "tasks.byte_offset")?;
    let line_hash_bytes: Vec<u8> = row.get(5)?;
    let line_hash = decode_hash32(&line_hash_bytes, "tasks.line_hash")?;
    let status_str: String = row.get(6)?;
    let status = decode_task_status(&status_str)?;
    let sched_str: Option<String> = row.get(9)?;
    let due_str: Option<String> = row.get(10)?;
    let sched = match sched_str {
        Some(s) => Some(parse_date(&s).map_err(|err| DbError::InvalidStoredData {
            column: "tasks.sched",
            detail: err.to_string(),
        })?),
        None => None,
    };
    let due = match due_str {
        Some(s) => Some(parse_date(&s).map_err(|err| DbError::InvalidStoredData {
            column: "tasks.due",
            detail: err.to_string(),
        })?),
        None => None,
    };
    let repeat = decode_repeat(row.get(11)?, row.get(12)?, row.get(13)?)?;
    let priority = decode_priority(row.get(14)?)?;
    let flagged_i64: i64 = row.get(15)?;
    let flagged = match flagged_i64 {
        0 => false,
        1 => true,
        other => {
            return Err(DbError::InvalidStoredData {
                column: "tasks.flagged",
                detail: format!("unexpected flagged value {other}"),
            });
        }
    };
    let inline_tags_raw: String = row.get(16)?;
    let inline_tags = decode_inline_tags(&inline_tags_raw)?;
    Ok(IndexedTask {
        id: row.get(0)?,
        file_id: row.get(1)?,
        path: row.get(2)?,
        folded_path: row.get(3)?,
        byte_offset,
        line_hash,
        status,
        text: row.get(7)?,
        parent_heading: row.get(8)?,
        dates: TaskDates { sched, due },
        repeat,
        priority,
        flagged,
        inline_tags,
    })
}

fn decode_backlink(row: &Row<'_>) -> Result<Backlink, DbError> {
    let (byte_start, byte_end) = decode_span(row, 8, LINK_SPAN)?;
    Ok(Backlink {
        id: row.get(0)?,
        source_file_id: row.get(1)?,
        source_path: row.get(2)?,
        source_folded_path: row.get(3)?,
        target_raw: row.get(4)?,
        target_folded: row.get(5)?,
        target_file_id: row.get(6)?,
        label: row.get(7)?,
        byte_start,
        byte_end,
    })
}

pub(crate) fn sanitize_fts_query(raw: &str) -> Option<String> {
    let mut out = String::new();
    for token in raw.split_whitespace() {
        let cleaned: String = token.chars().filter(|&ch| ch != '\0').collect();
        if cleaned.is_empty() {
            continue;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push('"');
        for ch in cleaned.chars() {
            if ch == '"' {
                out.push('"');
            }
            out.push(ch);
        }
        out.push('"');
    }
    if out.is_empty() { None } else { Some(out) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_fts_query_handles_empty_whitespace_quotes_and_multi_terms() {
        assert_eq!(sanitize_fts_query(""), None);
        assert_eq!(sanitize_fts_query("   \t\n  "), None);
        assert_eq!(sanitize_fts_query("hello"), Some("\"hello\"".to_owned()));
        assert_eq!(
            sanitize_fts_query("hello   world"),
            Some("\"hello\" \"world\"".to_owned())
        );
        assert_eq!(
            sanitize_fts_query("say \"hi\" C++"),
            Some("\"say\" \"\"\"hi\"\"\" \"C++\"".to_owned())
        );
        assert_eq!(sanitize_fts_query("\0"), None);
        assert_eq!(sanitize_fts_query(" \0\0  "), None);
        assert_eq!(
            sanitize_fts_query("foo\0bar \0 baz"),
            Some("\"foobar\" \"baz\"".to_owned())
        );
    }

    #[test]
    fn escape_identifier_doubles_quotes() {
        assert_eq!(escape_identifier("files"), "files");
        assert_eq!(escape_identifier("a\"b\"c"), "a\"\"b\"\"c");
    }

    #[test]
    fn sidecar_path_appends_suffix_verbatim() {
        assert_eq!(
            sidecar_path(Path::new("/tmp/index.sqlite"), "-wal"),
            PathBuf::from("/tmp/index.sqlite-wal")
        );
        assert_eq!(
            sidecar_path(Path::new("/tmp/index"), "-shm"),
            PathBuf::from("/tmp/index-shm")
        );
    }

    #[test]
    fn encode_and_decode_repeat_roundtrip_all_variants() {
        let cases = [
            None,
            Some(RepeatRule::Every(Interval {
                count: NonZeroU32::new(1).expect("non-zero"),
                unit: Unit::Day,
            })),
            Some(RepeatRule::Every(Interval {
                count: NonZeroU32::new(2).expect("non-zero"),
                unit: Unit::Week,
            })),
            Some(RepeatRule::After(Interval {
                count: NonZeroU32::new(3).expect("non-zero"),
                unit: Unit::Month,
            })),
            Some(RepeatRule::After(Interval {
                count: NonZeroU32::new(4).expect("non-zero"),
                unit: Unit::Year,
            })),
        ];
        for rule in cases {
            let (kind, unit, count) = encode_repeat(rule);
            let decoded = decode_repeat(kind.map(str::to_owned), unit.map(str::to_owned), count)
                .expect("roundtrip");
            assert_eq!(decoded, rule);
        }

        assert!(matches!(
            decode_repeat(Some("every".to_owned()), None, Some(1)),
            Err(DbError::InvalidStoredData {
                column: "tasks.repeat_kind",
                ..
            })
        ));
        assert!(matches!(
            decode_repeat(Some("bogus".to_owned()), Some("d".to_owned()), Some(1)),
            Err(DbError::InvalidStoredData {
                column: "tasks.repeat_kind",
                ..
            })
        ));
        assert!(matches!(
            decode_repeat(Some("every".to_owned()), Some("x".to_owned()), Some(1)),
            Err(DbError::InvalidStoredData {
                column: "tasks.repeat_unit",
                ..
            })
        ));
        assert!(matches!(
            decode_repeat(Some("every".to_owned()), Some("d".to_owned()), Some(0)),
            Err(DbError::InvalidStoredData {
                column: "tasks.repeat_count",
                ..
            })
        ));
        assert!(matches!(
            decode_repeat(Some("every".to_owned()), Some("d".to_owned()), Some(-2)),
            Err(DbError::InvalidStoredData {
                column: "tasks.repeat_count",
                ..
            })
        ));
    }

    #[test]
    fn decode_priority_status_tags_and_hash_validate_bounds() {
        assert_eq!(decode_priority(0).expect("high"), Some(Priority::High));
        assert_eq!(decode_priority(1).expect("med"), Some(Priority::Med));
        assert_eq!(decode_priority(2).expect("none"), None);
        assert_eq!(decode_priority(3).expect("low"), Some(Priority::Low));
        assert!(matches!(
            decode_priority(4),
            Err(DbError::InvalidStoredData {
                column: "tasks.priority",
                ..
            })
        ));

        assert_eq!(decode_task_status("open").expect("open"), TaskState::Open);
        assert_eq!(decode_task_status("done").expect("done"), TaskState::Done);
        assert_eq!(
            decode_task_status("cancelled").expect("cancelled"),
            TaskState::Cancelled
        );
        assert!(matches!(
            decode_task_status("unknown"),
            Err(DbError::InvalidStoredData {
                column: "tasks.status",
                ..
            })
        ));

        assert_eq!(
            TagSource::parse("frontmatter").expect("fm"),
            TagSource::Frontmatter
        );
        assert_eq!(
            TagSource::parse("inline").expect("inline"),
            TagSource::Inline
        );
        assert!(matches!(
            TagSource::parse("other"),
            Err(DbError::InvalidStoredData {
                column: "tags.source",
                ..
            })
        ));

        assert_eq!(encode_inline_tags(&[]).expect("empty"), "[]");
        assert_eq!(
            decode_inline_tags("[]").expect("empty"),
            Vec::<String>::new()
        );
        let encoded = encode_inline_tags(&["work".to_owned(), "a/b".to_owned()]).expect("enc");
        assert_eq!(
            decode_inline_tags(&encoded).expect("dec"),
            vec!["work".to_owned(), "a/b".to_owned()]
        );
        assert!(matches!(
            decode_inline_tags("not-json"),
            Err(DbError::InvalidStoredData {
                column: "tasks.inline_tags",
                ..
            })
        ));

        assert!(decode_hash32(&[0u8; 32], "test").is_ok());
        assert!(matches!(
            decode_hash32(&[0u8; 16], "test"),
            Err(DbError::InvalidStoredData { column: "test", .. })
        ));
    }

    #[test]
    fn integer_conversion_helpers_reject_overflow_and_negative() {
        assert_eq!(usize_to_i64(42, "f").expect("ok"), 42);
        assert!(usize_or_u64_to_i64(u64::MAX, "files.size").is_err());
        assert_eq!(i64_to_usize(0, "c").expect("zero"), 0);
        assert!(matches!(
            i64_to_usize(-1, "c"),
            Err(DbError::InvalidStoredData { column: "c", .. })
        ));
    }

    #[test]
    fn remove_file_if_exists_ignores_not_found_and_reports_other_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("does-not-exist.sqlite");
        remove_file_if_exists(&missing).expect("missing file is ok");

        let err = remove_file_if_exists(dir.path()).expect_err("directory removal must error");
        assert!(matches!(err, DbError::Io { .. }));
    }
}
