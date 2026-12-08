pub mod schema;
pub mod types;

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};

use rusqlite::{
    Connection, MAIN_DB, OptionalExtension, Row, Transaction, TransactionBehavior, ffi, params,
};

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
    path: Option<PathBuf>,
}

enum Failure {
    Sqlite(rusqlite::Error),
    Db(DbError),
}

impl From<rusqlite::Error> for Failure {
    fn from(err: rusqlite::Error) -> Failure {
        Failure::Sqlite(err)
    }
}

impl From<DbError> for Failure {
    fn from(err: DbError) -> Failure {
        Failure::Db(err)
    }
}

fn repeat_failed_read<T>(mut attempt: impl FnMut() -> Result<T, Failure>) -> Result<T, Failure> {
    match attempt() {
        Err(Failure::Sqlite(err)) if full_code(&err) == Some(ffi::SQLITE_CORRUPT) => attempt(),
        result => result,
    }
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
        let conn = Connection::open(path).map_err(|err| classify_sqlite_error(Some(path), err))?;
        VaultDb::initialize(conn, Some(path))
    }

    pub fn recreate(path: impl AsRef<Path>) -> Result<(VaultDb, OpenState), DbError> {
        let path = path.as_ref();
        remove_db_files(path)?;
        VaultDb::open(path)
    }

    pub fn open_or_recreate(path: impl AsRef<Path>) -> Result<(VaultDb, OpenState), DbError> {
        let path = path.as_ref();
        match VaultDb::open(path) {
            Ok(result) => Ok(result),
            Err(DbError::Corrupt { .. }) => {
                let (db, _) = VaultDb::recreate(path)?;
                Ok((
                    db,
                    OpenState::Recreated {
                        previous_version: 0,
                    },
                ))
            }
            Err(err) => Err(err),
        }
    }

    pub fn open_in_memory() -> Result<(VaultDb, OpenState), DbError> {
        let conn = Connection::open_in_memory().map_err(|err| classify_sqlite_error(None, err))?;
        VaultDb::initialize(conn, None)
    }

    fn initialize(conn: Connection, path: Option<&Path>) -> Result<(VaultDb, OpenState), DbError> {
        let file_is_read_only = conn
            .is_readonly(MAIN_DB)
            .map_err(|err| classify_sqlite_error(path, err))?;
        let mut db = VaultDb {
            conn,
            path: path.map(Path::to_path_buf),
        };
        let state = db.write(|conn| {
            configure_connection(conn)?;
            let user_version = read_user_version(conn)?;
            let existing_objects = count_user_objects(conn)?;
            check_header(conn, file_is_read_only)?;

            if user_version == 0 && existing_objects == 0 {
                create_fresh_schema(conn).map_err(cannot_rebuild_in_place)?;
                Ok(OpenState::Fresh)
            } else if user_version == SCHEMA_VERSION && has_all_required_tables(conn)? {
                Ok(OpenState::Ready)
            } else {
                recreate_schema(conn).map_err(cannot_rebuild_in_place)?;
                Ok(OpenState::Recreated {
                    previous_version: user_version,
                })
            }
        })?;
        Ok((db, state))
    }

    fn read<T>(&self, call: impl Fn(&Connection) -> Result<T, Failure>) -> Result<T, DbError> {
        repeat_failed_read(|| call(&self.conn)).map_err(|failure| self.report(failure))
    }

    fn write<T>(
        &mut self,
        call: impl Fn(&mut Connection) -> Result<T, Failure>,
    ) -> Result<T, DbError> {
        repeat_failed_read(|| call(&mut self.conn)).map_err(|failure| self.report(failure))
    }

    fn report(&self, failure: Failure) -> DbError {
        let source = match failure {
            Failure::Sqlite(source) => source,
            Failure::Db(err) => return err,
        };
        if !is_corrupt_sqlite_error(&source) && !self.contents_explain(&source) {
            return DbError::Sqlite(source);
        }
        let path = self.path.clone();
        match path.as_deref().map(read_db_files) {
            Some(Err(unreadable)) => unreadable,
            _ => DbError::Corrupt { path, source },
        }
    }

    fn contents_explain(&self, err: &rusqlite::Error) -> bool {
        let finds_damage = |check: fn(&Connection) -> Result<bool, rusqlite::Error>| {
            repeat_failed_read(|| Ok(check(&self.conn)?)).unwrap_or_else(
                |failure| matches!(failure, Failure::Sqlite(err) if is_proof_of_damage(&err)),
            )
        };
        primary_code(err).is_some_and(|code| !is_from_outside(code))
            && (finds_damage(schema_is_damaged) || finds_damage(pages_are_damaged))
    }

    pub fn schema_version(&self) -> Result<i32, DbError> {
        self.read(|conn| Ok(read_user_version(conn)?))
    }

    pub fn check_integrity(&self) -> Result<(), DbError> {
        self.read(|conn| match damage_in_pages(conn, "quick_check")? {
            None => Ok(()),
            Some(detail) => Err(DbError::IntegrityFailed { detail }.into()),
        })
    }

    pub fn connection(&self) -> &Connection {
        &self.conn
    }

    pub fn upsert_file(&mut self, record: &FileRecord) -> Result<i64, DbError> {
        self.write(|conn| {
            validate_file_record(record)?;
            let size = usize_or_u64_to_i64(record.size, "files.size")?;
            let inode = record.inode as i64;
            let bom_len = i64::from(record.bom_len);
            let stale = i64::from(record.stale);

            let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;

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
        })
    }

    pub fn delete_file(&mut self, path: &str) -> Result<bool, DbError> {
        self.write(|conn| {
            let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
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
        })
    }

    pub fn set_file_stale(&mut self, path: &str, stale: bool) -> Result<bool, DbError> {
        self.write(|conn| {
            let updated = conn.execute(
                "UPDATE files SET stale = ?1 WHERE path = ?2",
                params![i64::from(stale), path],
            )?;
            Ok(updated > 0)
        })
    }

    pub fn load_open_tasks(&self) -> Result<Vec<IndexedTask>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn tasks_for_file(&self, file_id: i64) -> Result<Vec<IndexedTask>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn backlinks_for(&self, target_folded: &str) -> Result<Vec<Backlink>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn backlinks_for_file_id(&self, target_file_id: i64) -> Result<Vec<Backlink>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn outbound_links(&self, file_id: i64) -> Result<Vec<OutboundLink>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
                let byte_start = i64_to_usize(row.get(6)?, "links.byte_start")?;
                let byte_end = i64_to_usize(row.get(7)?, "links.byte_end")?;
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
        })
    }

    pub fn search_fts(&self, query: &str, limit: usize) -> Result<Vec<FtsHit>, DbError> {
        self.read(|conn| {
            if limit == 0 {
                return Ok(Vec::new());
            }
            let Some(sanitized) = sanitize_fts_query(query) else {
                return Ok(Vec::new());
            };
            let limit_i64 = i64::try_from(limit).unwrap_or(i64::MAX);
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn record_file_version(&mut self, entry: &FileVersion) -> Result<(), DbError> {
        self.write(|conn| {
            conn.execute(
                "INSERT INTO file_versions (path, commit_oid, blob_oid, timestamp)
             VALUES (?1, ?2, ?3, ?4)
             ON CONFLICT(path, commit_oid) DO UPDATE SET
                 blob_oid = excluded.blob_oid,
                 timestamp = excluded.timestamp",
                params![
                    &entry.path,
                    &entry.commit_oid,
                    &entry.blob_oid,
                    entry.timestamp,
                ],
            )?;
            Ok(())
        })
    }

    pub fn list_file_versions(&self, path: &str) -> Result<Vec<FileVersion>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
                "SELECT path, commit_oid, blob_oid, timestamp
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
                });
            }
            Ok(out)
        })
    }

    pub fn all_file_metas(&self) -> Result<Vec<StoredFileMeta>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn file_by_path(&self, path: &str) -> Result<Option<StoredFileMeta>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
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
        })
    }

    pub fn aliases_for(&self, file_id: i64) -> Result<Vec<String>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
                "SELECT alias FROM aliases WHERE file_id = ?1 ORDER BY rowid ASC",
            )?;
            let mut rows = stmt.query(params![file_id])?;
            let mut out = Vec::new();
            while let Some(row) = rows.next()? {
                out.push(row.get(0)?);
            }
            Ok(out)
        })
    }

    pub fn tags_for(&self, file_id: i64) -> Result<Vec<TagRecord>, DbError> {
        self.read(|conn| {
            let mut stmt = conn.prepare_cached(
                "SELECT tag, source, byte_start, byte_end
             FROM tags
             WHERE file_id = ?1
             ORDER BY rowid ASC",
            )?;
            let mut rows = stmt.query(params![file_id])?;
            let mut out = Vec::new();
            while let Some(row) = rows.next()? {
                let source_str: String = row.get(1)?;
                let byte_start: Option<i64> = row.get(2)?;
                let byte_end: Option<i64> = row.get(3)?;
                out.push(TagRecord {
                    tag: row.get(0)?,
                    source: TagSource::parse(&source_str)?,
                    byte_start: match byte_start {
                        Some(v) => Some(i64_to_usize(v, "tags.byte_start")?),
                        None => None,
                    },
                    byte_end: match byte_end {
                        Some(v) => Some(i64_to_usize(v, "tags.byte_end")?),
                        None => None,
                    },
                });
            }
            Ok(out)
        })
    }
}

fn configure_connection(conn: &Connection) -> Result<(), rusqlite::Error> {
    conn.execute_batch(
        "PRAGMA busy_timeout = 5000;
         PRAGMA journal_mode = WAL;
         PRAGMA foreign_keys = ON;
         PRAGMA synchronous = NORMAL;",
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

fn check_header(conn: &Connection, file_is_read_only: bool) -> Result<(), rusqlite::Error> {
    let forbids_writing = !file_is_read_only && conn.is_readonly(MAIN_DB)?;
    let ignores_descending_indexes: bool = conn.query_row(
        "SELECT EXISTS (
             SELECT 1 FROM pragma_index_xinfo('idx_file_versions_path_ts')
             WHERE name = 'timestamp' AND NOT \"desc\"
         )",
        [],
        |row| row.get(0),
    )?;
    if forbids_writing || ignores_descending_indexes {
        return Err(corrupt("wrong format version in the file header"));
    }
    Ok(())
}

fn create_fresh_schema(conn: &mut Connection) -> Result<(), rusqlite::Error> {
    commit_schema(conn.transaction_with_behavior(TransactionBehavior::Immediate)?)
}

fn commit_schema(tx: Transaction<'_>) -> Result<(), rusqlite::Error> {
    tx.execute_batch(schema::CREATE_SCHEMA_SQL)?;
    tx.execute_batch(&format!("PRAGMA user_version = {SCHEMA_VERSION};"))?;
    if let Some(damage) = damage_in_pages(&tx, "integrity_check")? {
        return Err(corrupt(damage));
    }
    tx.commit()
}

fn damage_in_pages(conn: &Connection, check: &str) -> Result<Option<String>, rusqlite::Error> {
    let found: String = conn.query_row(&format!("PRAGMA {check}(1)"), [], |row| row.get(0))?;
    if found == "ok" {
        Ok(None)
    } else if is_unfinished_check(&found) {
        Err(rusqlite::Error::SqliteFailure(
            ffi::Error::new(ffi::SQLITE_IOERR),
            Some(found),
        ))
    } else {
        Ok(Some(found))
    }
}

fn is_unfinished_check(found: &str) -> bool {
    ["unable to get the page", "failed to get page"]
        .iter()
        .any(|unread| found.contains(unread))
}

fn corrupt(detail: impl Into<String>) -> rusqlite::Error {
    rusqlite::Error::SqliteFailure(ffi::Error::new(ffi::SQLITE_CORRUPT), Some(detail.into()))
}

fn recreate_schema(conn: &mut Connection) -> Result<(), rusqlite::Error> {
    conn.execute_batch("PRAGMA foreign_keys = OFF;")?;
    let result = (|| -> Result<(), rusqlite::Error> {
        let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
        drop_objects(&tx, "view", "DROP VIEW IF EXISTS")?;
        drop_objects(&tx, "trigger", "DROP TRIGGER IF EXISTS")?;
        drop_objects(&tx, "table", "DROP TABLE IF EXISTS")?;
        commit_schema(tx)
    })();
    let fk_restore = conn.execute_batch("PRAGMA foreign_keys = ON;");
    result?;
    fk_restore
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

fn read_db_files(path: &Path) -> Result<(), DbError> {
    let read = |path: &Path| io::copy(&mut fs::File::open(path)?, &mut io::sink());
    let wal = sidecar_path(path, "-wal");
    for (path, may_be_missing) in [(path, false), (&wal, true)] {
        match read(path) {
            Ok(_) => {}
            Err(err) if may_be_missing && err.kind() == io::ErrorKind::NotFound => {}
            Err(source) => {
                return Err(DbError::Io {
                    path: path.to_path_buf(),
                    source,
                });
            }
        }
    }
    Ok(())
}

fn classify_sqlite_error(path: Option<&Path>, err: rusqlite::Error) -> DbError {
    if is_corrupt_sqlite_error(&err) {
        DbError::Corrupt {
            path: path.map(Path::to_path_buf),
            source: err,
        }
    } else {
        DbError::Sqlite(err)
    }
}

fn is_corrupt_sqlite_error(err: &rusqlite::Error) -> bool {
    matches!(
        err,
        rusqlite::Error::InvalidColumnType(..) | rusqlite::Error::Utf8Error(..)
    ) || matches!(
        primary_code(err),
        Some(ffi::SQLITE_CORRUPT | ffi::SQLITE_NOTADB)
    )
}

fn primary_code(err: &rusqlite::Error) -> Option<i32> {
    full_code(err).map(|code| code & 0xff)
}

fn full_code(err: &rusqlite::Error) -> Option<i32> {
    match err {
        rusqlite::Error::SqliteFailure(error, _) | rusqlite::Error::SqlInputError { error, .. } => {
            Some(error.extended_code)
        }
        _ => None,
    }
}

fn is_from_outside(code: i32) -> bool {
    matches!(
        code,
        ffi::SQLITE_PERM
            | ffi::SQLITE_ABORT
            | ffi::SQLITE_BUSY
            | ffi::SQLITE_LOCKED
            | ffi::SQLITE_READONLY
            | ffi::SQLITE_INTERRUPT
            | ffi::SQLITE_IOERR
            | ffi::SQLITE_FULL
            | ffi::SQLITE_CANTOPEN
            | ffi::SQLITE_PROTOCOL
            | ffi::SQLITE_NOLFS
            | ffi::SQLITE_AUTH
    )
}

fn is_proof_of_damage(err: &rusqlite::Error) -> bool {
    is_corrupt_sqlite_error(err)
        || matches!(
            primary_code(err),
            Some(ffi::SQLITE_ERROR | ffi::SQLITE_TOOBIG)
        )
}

fn cannot_rebuild_in_place(err: rusqlite::Error) -> rusqlite::Error {
    if is_proof_of_damage(&err) {
        corrupt(err.to_string())
    } else {
        err
    }
}

fn schema_is_damaged(conn: &Connection) -> Result<bool, rusqlite::Error> {
    if read_user_version(conn)? != SCHEMA_VERSION {
        return Ok(false);
    }
    let stored = stored_schema(conn)?;
    Ok(expected_schema().is_ok_and(|expected| !expected.is_subset(&stored)))
}

fn pages_are_damaged(conn: &Connection) -> Result<bool, rusqlite::Error> {
    Ok(damage_in_pages(conn, "integrity_check")?.is_some())
}

fn stored_schema(conn: &Connection) -> Result<BTreeSet<(String, Option<String>)>, rusqlite::Error> {
    conn.prepare("SELECT name, sql FROM sqlite_master")?
        .query_map([], |row| Ok((row.get(0)?, row.get(1)?)))?
        .collect()
}

fn expected_schema() -> Result<BTreeSet<(String, Option<String>)>, rusqlite::Error> {
    let conn = Connection::open_in_memory()?;
    conn.execute_batch(schema::CREATE_SCHEMA_SQL)?;
    stored_schema(&conn)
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

fn decode_file_meta(row: &Row<'_>) -> Result<StoredFileMeta, Failure> {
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
            }
            .into());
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
            }
            .into());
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

fn decode_indexed_task(row: &Row<'_>) -> Result<IndexedTask, Failure> {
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
            }
            .into());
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

fn decode_backlink(row: &Row<'_>) -> Result<Backlink, Failure> {
    let byte_start = i64_to_usize(row.get(8)?, "links.byte_start")?;
    let byte_end = i64_to_usize(row.get(9)?, "links.byte_end")?;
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
    fn corrupt_error_classifier_recognizes_corrupt_and_notadb() {
        let notadb = rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_NOTADB),
            None,
        );
        let corrupt = rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_CORRUPT),
            None,
        );
        let busy = rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_BUSY),
            None,
        );
        assert!(is_corrupt_sqlite_error(&notadb));
        assert!(is_corrupt_sqlite_error(&corrupt));
        assert!(!is_corrupt_sqlite_error(&busy));
        assert!(matches!(
            classify_sqlite_error(Some(Path::new("/tmp/a.db")), notadb),
            DbError::Corrupt { path: Some(_), .. }
        ));
        assert!(matches!(
            classify_sqlite_error(Some(Path::new("/tmp/a.db")), busy),
            DbError::Sqlite(_)
        ));
    }

    #[test]
    fn on_a_sound_database_only_the_two_damage_codes_are_damage() {
        let (db, _) = VaultDb::open_in_memory().expect("in-memory");
        let assert_only_damage_codes = || {
            for primary in ffi::SQLITE_ERROR..=ffi::SQLITE_WARNING {
                for detail in [0, 1, 33] {
                    let code = ffi::Error::new(primary | detail << 8);
                    let failure = rusqlite::Error::SqliteFailure(code, None).into();
                    assert_eq!(
                        matches!(db.report(failure), DbError::Corrupt { .. }),
                        matches!(primary, ffi::SQLITE_CORRUPT | ffi::SQLITE_NOTADB),
                        "{code:?}"
                    );
                }
            }
        };
        assert_only_damage_codes();
        for change in [
            "ANALYZE",
            "CREATE INDEX another ON tasks (due)",
            "PRAGMA user_version = 2; ALTER TABLE files RENAME COLUMN inode TO node;",
        ] {
            db.connection().execute_batch(change).expect(change);
            assert_only_damage_codes();
        }
    }

    #[test]
    fn a_call_is_repeated_once_after_an_error_that_one_failed_read_also_gives() {
        let (db, _) = VaultDb::open_in_memory().expect("in-memory");
        for (code, failing, attempts, expected) in [
            (ffi::SQLITE_CORRUPT, 1, 2, None),
            (ffi::SQLITE_CORRUPT, 9, 2, Some(true)),
            (ffi::SQLITE_CORRUPT_INDEX, 9, 1, Some(true)),
            (ffi::SQLITE_BUSY, 9, 1, Some(false)),
        ] {
            let made = std::cell::Cell::new(0);
            let result = db.read(|_| {
                made.set(made.get() + 1);
                if made.get() > failing {
                    return Ok(());
                }
                Err(rusqlite::Error::SqliteFailure(ffi::Error::new(code), None).into())
            });
            let is_damage = result
                .err()
                .map(|err| matches!(err, DbError::Corrupt { .. }));
            assert_eq!((made.get(), is_damage), (attempts, expected), "code {code}");
        }
    }

    #[test]
    fn a_check_that_could_not_finish_says_nothing_about_damage() {
        for found in [
            "*** in database main ***\nTree 7 page 7: unable to get the page. error code=266",
            "*** in database main ***\nFreelist: failed to get page 40",
        ] {
            assert!(is_unfinished_check(found), "{found}");
        }
        for found in [
            "*** in database main ***\nTree 7 page 7: btreeInitPage() returns error code 11",
            "*** in database main ***\nTree 7 page 7 cell 3: invalid page number 999",
            "row 3 missing from index idx_files_folded_path",
        ] {
            assert!(!is_unfinished_check(found), "{found}");
        }

        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        drop(VaultDb::open(&path).expect("open"));
        let other = Connection::open(&path).expect("open");
        other
            .execute_batch("PRAGMA locking_mode = EXCLUSIVE; BEGIN EXCLUSIVE;")
            .expect("lock");
        let db = VaultDb {
            conn: Connection::open(&path).expect("open"),
            path: Some(path),
        };
        db.conn
            .busy_timeout(std::time::Duration::ZERO)
            .expect("busy_timeout");
        let err = rusqlite::Error::SqliteFailure(ffi::Error::new(ffi::SQLITE_ERROR), None);
        assert!(stored_schema(&db.conn).is_err());
        assert!(matches!(db.report(err.into()), DbError::Sqlite(_)));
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
