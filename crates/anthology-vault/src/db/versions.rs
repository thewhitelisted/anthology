use rusqlite::{OptionalExtension, params};

use super::VaultDb;
use super::types::{DbError, FileVersion};

impl VaultDb {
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
        let tx = self.conn.transaction()?;
        tx.execute("DELETE FROM version_index", [])?;
        tx.execute("DELETE FROM file_versions", [])?;
        tx.commit()?;
        Ok(())
    }

    pub fn indexed_version_tip(&self) -> Result<Option<String>, DbError> {
        Ok(self
            .conn
            .query_row("SELECT tip FROM version_index WHERE id = 1", [], |row| {
                row.get(0)
            })
            .optional()?)
    }

    pub fn set_indexed_version_tip(&mut self, commit_oid: &str) -> Result<(), DbError> {
        self.conn.execute(
            "INSERT INTO version_index (id, tip) VALUES (1, ?1)
             ON CONFLICT(id) DO UPDATE SET tip = excluded.tip",
            params![commit_oid],
        )?;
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
}
