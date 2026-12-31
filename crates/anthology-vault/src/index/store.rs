use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use rusqlite::{OptionalExtension, Transaction, TransactionBehavior, params};

use super::{Content, Env, Index, Kind, Known, Meta, Name, Path, Row, Time, Write};
use crate::db::{DbError, VaultDb};
use crate::disk_guard::DiskHash;

fn bad(column: &'static str, detail: impl Into<String>) -> DbError {
    DbError::InvalidStoredData {
        column,
        detail: detail.into(),
    }
}

pub fn encode_path(p: &[Name]) -> Vec<u8> {
    let cap: usize = p.iter().map(|n| 4 + n.len()).sum();
    let mut out = Vec::with_capacity(cap);
    encode_path_into(p, &mut out);
    out
}

fn encode_path_into(p: &[Name], out: &mut Vec<u8>) {
    out.clear();
    for n in p {
        let len = u32::try_from(n.len()).expect("a file name is shorter than 4 GiB");
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(n);
    }
}

fn decode_path(column: &'static str, mut bytes: &[u8]) -> Result<Path, DbError> {
    let mut names: Vec<Name> = Vec::new();
    while !bytes.is_empty() {
        let (len, rest) = bytes
            .split_first_chunk::<4>()
            .ok_or_else(|| bad(column, "a name length is cut short"))?;
        let len = u32::from_be_bytes(*len) as usize;
        if rest.len() < len {
            return Err(bad(column, "a name is cut short"));
        }
        names.push(Arc::from(&rest[..len]));
        bytes = &rest[len..];
    }
    Ok(names.into())
}

fn kind_code(k: Kind) -> i64 {
    match k {
        Kind::File => 0,
        Kind::Dir => 1,
        Kind::Symlink => 2,
    }
}

fn kind_of(column: &'static str, code: i64) -> Result<Kind, DbError> {
    match code {
        0 => Ok(Kind::File),
        1 => Ok(Kind::Dir),
        2 => Ok(Kind::Symlink),
        other => Err(bad(column, format!("unknown kind {other}"))),
    }
}

fn time_bytes(t: Time) -> [u8; 16] {
    t.to_be_bytes()
}

fn time_of(column: &'static str, bytes: &[u8]) -> Result<Time, DbError> {
    let b: [u8; 16] = bytes
        .try_into()
        .map_err(|_| bad(column, "a time is not 16 bytes"))?;
    Ok(Time::from_be_bytes(b))
}

fn ino_code(ino: u64) -> i64 {
    i64::from_ne_bytes(ino.to_ne_bytes())
}

fn ino_of(code: i64) -> u64 {
    u64::from_ne_bytes(code.to_ne_bytes())
}

fn size_code(size: u64) -> Result<i64, DbError> {
    i64::try_from(size).map_err(|_| DbError::InvalidInput {
        message: format!("file size {size} does not fit the index"),
    })
}

fn size_of(column: &'static str, code: i64) -> Result<u64, DbError> {
    u64::try_from(code).map_err(|_| bad(column, format!("negative size {code}")))
}

fn link_index(column: &'static str, code: i64) -> Result<usize, DbError> {
    usize::try_from(code).map_err(|_| bad(column, format!("negative link number {code}")))
}

fn put_file(tx: &Transaction, key: i64, p: &Path, m: &Meta) -> Result<(), DbError> {
    tx.prepare_cached(
        "INSERT OR REPLACE INTO index_files (path, seq, ino, kind, size, mtime, ctime, online_only)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
    )?
    .execute(params![
        encode_path(p),
        key,
        ino_code(m.ino),
        kind_code(m.kind),
        size_code(m.size)?,
        time_bytes(m.mtime_ns).as_slice(),
        time_bytes(m.ctime_ns).as_slice(),
        i64::from(m.online_only),
    ])?;
    Ok(())
}

fn put_folder(tx: &Transaction, key: i64, p: &Path, ino: u64) -> Result<(), DbError> {
    tx.prepare_cached("INSERT OR REPLACE INTO index_folders (path, seq, ino) VALUES (?1, ?2, ?3)")?
        .execute(params![encode_path(p), key, ino_code(ino)])?;
    Ok(())
}

pub const PART_BYTES: usize = 1 << 20;

fn forget(tx: &Transaction, ino: u64) -> Result<(), DbError> {
    tx.prepare_cached("DELETE FROM index_memory_parts WHERE ino = ?1")?
        .execute(params![ino_code(ino)])?;
    tx.prepare_cached("DELETE FROM index_memory WHERE ino = ?1")?
        .execute(params![ino_code(ino)])?;
    Ok(())
}

fn put_known(tx: &Transaction, ino: u64, k: &Known) -> Result<(), DbError> {
    let stat = k.stat.as_ref();
    let parts_count = k.content.chunks(PART_BYTES).count();
    let mtime = stat.map(|m| time_bytes(m.mtime_ns));
    let ctime = stat.map(|m| time_bytes(m.ctime_ns));
    forget(tx, ino)?;
    tx.prepare_cached(
        "INSERT INTO index_memory
         (ino, stat_ino, stat_kind, stat_size, stat_mtime, stat_ctime, stat_online, parts, since,
          borrowed)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
    )?
    .execute(params![
        ino_code(ino),
        stat.map(|m| ino_code(m.ino)),
        stat.map(|m| kind_code(m.kind)),
        stat.map(|m| size_code(m.size)).transpose()?,
        mtime.as_ref().map(|b| b.as_slice()),
        ctime.as_ref().map(|b| b.as_slice()),
        stat.map(|m| i64::from(m.online_only)),
        i64::try_from(parts_count).expect("fewer than 2^63 parts"),
        time_bytes(k.since).as_slice(),
        i64::from(k.borrowed),
    ])?;
    let mut insert =
        tx.prepare_cached("INSERT INTO index_memory_parts (ino, n, part) VALUES (?1, ?2, ?3)")?;
    for (n, part) in k.content.chunks(PART_BYTES).enumerate() {
        let n = i64::try_from(n).expect("fewer than 2^63 parts");
        insert.execute(params![ino_code(ino), n, part])?;
    }
    Ok(())
}

fn put_row(tx: &Transaction, key: i64, p: &Path, row: &Row) -> Result<(), DbError> {
    let encoded = encode_path(p);
    let hash = row.content.as_ref().map(|c| DiskHash::of_bytes(c));
    tx.prepare_cached("DELETE FROM index_links WHERE path = ?1")?
        .execute(params![&encoded])?;
    tx.prepare_cached(
        "INSERT OR REPLACE INTO index_rows (path, seq, content_hash, stale) VALUES (?1, ?2, ?3, ?4)",
    )?
    .execute(params![
        &encoded,
        key,
        hash.as_ref().map(|h| h.as_bytes().as_slice()),
        i64::from(row.stale),
    ])?;
    if !row.links.is_empty() {
        let mut insert = tx.prepare_cached(
            "INSERT INTO index_links (path, n, link, target) VALUES (?1, ?2, ?3, ?4)",
        )?;
        let mut target_buf = Vec::new();
        for (n, (l, t)) in row.links.iter().enumerate() {
            let n = i64::try_from(n).expect("a note has fewer than 2^63 links");
            let target_slice = t.as_ref().map(|t| {
                encode_path_into(t, &mut target_buf);
                target_buf.as_slice()
            });
            insert.execute(params![&encoded, n, &l[..], target_slice])?;
        }
    }
    Ok(())
}

fn apply(tx: &Transaction, index: &Index, w: &Write) -> Result<(), DbError> {
    match w {
        Write::Put(p, row) => put_row(tx, index.row_key(p).unwrap_or(i64::MAX), p, row),
        Write::Stale(p, b) => {
            tx.prepare_cached("UPDATE index_rows SET stale = ?2 WHERE path = ?1")?
                .execute(params![encode_path(p), i64::from(*b)])?;
            Ok(())
        }
        Write::Link(p, n, t) => {
            let n = i64::try_from(*n).expect("a note has fewer than 2^63 links");
            tx.prepare_cached("UPDATE index_links SET target = ?3 WHERE path = ?1 AND n = ?2")?
                .execute(params![
                    encode_path(p),
                    n,
                    t.as_ref().map(|t| encode_path(t))
                ])?;
            Ok(())
        }
        Write::Drop(p) => {
            tx.prepare_cached("DELETE FROM index_rows WHERE path = ?1")?
                .execute(params![encode_path(p)])?;
            Ok(())
        }
    }
}

fn put_unreadable(tx: &Transaction, index: &Index) -> Result<(), DbError> {
    tx.execute("DELETE FROM index_unreadable", [])?;
    let mut insert =
        tx.prepare_cached("INSERT INTO index_unreadable (pos, path) VALUES (?1, ?2)")?;
    for (n, p) in index.unreadable().iter().enumerate() {
        let n = i64::try_from(n).expect("fewer than 2^63 unreadable paths");
        insert.execute(params![n, encode_path(p)])?;
    }
    Ok(())
}

fn hash_of(c: &[u8]) -> Content {
    Content::from(&DiskHash::of_bytes(c).as_bytes()[..])
}

fn hashed(row: &Row) -> Row {
    Row {
        content: row.content.as_deref().map(hash_of),
        ..row.clone()
    }
}

fn stored_row(tx: &Transaction, p: &Path) -> Result<Option<(i64, Row)>, DbError> {
    let encoded = encode_path(p);
    let Some((seq, hash, stale)) = tx
        .prepare_cached("SELECT seq, content_hash, stale FROM index_rows WHERE path = ?1")?
        .query_row(params![&encoded], |r| {
            Ok((
                r.get::<_, i64>(0)?,
                r.get::<_, Option<Vec<u8>>>(1)?,
                r.get::<_, i64>(2)?,
            ))
        })
        .optional()?
    else {
        return Ok(None);
    };
    let mut links = Vec::new();
    let mut stmt =
        tx.prepare_cached("SELECT link, target FROM index_links WHERE path = ?1 ORDER BY n")?;
    let mut rows = stmt.query(params![&encoded])?;
    while let Some(r) = rows.next()? {
        let target: Option<Vec<u8>> = r.get(1)?;
        links.push((
            Content::from(r.get::<_, Vec<u8>>(0)?),
            target
                .map(|t| decode_path("index_links.target", &t))
                .transpose()?,
        ));
    }
    Ok(Some((
        seq,
        Row {
            content: hash.map(Content::from),
            stale: flag("index_rows.stale", stale)?,
            links,
        },
    )))
}

pub fn save(db: &mut VaultDb, index: &mut Index, writes: &[Write]) -> Result<(), DbError> {
    let tx = db
        .connection_mut()
        .transaction_with_behavior(TransactionBehavior::Immediate)?;
    let journal = index.journal();
    for p in &journal.files {
        match (index.file_key(p), index.file(p)) {
            (Some(key), Some(m)) => put_file(&tx, key, p, m)?,
            _ => {
                tx.prepare_cached("DELETE FROM index_files WHERE path = ?1")?
                    .execute(params![encode_path(p)])?;
            }
        }
    }
    for p in &journal.folders {
        match index.folder(p) {
            Some((key, ino)) => put_folder(&tx, key, p, ino)?,
            None => {
                tx.prepare_cached("DELETE FROM index_folders WHERE path = ?1")?
                    .execute(params![encode_path(p)])?;
            }
        }
    }
    for &ino in &journal.inos {
        match index.known(ino) {
            Some(k) => put_known(&tx, ino, k)?,
            None => forget(&tx, ino)?,
        }
    }
    if journal.unreadable {
        put_unreadable(&tx, index)?;
    }
    for w in writes {
        apply(&tx, index, w)?;
    }
    for p in journal.rows.iter().chain(writes.iter().map(Write::path)) {
        if stored_row(&tx, p)? != index.row_key(p).zip(index.row(p).map(hashed)) {
            return Err(DbError::InvalidInput {
                message: "the writes passed to save do not lead to the index's rows".to_owned(),
            });
        }
    }
    tx.commit()?;
    index.clear_journal();
    Ok(())
}

pub fn save_all(db: &mut VaultDb, index: &mut Index) -> Result<(), DbError> {
    let tx = db
        .connection_mut()
        .transaction_with_behavior(TransactionBehavior::Immediate)?;
    tx.execute_batch(
        "DELETE FROM index_links;
         DELETE FROM index_rows;
         DELETE FROM index_files;
         DELETE FROM index_folders;
         DELETE FROM index_memory_parts;
         DELETE FROM index_memory;
         DELETE FROM index_unreadable;",
    )?;
    let mut path_buf = Vec::with_capacity(128);
    let mut target_buf = Vec::with_capacity(128);
    {
        let mut stmt = tx.prepare_cached(
            "INSERT INTO index_files (path, seq, ino, kind, size, mtime, ctime, online_only)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
        )?;
        for (key, p, m) in index.files_keyed() {
            encode_path_into(p, &mut path_buf);
            let mtime = time_bytes(m.mtime_ns);
            let ctime = time_bytes(m.ctime_ns);
            stmt.execute(params![
                path_buf.as_slice(),
                key,
                ino_code(m.ino),
                kind_code(m.kind),
                size_code(m.size)?,
                mtime.as_slice(),
                ctime.as_slice(),
                i64::from(m.online_only),
            ])?;
        }
    }
    {
        let mut stmt =
            tx.prepare_cached("INSERT INTO index_folders (path, seq, ino) VALUES (?1, ?2, ?3)")?;
        for (key, p, ino) in index.folders_keyed() {
            encode_path_into(p, &mut path_buf);
            stmt.execute(params![path_buf.as_slice(), key, ino_code(*ino)])?;
        }
    }
    {
        let mut stmt_mem = tx.prepare_cached(
            "INSERT INTO index_memory
             (ino, stat_ino, stat_kind, stat_size, stat_mtime, stat_ctime, stat_online, parts,
              since, borrowed)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
        )?;
        let mut stmt_part =
            tx.prepare_cached("INSERT INTO index_memory_parts (ino, n, part) VALUES (?1, ?2, ?3)")?;
        for (&ino, k) in index.memory() {
            let stat = k.stat.as_ref();
            let parts_count = k.content.chunks(PART_BYTES).count();
            let mtime = stat.map(|m| time_bytes(m.mtime_ns));
            let ctime = stat.map(|m| time_bytes(m.ctime_ns));
            let since = time_bytes(k.since);
            stmt_mem.execute(params![
                ino_code(ino),
                stat.map(|m| ino_code(m.ino)),
                stat.map(|m| kind_code(m.kind)),
                stat.map(|m| size_code(m.size)).transpose()?,
                mtime.as_ref().map(|b| b.as_slice()),
                ctime.as_ref().map(|b| b.as_slice()),
                stat.map(|m| i64::from(m.online_only)),
                i64::try_from(parts_count).expect("fewer than 2^63 parts"),
                since.as_slice(),
                i64::from(k.borrowed),
            ])?;
            for (n, part) in k.content.chunks(PART_BYTES).enumerate() {
                let n = i64::try_from(n).expect("fewer than 2^63 parts");
                stmt_part.execute(params![ino_code(ino), n, part])?;
            }
        }
    }
    {
        let mut stmt =
            tx.prepare_cached("INSERT INTO index_unreadable (pos, path) VALUES (?1, ?2)")?;
        for (n, p) in index.unreadable().iter().enumerate() {
            let n = i64::try_from(n).expect("fewer than 2^63 unreadable paths");
            encode_path_into(p, &mut path_buf);
            stmt.execute(params![n, path_buf.as_slice()])?;
        }
    }
    {
        let mut stmt_row = tx.prepare_cached(
            "INSERT INTO index_rows (path, seq, content_hash, stale) VALUES (?1, ?2, ?3, ?4)",
        )?;
        let mut stmt_link = tx.prepare_cached(
            "INSERT INTO index_links (path, n, link, target) VALUES (?1, ?2, ?3, ?4)",
        )?;
        for (key, p, row) in index.rows_keyed() {
            encode_path_into(p, &mut path_buf);
            let hash = row.content.as_ref().map(|c| DiskHash::of_bytes(c));
            stmt_row.execute(params![
                path_buf.as_slice(),
                key,
                hash.as_ref().map(|h| h.as_bytes().as_slice()),
                i64::from(row.stale),
            ])?;
            for (n, (l, t)) in row.links.iter().enumerate() {
                let n = i64::try_from(n).expect("a note has fewer than 2^63 links");
                let target_slice = t.as_ref().map(|t| {
                    encode_path_into(t, &mut target_buf);
                    target_buf.as_slice()
                });
                stmt_link.execute(params![path_buf.as_slice(), n, &l[..], target_slice])?;
            }
        }
    }
    tx.commit()?;
    index.clear_journal();
    Ok(())
}

fn unique_keys(column: &'static str, keys: impl Iterator<Item = i64>) -> Result<(), DbError> {
    let mut seen = HashSet::new();
    for k in keys {
        if !seen.insert(k) {
            return Err(bad(column, format!("order {k} is used twice")));
        }
    }
    Ok(())
}

fn meta_from(
    column: &'static str,
    ino: i64,
    kind: i64,
    size: i64,
    mtime: &[u8],
    ctime: &[u8],
    online: i64,
) -> Result<Meta, DbError> {
    Ok(Meta {
        ino: ino_of(ino),
        kind: kind_of(column, kind)?,
        size: size_of(column, size)?,
        mtime_ns: time_of(column, mtime)?,
        ctime_ns: time_of(column, ctime)?,
        online_only: match online {
            0 => false,
            1 => true,
            other => return Err(bad(column, format!("online_only is {other}"))),
        },
    })
}

fn flag(column: &'static str, v: i64) -> Result<bool, DbError> {
    match v {
        0 => Ok(false),
        1 => Ok(true),
        other => Err(bad(column, format!("{other} is not a flag"))),
    }
}

type StoredLinks = BTreeMap<usize, (Vec<u8>, Option<Vec<u8>>)>;

pub fn load<E: Env>(db: &VaultDb, env: &E) -> Result<Index, DbError> {
    let conn = db.connection();
    let mut files = Vec::new();
    {
        let mut stmt = conn.prepare(
            "SELECT path, seq, ino, kind, size, mtime, ctime, online_only FROM index_files",
        )?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            let p = decode_path("index_files.path", &r.get::<_, Vec<u8>>(0)?)?;
            let m = meta_from(
                "index_files",
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                &r.get::<_, Vec<u8>>(5)?,
                &r.get::<_, Vec<u8>>(6)?,
                r.get(7)?,
            )?;
            files.push((r.get::<_, i64>(1)?, p, m));
        }
    }
    unique_keys("index_files.seq", files.iter().map(|f| f.0))?;
    let mut folders = Vec::new();
    {
        let mut stmt = conn.prepare("SELECT path, seq, ino FROM index_folders")?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            let p = decode_path("index_folders.path", &r.get::<_, Vec<u8>>(0)?)?;
            folders.push((r.get::<_, i64>(1)?, p, ino_of(r.get(2)?)));
        }
    }
    unique_keys("index_folders.seq", folders.iter().map(|f| f.0))?;
    let mut unreadable = Vec::new();
    {
        let mut stmt = conn.prepare("SELECT pos, path FROM index_unreadable ORDER BY pos")?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            let pos: i64 = r.get(0)?;
            if usize::try_from(pos).ok() != Some(unreadable.len()) {
                return Err(bad(
                    "index_unreadable.pos",
                    format!("{pos} is out of place"),
                ));
            }
            unreadable.push(decode_path(
                "index_unreadable.path",
                &r.get::<_, Vec<u8>>(1)?,
            )?);
        }
    }
    let mut parts: HashMap<i64, Vec<(i64, Vec<u8>)>> = HashMap::new();
    {
        let mut stmt =
            conn.prepare("SELECT ino, n, part FROM index_memory_parts ORDER BY ino, n")?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            parts
                .entry(r.get(0)?)
                .or_default()
                .push((r.get(1)?, r.get(2)?));
        }
    }
    let mut memory: Vec<(u64, Known)> = Vec::new();
    {
        let mut stmt = conn.prepare(
            "SELECT ino, stat_ino, stat_kind, stat_size, stat_mtime, stat_ctime, stat_online,
                    parts, since, borrowed
             FROM index_memory",
        )?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            let stat = match (
                r.get::<_, Option<i64>>(1)?,
                r.get::<_, Option<i64>>(2)?,
                r.get::<_, Option<i64>>(3)?,
                r.get::<_, Option<Vec<u8>>>(4)?,
                r.get::<_, Option<Vec<u8>>>(5)?,
                r.get::<_, Option<i64>>(6)?,
            ) {
                (Some(i), Some(k), Some(sz), Some(mt), Some(ct), Some(o)) => {
                    Some(meta_from("index_memory", i, k, sz, &mt, &ct, o)?)
                }
                (None, None, None, None, None, None) => None,
                _ => return Err(bad("index_memory.stat", "a stat is half there")),
            };
            let ino: i64 = r.get(0)?;
            let count: i64 = r.get(7)?;
            let stored = parts.remove(&ino).unwrap_or_default();
            if usize::try_from(count).ok() != Some(stored.len())
                || stored
                    .iter()
                    .enumerate()
                    .any(|(at, (n, _))| usize::try_from(*n).ok() != Some(at))
            {
                return Err(bad("index_memory_parts.n", "a part is missing"));
            }
            let mut content = Vec::new();
            for (_, part) in stored {
                content.extend_from_slice(&part);
            }
            let since: Vec<u8> = r.get(8)?;
            let borrowed: i64 = r.get(9)?;
            memory.push((
                ino_of(ino),
                Known {
                    stat,
                    content: Content::from(content),
                    since: time_of("index_memory.since", &since)?,
                    borrowed: flag("index_memory.borrowed", borrowed)?,
                },
            ));
        }
    }
    if !parts.is_empty() {
        return Err(bad("index_memory_parts.ino", "a part has no memory"));
    }
    let mut links: HashMap<Vec<u8>, StoredLinks> = HashMap::new();
    {
        let mut stmt = conn.prepare("SELECT path, n, link, target FROM index_links")?;
        let mut rows = stmt.query([])?;
        while let Some(r) = rows.next()? {
            let n = link_index("index_links.n", r.get(1)?)?;
            links
                .entry(r.get(0)?)
                .or_default()
                .insert(n, (r.get(2)?, r.get(3)?));
        }
    }
    let by_path: HashMap<&Path, &Meta> = files.iter().map(|(_, p, m)| (p, m)).collect();
    let known: HashMap<u64, &Known> = memory.iter().map(|(i, k)| (*i, k)).collect();
    let mut rows = Vec::new();
    {
        let mut stmt = conn.prepare("SELECT path, seq, content_hash, stale FROM index_rows")?;
        let mut stored = stmt.query([])?;
        while let Some(r) = stored.next()? {
            let raw: Vec<u8> = r.get(0)?;
            let p = decode_path("index_rows.path", &raw)?;
            let m = by_path
                .get(&p)
                .ok_or_else(|| bad("index_rows.path", "a row has no file"))?;
            let hash: Option<Vec<u8>> = r.get(2)?;
            let content = match hash {
                None => None,
                Some(h) => {
                    let k = known
                        .get(&m.ino)
                        .ok_or_else(|| bad("index_rows.content_hash", "no remembered content"))?;
                    if DiskHash::of_bytes(&k.content).as_bytes()[..] != h[..] {
                        return Err(bad(
                            "index_rows.content_hash",
                            "the remembered content has another hash",
                        ));
                    }
                    Some(k.content.clone())
                }
            };
            let mut row_links = Vec::new();
            for (expected, (n, (l, t))) in links
                .remove(&raw)
                .unwrap_or_default()
                .into_iter()
                .enumerate()
            {
                if n != expected {
                    return Err(bad("index_links.n", format!("link {expected} is missing")));
                }
                let t = t
                    .map(|t| decode_path("index_links.target", &t))
                    .transpose()?;
                row_links.push((Content::from(l), t));
            }
            let parsed = content
                .as_ref()
                .map(|c| env.parse(c).links)
                .unwrap_or_default();
            if parsed.len() != row_links.len()
                || parsed.iter().zip(&row_links).any(|(a, (b, _))| a != b)
            {
                return Err(bad(
                    "index_links.link",
                    "the links do not match the content",
                ));
            }
            rows.push((
                r.get::<_, i64>(1)?,
                p,
                Row {
                    content,
                    stale: flag("index_rows.stale", r.get(3)?)?,
                    links: row_links,
                },
            ));
        }
    }
    if !links.is_empty() {
        return Err(bad("index_links.path", "a link has no row"));
    }
    unique_keys("index_rows.seq", rows.iter().map(|r| r.0))?;
    Ok(Index::from_parts(
        env, files, folders, unreadable, memory, rows,
    ))
}
