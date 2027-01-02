pub const SCHEMA_VERSION: i32 = 3;

pub(crate) const REQUIRED_TABLES: &[&str] = &[
    "files",
    "aliases",
    "links",
    "tags",
    "tasks",
    "fts_notes",
    "file_versions",
    "version_index",
    "index_files",
    "index_folders",
    "index_unreadable",
    "index_memory",
    "index_memory_parts",
    "index_rows",
    "index_links",
];

pub(crate) const CREATE_SCHEMA_SQL: &str = r#"
CREATE TABLE files (
    id INTEGER PRIMARY KEY,
    path TEXT NOT NULL UNIQUE,
    folded_path TEXT NOT NULL,
    disk_hash BLOB NOT NULL CHECK (length(disk_hash) = 32),
    mtime_ns INTEGER NOT NULL,
    ctime_ns INTEGER NOT NULL,
    size INTEGER NOT NULL CHECK (size >= 0),
    inode INTEGER NOT NULL,
    bom_len INTEGER NOT NULL CHECK (bom_len IN (0, 3)),
    stale INTEGER NOT NULL DEFAULT 0 CHECK (stale IN (0, 1)),
    indexed_at INTEGER NOT NULL
);

CREATE INDEX idx_files_folded_path ON files(folded_path);

CREATE TABLE aliases (
    file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
    alias TEXT NOT NULL
);

CREATE INDEX idx_aliases_file_id ON aliases(file_id);
CREATE INDEX idx_aliases_alias ON aliases(alias);

CREATE TABLE links (
    id INTEGER PRIMARY KEY,
    source_file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
    target_raw TEXT NOT NULL,
    target_folded TEXT NOT NULL,
    target_file_id INTEGER REFERENCES files(id) ON DELETE SET NULL,
    label TEXT NOT NULL,
    byte_start INTEGER NOT NULL CHECK (byte_start >= 0),
    byte_end INTEGER NOT NULL CHECK (byte_end >= byte_start)
);

CREATE INDEX idx_links_source_file_id ON links(source_file_id);
CREATE INDEX idx_links_target_folded ON links(target_folded);
CREATE INDEX idx_links_target_file_id ON links(target_file_id);

CREATE TABLE tags (
    file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
    tag TEXT NOT NULL,
    source TEXT NOT NULL CHECK (source IN ('frontmatter', 'inline')),
    byte_start INTEGER CHECK (byte_start IS NULL OR byte_start >= 0),
    byte_end INTEGER CHECK (byte_end IS NULL OR byte_end >= 0),
    CHECK (
        (byte_start IS NULL AND byte_end IS NULL)
        OR (byte_start IS NOT NULL AND byte_end IS NOT NULL AND byte_end >= byte_start)
    )
);

CREATE INDEX idx_tags_file_id ON tags(file_id);
CREATE INDEX idx_tags_tag ON tags(tag);

CREATE TABLE tasks (
    id INTEGER PRIMARY KEY,
    file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
    byte_offset INTEGER NOT NULL CHECK (byte_offset >= 0),
    line_hash BLOB NOT NULL CHECK (length(line_hash) = 32),
    status TEXT NOT NULL CHECK (status IN ('open', 'done', 'cancelled')),
    text TEXT NOT NULL,
    parent_heading TEXT,
    sched TEXT,
    due TEXT,
    repeat_kind TEXT CHECK (repeat_kind IS NULL OR repeat_kind IN ('every', 'after')),
    repeat_unit TEXT CHECK (repeat_unit IS NULL OR repeat_unit IN ('d', 'w', 'm', 'y')),
    repeat_count INTEGER CHECK (repeat_count IS NULL OR repeat_count > 0),
    priority INTEGER NOT NULL CHECK (priority IN (0, 1, 2, 3)),
    flagged INTEGER NOT NULL DEFAULT 0 CHECK (flagged IN (0, 1)),
    inline_tags TEXT NOT NULL,
    CHECK (
        (repeat_kind IS NULL AND repeat_unit IS NULL AND repeat_count IS NULL)
        OR (repeat_kind IS NOT NULL AND repeat_unit IS NOT NULL AND repeat_count IS NOT NULL)
    )
);

CREATE INDEX idx_tasks_file_id ON tasks(file_id);
CREATE INDEX idx_tasks_open ON tasks(file_id, byte_offset) WHERE status = 'open';

CREATE VIRTUAL TABLE fts_notes USING fts5(path, aliases, body, tokenize='unicode61');

CREATE TABLE file_versions (
    path TEXT NOT NULL,
    commit_oid TEXT NOT NULL,
    blob_oid TEXT NOT NULL,
    timestamp INTEGER NOT NULL,
    restore_point INTEGER NOT NULL DEFAULT 0,
    PRIMARY KEY (path, commit_oid)
);

CREATE INDEX idx_file_versions_path_ts ON file_versions(path, timestamp DESC);

CREATE TABLE version_index (
    id INTEGER PRIMARY KEY CHECK (id = 1),
    tip TEXT NOT NULL
);

CREATE TABLE index_files (
    path BLOB PRIMARY KEY,
    seq INTEGER NOT NULL,
    ino INTEGER NOT NULL,
    kind INTEGER NOT NULL CHECK (kind IN (0, 1, 2)),
    size INTEGER NOT NULL,
    mtime BLOB NOT NULL CHECK (length(mtime) = 16),
    ctime BLOB NOT NULL CHECK (length(ctime) = 16),
    online_only INTEGER NOT NULL CHECK (online_only IN (0, 1))
);

CREATE TABLE index_folders (
    path BLOB PRIMARY KEY,
    seq INTEGER NOT NULL,
    ino INTEGER NOT NULL
);

CREATE TABLE index_unreadable (
    pos INTEGER NOT NULL UNIQUE,
    path BLOB NOT NULL
);

CREATE TABLE index_memory (
    ino INTEGER NOT NULL UNIQUE,
    stat_ino INTEGER,
    stat_kind INTEGER CHECK (stat_kind IS NULL OR stat_kind IN (0, 1, 2)),
    stat_size INTEGER,
    stat_mtime BLOB CHECK (stat_mtime IS NULL OR length(stat_mtime) = 16),
    stat_ctime BLOB CHECK (stat_ctime IS NULL OR length(stat_ctime) = 16),
    stat_online INTEGER CHECK (stat_online IS NULL OR stat_online IN (0, 1)),
    parts INTEGER NOT NULL CHECK (parts >= 0),
    since BLOB NOT NULL CHECK (length(since) = 16),
    borrowed INTEGER NOT NULL CHECK (borrowed IN (0, 1)),
    CHECK (
        (stat_ino IS NULL AND stat_kind IS NULL AND stat_size IS NULL AND stat_mtime IS NULL
            AND stat_ctime IS NULL AND stat_online IS NULL)
        OR (stat_ino IS NOT NULL AND stat_kind IS NOT NULL AND stat_size IS NOT NULL
            AND stat_mtime IS NOT NULL AND stat_ctime IS NOT NULL AND stat_online IS NOT NULL)
    )
);

CREATE TABLE index_memory_parts (
    ino INTEGER NOT NULL REFERENCES index_memory(ino) ON DELETE CASCADE,
    n INTEGER NOT NULL CHECK (n >= 0),
    part BLOB NOT NULL,
    PRIMARY KEY (ino, n)
);

CREATE TABLE index_rows (
    path BLOB PRIMARY KEY,
    seq INTEGER NOT NULL,
    content_hash BLOB CHECK (content_hash IS NULL OR length(content_hash) = 32),
    stale INTEGER NOT NULL CHECK (stale IN (0, 1))
);

CREATE TABLE index_links (
    path BLOB NOT NULL REFERENCES index_rows(path) ON DELETE CASCADE,
    n INTEGER NOT NULL CHECK (n >= 0),
    link BLOB NOT NULL,
    target BLOB,
    PRIMARY KEY (path, n)
);

CREATE INDEX idx_index_links_target ON index_links(target);
"#;
