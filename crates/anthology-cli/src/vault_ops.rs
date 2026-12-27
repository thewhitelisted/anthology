use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use anthology_parse::{BlockKind, line_content, parse};
use anthology_text::Edit as TextEdit;
use anthology_vault::agenda::{Priority, Task, agenda};
use anthology_vault::dates::{format_date, parse_date};
use anthology_vault::db::{DbError, VaultDb};
use anthology_vault::disk_guard::{ReadError, SaveError, read_guarded, save_guarded};
use anthology_vault::exclusive_move::{MoveError, move_without_overwriting};
use anthology_vault::index::feed::{path_of, rel_of};
use anthology_vault::index::files::Files;
use anthology_vault::index::vault::Vault;
use anthology_vault::index::{Env, Index, Kind, Meta, Msg, Path as IndexPath, store};
use anthology_vault::links::{
    Change, FilePath, FileSet, IndexState, Move, Note, Volume, backlinks, folder_moves, link_spans,
    rewrite_vault,
};
use anthology_vault::registry::Dirs;
use anthology_vault::registry::system::{SystemVolume, Volume as _};
use anthology_vault::repeat::{AdvanceError, TaskDates, advance};
use anthology_vault::tasks::task_line_tokens;
use anthology_vault::watcher::disk::DiskView;
use anthology_vault::watcher::{Shadow, Touched, WatchError, settle_under_root};
use jiff::civil::Date;
use serde::Serialize;
use thiserror::Error;

use crate::args::{Options, TaskTarget};

const UTF8_BOM: &[u8] = "\u{feff}".as_bytes();

#[derive(Debug, Error)]
pub enum CliError {
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error(transparent)]
    Watch(#[from] WatchError),
    #[error(transparent)]
    Db(#[from] DbError),
    #[error(transparent)]
    Move(#[from] MoveError),
    #[error(transparent)]
    Read(#[from] ReadError),
    #[error(transparent)]
    Save(#[from] SaveError),
    #[error(transparent)]
    Advance(#[from] AdvanceError),
    #[error("{0}")]
    Message(String),
}

pub struct VaultContext {
    pub root: PathBuf,
    pub db_path: PathBuf,
    pub volume: Volume,
    pub env: Vault,
}

impl VaultContext {
    pub fn open(options: &Options) -> Result<VaultContext, CliError> {
        let root = fs::canonicalize(&options.vault).map_err(|source| CliError::Io {
            path: options.vault.clone(),
            source,
        })?;
        let meta = fs::metadata(&root).map_err(|source| CliError::Io {
            path: root.clone(),
            source,
        })?;
        if !meta.is_dir() {
            return Err(CliError::Message(format!(
                "{} is not a directory",
                root.display()
            )));
        }
        let case_sensitive = SystemVolume.is_case_sensitive(&root).unwrap_or(false);
        let volume = Volume { case_sensitive };
        let env = Vault { volume };
        let db_path = match &options.db {
            Some(path) => path.clone(),
            None => default_db_path(&root),
        };
        Ok(VaultContext {
            root,
            db_path,
            volume,
            env,
        })
    }

    pub fn vault_relative(&self, input: &Path) -> Result<FilePath, CliError> {
        let joined = if input.is_absolute() {
            input.to_path_buf()
        } else {
            self.root.join(input)
        };
        let normalized = normalize_path(&joined);
        let rel = normalized.strip_prefix(&self.root).map_err(|_| {
            CliError::Message(format!(
                "{} is outside vault {}",
                input.display(),
                self.root.display()
            ))
        })?;
        let mut parts = Vec::new();
        for comp in rel.components() {
            match comp {
                Component::Normal(seg) => {
                    let s = seg.to_str().ok_or_else(|| {
                        CliError::Message(format!("path {} is not valid UTF-8", input.display()))
                    })?;
                    parts.push(s);
                }
                Component::CurDir => {}
                _ => {
                    return Err(CliError::Message(format!(
                        "invalid vault-relative path: {}",
                        input.display()
                    )));
                }
            }
        }
        let joined_rel = parts.join("/");
        FilePath::new(&joined_rel)
            .map_err(|_| CliError::Message(format!("invalid vault file path: {}", input.display())))
    }
}

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn default_db_path(vault_root: &Path) -> PathBuf {
    let base = if let Some(cache_dir) = env::var_os("ANTHOLOGY_CACHE_DIR") {
        PathBuf::from(cache_dir)
    } else if let Some(home) = env::var_os("HOME") {
        Dirs::for_home(Path::new(&home)).caches
    } else {
        env::temp_dir().join("anthology-cli-cache")
    };
    let mut hash: u64 = 0xcbf29ce484222325;
    for byte in vault_root.as_os_str().as_encoded_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    base.join(format!("cli-{hash:016x}")).join("index.sqlite")
}

struct VaultScan {
    table: Vec<(IndexPath, Meta)>,
    unreadable: Vec<IndexPath>,
}

fn scan_vault(root: &Path) -> Result<VaultScan, CliError> {
    let disk = DiskView::new(root)?;
    let mut shadow = Shadow::default();
    let mut touched = Touched::default();
    touched.rescan.insert(PathBuf::new());
    let batch = settle_under_root(&mut shadow, &touched, &disk.pass(), disk.root_id())
        .map_err(|err| CliError::Message(format!("failed to scan {}: {err:?}", root.display())))?;
    let table = batch
        .table
        .into_iter()
        .map(|(p, m)| (path_of(&p), m))
        .collect();
    let unreadable = batch
        .unreadable
        .into_iter()
        .map(|(p, _)| path_of(&p))
        .collect();
    Ok(VaultScan { table, unreadable })
}

fn sync_index(ctx: &VaultContext, now: i128) -> Result<Index, CliError> {
    let VaultScan { table, unreadable } = scan_vault(&ctx.root)?;
    let files = Files::new(&ctx.root).map_err(|source| CliError::Io {
        path: ctx.root.clone(),
        source,
    })?;
    let mut may_recreate = true;
    let (mut db, _) = VaultDb::open_or_recreate(&ctx.db_path, &mut may_recreate)?;
    let mut index = match store::load(&db, &ctx.env) {
        Ok(loaded) => loaded,
        Err(err) if err.is_damage() => {
            let (recreated, _) = VaultDb::recreate(&ctx.db_path)?;
            db = recreated;
            Index::new()
        }
        Err(err) => return Err(CliError::Db(err)),
    };
    index.step(&ctx.env, &files, &Msg::Startup { table, unreadable }, now);
    store::save_all(&mut db, &mut index)?;
    Ok(index)
}

#[derive(Debug, Serialize)]
pub struct IndexSummary {
    pub vault: String,
    pub db: String,
    pub notes: usize,
    pub tasks: usize,
    pub links: usize,
    pub resolved_links: usize,
}

pub fn run_index(ctx: &VaultContext, now: i128) -> Result<IndexSummary, CliError> {
    let index = sync_index(ctx, now)?;
    let mut notes = 0usize;
    let mut tasks = 0usize;
    let mut links = 0usize;
    let mut resolved_links = 0usize;
    for (_, row) in index.rows() {
        notes += 1;
        links += row.links.len();
        resolved_links += row
            .links
            .iter()
            .filter(|(_, target)| target.is_some())
            .count();
        if let Some(content) = &row.content {
            tasks += ctx.env.parse(content).tasks.len();
        }
    }
    Ok(IndexSummary {
        vault: ctx.root.display().to_string(),
        db: ctx.db_path.display().to_string(),
        notes,
        tasks,
        links,
        resolved_links,
    })
}

#[derive(Debug, Serialize)]
pub struct AgendaItem {
    pub file: String,
    pub line: usize,
    pub byte_offset: usize,
    pub text: String,
    pub priority: Option<String>,
    pub sched: Option<String>,
    pub due: Option<String>,
    pub scheduled_days_ago: Option<u32>,
}

#[derive(Debug, Serialize)]
pub struct UpcomingGroup {
    pub date: String,
    pub tasks: Vec<AgendaItem>,
}

#[derive(Debug, Serialize)]
pub struct AgendaOutput {
    pub today: String,
    pub overdue: Vec<AgendaItem>,
    pub today_tasks: Vec<AgendaItem>,
    pub upcoming: Vec<UpcomingGroup>,
    pub inbox: Vec<AgendaItem>,
}

fn line_number_at(body: &str, byte_offset: usize) -> usize {
    let prefix = body.get(..byte_offset).unwrap_or(body);
    prefix.bytes().filter(|&b| b == b'\n').count() + 1
}

fn priority_label(priority: Option<Priority>) -> Option<String> {
    priority.map(|p| match p {
        Priority::High => "high".to_owned(),
        Priority::Med => "med".to_owned(),
        Priority::Low => "low".to_owned(),
    })
}

pub fn run_agenda(ctx: &VaultContext, today: Date, now: i128) -> Result<AgendaOutput, CliError> {
    let index = sync_index(ctx, now)?;
    let mut tasks: Vec<Task> = Vec::new();
    let mut extras: Vec<(String, usize, String)> = Vec::new();

    for (path, row) in index.rows() {
        let Some(content) = &row.content else {
            continue;
        };
        let body = content.strip_prefix(UTF8_BOM).unwrap_or(content);
        let Ok(text) = std::str::from_utf8(body) else {
            continue;
        };
        let rel = rel_of(path);
        let rel_display = rel.to_string_lossy().into_owned();
        for task_line in ctx.env.parse(content).tasks {
            let line = line_number_at(text, task_line.byte_offset);
            tasks.push(Task {
                state: task_line.state,
                dates: task_line.dates,
                repeat: task_line.repeat,
                priority: task_line.priority,
                tags: Vec::new(),
                path: rel.clone(),
                byte_offset: task_line.byte_offset,
            });
            extras.push((rel_display.clone(), line, task_line.text));
        }
    }

    let computed = agenda(&tasks, today);
    let make_item = |idx: usize, scheduled_days_ago: Option<u32>| {
        let task = &tasks[idx];
        let (file, line, text) = &extras[idx];
        AgendaItem {
            file: file.clone(),
            line: *line,
            byte_offset: task.byte_offset,
            text: text.clone(),
            priority: priority_label(task.priority),
            sched: task.dates.sched.map(format_date),
            due: task.dates.due.map(format_date),
            scheduled_days_ago,
        }
    };

    let overdue = computed
        .overdue
        .into_iter()
        .map(|i| make_item(i, None))
        .collect();
    let today_tasks = computed
        .today
        .into_iter()
        .map(|e| make_item(e.task, e.scheduled_days_ago.map(|n| n.get())))
        .collect();
    let upcoming = computed
        .upcoming
        .into_iter()
        .map(|day| UpcomingGroup {
            date: format_date(day.date),
            tasks: day.tasks.into_iter().map(|i| make_item(i, None)).collect(),
        })
        .collect();
    let inbox = computed
        .inbox
        .into_iter()
        .map(|i| make_item(i, None))
        .collect();

    Ok(AgendaOutput {
        today: format_date(today),
        overdue,
        today_tasks,
        upcoming,
        inbox,
    })
}

struct LoadedNote {
    note: Note,
    bom: Vec<u8>,
    disk_hash: anthology_vault::disk_guard::DiskHash,
}

struct VisibleVaultState {
    files: Vec<FilePath>,
    notes: Vec<LoadedNote>,
}

fn load_visible_vault_state(ctx: &VaultContext) -> Result<VisibleVaultState, CliError> {
    let VaultScan { table, .. } = scan_vault(&ctx.root)?;
    let mut visible_files: Vec<FilePath> = Vec::new();
    let mut notes = Vec::new();

    for (path, meta) in table {
        if meta.kind != Kind::File || !ctx.env.visible(&path) {
            continue;
        }
        let rel = rel_of(&path);
        let Some(rel_str) = rel.to_str() else {
            continue;
        };
        let Ok(file_path) = FilePath::new(rel_str) else {
            continue;
        };
        visible_files.push(file_path.clone());
        if !ctx.env.eligible(&path) {
            continue;
        }
        if meta.online_only {
            notes.push(LoadedNote {
                note: Note {
                    path: file_path,
                    text: String::new(),
                    index: IndexState::Current,
                    online_only: true,
                },
                bom: Vec::new(),
                disk_hash: anthology_vault::disk_guard::DiskHash::of_bytes(&[]),
            });
            continue;
        }
        let abs = ctx.root.join(&rel);
        let guarded = read_guarded(&abs)?;
        let has_bom = guarded.bytes.starts_with(UTF8_BOM);
        let body = if has_bom {
            &guarded.bytes[UTF8_BOM.len()..]
        } else {
            &guarded.bytes[..]
        };
        let Ok(text) = std::str::from_utf8(body) else {
            continue;
        };
        let bom = if has_bom {
            UTF8_BOM.to_vec()
        } else {
            Vec::new()
        };
        notes.push(LoadedNote {
            note: Note {
                path: file_path,
                text: text.to_owned(),
                index: IndexState::Current,
                online_only: false,
            },
            bom,
            disk_hash: guarded.disk_hash,
        });
    }

    Ok(VisibleVaultState {
        files: visible_files,
        notes,
    })
}

#[derive(Debug, Serialize)]
pub struct BacklinkHit {
    pub source: String,
    pub link_index: usize,
}

#[derive(Debug, Serialize)]
pub struct BacklinksOutput {
    pub target: String,
    pub backlinks: Vec<BacklinkHit>,
}

fn pick_file(files: &[FilePath], volume: Volume, wanted: &FilePath) -> Option<FilePath> {
    if let Some(exact) = files.iter().find(|f| *f == wanted) {
        return Some(exact.clone());
    }
    let key = volume.key(wanted.as_str());
    files
        .iter()
        .filter(|f| volume.key(f.as_str()) == key)
        .min_by(|a, b| a.as_str().cmp(b.as_str()))
        .cloned()
}

pub fn run_backlinks(ctx: &VaultContext, file: &Path) -> Result<BacklinksOutput, CliError> {
    let requested = ctx.vault_relative(file)?;
    let VisibleVaultState {
        files: visible_files,
        notes: loaded_notes,
    } = load_visible_vault_state(ctx)?;
    let target = pick_file(&visible_files, ctx.volume, &requested).ok_or_else(|| {
        CliError::Message(format!("file not found in vault: {}", requested.as_str()))
    })?;
    let file_set = FileSet::new(ctx.volume, visible_files);
    let notes: Vec<Note> = loaded_notes.into_iter().map(|entry| entry.note).collect();
    let mut found = backlinks(&link_spans, &file_set, &notes, &target);
    found.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()).then(a.1.cmp(&b.1)));
    let hits = found
        .into_iter()
        .map(|(source, link_index)| BacklinkHit {
            source: source.as_str().to_owned(),
            link_index,
        })
        .collect();
    Ok(BacklinksOutput {
        target: target.as_str().to_owned(),
        backlinks: hits,
    })
}

#[derive(Debug, Serialize)]
pub struct MoveOutput {
    pub from: String,
    pub to: String,
    pub updated_links: usize,
    pub updated_files: usize,
    pub files: Vec<String>,
}

fn count_changed_links(was: &str, wrote: &str) -> usize {
    let old_spans = link_spans(was);
    let new_spans = link_spans(wrote);
    if old_spans.len() != new_spans.len() {
        return old_spans.len().max(new_spans.len());
    }
    old_spans
        .iter()
        .zip(&new_spans)
        .filter(|(a, b)| was[a.start..a.end] != wrote[b.start..b.end] || a.angle != b.angle)
        .count()
}

pub fn run_mv(ctx: &VaultContext, src: &Path, dst: &Path) -> Result<MoveOutput, CliError> {
    let src_rel = ctx.vault_relative(src)?;
    let dst_rel = ctx.vault_relative(dst)?;
    let src_abs = ctx.root.join(src_rel.as_str());
    let dst_abs = ctx.root.join(dst_rel.as_str());

    let src_meta = fs::symlink_metadata(&src_abs).map_err(|source| CliError::Io {
        path: src_abs.clone(),
        source,
    })?;
    let is_dir = src_meta.is_dir();

    let VisibleVaultState {
        files: visible_files,
        notes: loaded_notes,
    } = load_visible_vault_state(ctx)?;
    let before = Arc::new(FileSet::new(ctx.volume, visible_files.clone()));

    let (file_moves, folder_move_list) = if is_dir {
        folder_moves(visible_files.iter(), &src_rel, &dst_rel)
    } else {
        let actual_src =
            pick_file(&visible_files, ctx.volume, &src_rel).unwrap_or_else(|| src_rel.clone());
        (
            vec![Move {
                old: actual_src,
                new: dst_rel.clone(),
            }],
            Vec::new(),
        )
    };

    let moved_map: std::collections::HashMap<FilePath, FilePath> = file_moves
        .iter()
        .map(|m| (m.old.clone(), m.new.clone()))
        .collect();
    let after_files: Vec<FilePath> = visible_files
        .iter()
        .map(|f| moved_map.get(f).cloned().unwrap_or_else(|| f.clone()))
        .collect();
    let after = Arc::new(FileSet::new(ctx.volume, after_files));
    let change = Change::new(before, after, &file_moves, &folder_move_list);

    let notes: Vec<Note> = loaded_notes
        .iter()
        .map(|entry| entry.note.clone())
        .collect();
    let mut note_meta: std::collections::HashMap<
        FilePath,
        (Vec<u8>, anthology_vault::disk_guard::DiskHash),
    > = loaded_notes
        .into_iter()
        .map(|entry| (entry.note.path, (entry.bom, entry.disk_hash)))
        .collect();

    let renamed = rewrite_vault(&link_spans, &change, &notes);

    move_without_overwriting(&src_abs, &dst_abs)?;

    let mut updated_links = 0usize;
    let mut updated_files: BTreeSet<String> = BTreeSet::new();

    for edit in &renamed.edits {
        let Some((bom, expected_hash)) = note_meta.remove(&edit.old) else {
            continue;
        };
        let mut bytes = Vec::with_capacity(bom.len() + edit.wrote.len());
        bytes.extend_from_slice(&bom);
        bytes.extend_from_slice(edit.wrote.as_bytes());
        let target_abs = ctx.root.join(edit.new.as_str());
        save_guarded(&target_abs, expected_hash, &bytes)?;
        updated_links += count_changed_links(&edit.was, &edit.wrote);
        updated_files.insert(edit.new.as_str().to_owned());
    }

    Ok(MoveOutput {
        from: src_rel.as_str().to_owned(),
        to: dst_rel.as_str().to_owned(),
        updated_links,
        updated_files: updated_files.len(),
        files: updated_files.into_iter().collect(),
    })
}

#[derive(Debug, Serialize)]
pub struct DoneOutput {
    pub file: String,
    pub line: usize,
    pub repeated: bool,
    pub next_sched: Option<String>,
    pub next_due: Option<String>,
}

fn line_range_1based(text: &str, target_line: usize) -> Option<std::ops::Range<usize>> {
    let mut current_line = 1usize;
    let mut start = 0usize;
    for (idx, byte) in text.bytes().enumerate() {
        if byte == b'\n' {
            if current_line == target_line {
                let end = if idx > start && text.as_bytes()[idx - 1] == b'\r' {
                    idx - 1
                } else {
                    idx
                };
                return Some(start..end);
            }
            current_line += 1;
            start = idx + 1;
        }
    }
    if current_line == target_line && start <= text.len() {
        let end = if text.len() > start && text.as_bytes()[text.len() - 1] == b'\r' {
            text.len() - 1
        } else {
            text.len()
        };
        Some(start..end)
    } else {
        None
    }
}

fn apply_edits(text: &str, mut edits: Vec<TextEdit>) -> String {
    edits.sort_by_key(|e| (e.range.start, e.range.end));
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for edit in edits {
        out.push_str(&text[cursor..edit.range.start]);
        out.push_str(&edit.text);
        cursor = edit.range.end;
    }
    out.push_str(&text[cursor..]);
    out
}

pub fn run_done(
    ctx: &VaultContext,
    target: &TaskTarget,
    today: Date,
) -> Result<DoneOutput, CliError> {
    let rel = ctx.vault_relative(&target.file)?;
    let abs = ctx.root.join(rel.as_str());
    let guarded = read_guarded(&abs)?;
    let has_bom = guarded.bytes.starts_with(UTF8_BOM);
    let body_bytes = if has_bom {
        &guarded.bytes[UTF8_BOM.len()..]
    } else {
        &guarded.bytes[..]
    };
    let text = std::str::from_utf8(body_bytes)
        .map_err(|_| CliError::Message(format!("{} is not valid UTF-8", rel.as_str())))?;
    let target_range = line_range_1based(text, target.line).ok_or_else(|| {
        CliError::Message(format!("{}:{} is out of range", rel.as_str(), target.line))
    })?;

    let document = parse(text);
    let mut matched = None;
    for block in document.blocks() {
        for idx in block.preorder() {
            let BlockKind::ListItem(item) = &block[idx].kind else {
                continue;
            };
            let Some(task) = item.task else {
                continue;
            };
            let line = line_content(text, task.checkbox.start);
            if line == target_range {
                matched = Some((block, task, line));
                break;
            }
        }
        if matched.is_some() {
            break;
        }
    }

    let Some((block, task, line)) = matched else {
        return Err(CliError::Message(format!(
            "{}:{} is not a task line",
            rel.as_str(),
            target.line
        )));
    };
    if task.state != anthology_parse::TaskState::Open {
        return Err(CliError::Message(format!(
            "{}:{} is not an open task",
            rel.as_str(),
            target.line
        )));
    }

    let tokens = task_line_tokens(&block, text, line.clone());
    let mut edits: Vec<TextEdit> = Vec::new();
    let mut repeated = false;
    let mut next_sched = None;
    let mut next_due = None;

    if let Some(rule) = tokens.repeat {
        repeated = true;
        let dates = TaskDates {
            sched: tokens.sched.as_ref().and_then(|(_, s)| parse_date(s).ok()),
            due: tokens.due.as_ref().and_then(|(_, s)| parse_date(s).ok()),
        };
        let next = advance(dates, rule, today)?;
        next_sched = next.sched.map(format_date);
        next_due = next.due.map(format_date);
        match (tokens.sched, next.sched) {
            (Some((span, _)), Some(date)) => {
                edits.push(TextEdit::new(
                    span.start..span.end,
                    format!("@sched({})", format_date(date)),
                ));
            }
            (None, Some(date)) => {
                edits.push(TextEdit::new(
                    line.end..line.end,
                    format!(" @sched({})", format_date(date)),
                ));
            }
            _ => {}
        }
        if let (Some((span, _)), Some(date)) = (tokens.due, next.due) {
            edits.push(TextEdit::new(
                span.start..span.end,
                format!("@due({})", format_date(date)),
            ));
        }
    } else {
        edits.push(TextEdit::new(task.checkbox.start..task.checkbox.end, "[x]"));
    }

    let updated_text = apply_edits(text, edits);
    let mut out_bytes =
        Vec::with_capacity(usize::from(has_bom) * UTF8_BOM.len() + updated_text.len());
    if has_bom {
        out_bytes.extend_from_slice(UTF8_BOM);
    }
    out_bytes.extend_from_slice(updated_text.as_bytes());
    save_guarded(&abs, guarded.disk_hash, &out_bytes)?;

    Ok(DoneOutput {
        file: rel.as_str().to_owned(),
        line: target.line,
        repeated,
        next_sched,
        next_due,
    })
}
