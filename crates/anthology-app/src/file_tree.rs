use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use anthology_vault::watcher::{is_hidden, is_vault_relative};

use crate::fuzzy_finder::is_markdown_path;
use crate::line_input::{LineEditOutcome, LineInput};
use crate::vault::{Entry, EntryKind, VaultSource};

pub const SIDEBAR_W_DEFAULT: f32 = 240.0;
pub const SIDEBAR_W_MIN: f32 = 180.0;
pub const SIDEBAR_W_MAX: f32 = 400.0;
pub const TREE_ROW_H: f32 = 26.0;
pub const TREE_INDENT: f32 = 14.0;
pub const TREE_ICON: f32 = 14.0;
pub const TREE_HOVER_EXPAND_MS: u64 = 600;

pub fn clamp_sidebar_width(width: f32) -> f32 {
    width.clamp(SIDEBAR_W_MIN, SIDEBAR_W_MAX)
}

pub fn natural_cmp(a: &str, b: &str) -> Ordering {
    let mut ai = a.char_indices().peekable();
    let mut bi = b.char_indices().peekable();

    loop {
        match (ai.peek().copied(), bi.peek().copied()) {
            (None, None) => return a.cmp(b),
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some((a_start, ac)), Some((b_start, bc)))
                if ac.is_ascii_digit() && bc.is_ascii_digit() =>
            {
                let mut a_end = a_start;
                while let Some(&(idx, c)) = ai.peek() {
                    if c.is_ascii_digit() {
                        a_end = idx + c.len_utf8();
                        ai.next();
                    } else {
                        break;
                    }
                }
                let mut b_end = b_start;
                while let Some(&(idx, c)) = bi.peek() {
                    if c.is_ascii_digit() {
                        b_end = idx + c.len_utf8();
                        bi.next();
                    } else {
                        break;
                    }
                }
                let a_digits = &a[a_start..a_end];
                let b_digits = &b[b_start..b_end];
                let a_trimmed = a_digits.trim_start_matches('0');
                let b_trimmed = b_digits.trim_start_matches('0');
                let num_ord = a_trimmed
                    .len()
                    .cmp(&b_trimmed.len())
                    .then_with(|| a_trimmed.cmp(b_trimmed));
                if num_ord != Ordering::Equal {
                    return num_ord;
                }
                let len_ord = a_digits.len().cmp(&b_digits.len());
                if len_ord != Ordering::Equal {
                    return len_ord;
                }
            }
            (Some((_, ac)), Some((_, bc))) => {
                let ord = ac.to_lowercase().cmp(bc.to_lowercase());
                if ord != Ordering::Equal {
                    return ord;
                }
                ai.next();
                bi.next();
            }
        }
    }
}

pub fn sort_entries_natural(entries: &mut [Entry]) {
    entries.sort_by(|a, b| {
        a.kind.cmp(&b.kind).then_with(|| {
            let a_name = a.name().to_string_lossy();
            let b_name = b.name().to_string_lossy();
            natural_cmp(&a_name, &b_name)
        })
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FileTreeRow {
    Folder {
        rel_path: PathBuf,
        name: String,
        depth: usize,
        expanded: bool,
    },
    File {
        rel_path: PathBuf,
        name: String,
        display_name: String,
        depth: usize,
        is_markdown: bool,
    },
    EmptyFolder {
        parent_rel: PathBuf,
        depth: usize,
        label: String,
    },
    EmptyVaultMessage,
    EmptyVaultNewNote,
}

impl FileTreeRow {
    pub fn is_selectable(&self) -> bool {
        !matches!(self, Self::EmptyFolder { .. } | Self::EmptyVaultMessage)
    }

    pub fn rel_path(&self) -> Option<&Path> {
        match self {
            Self::Folder { rel_path, .. } | Self::File { rel_path, .. } => Some(rel_path),
            Self::EmptyFolder { .. } | Self::EmptyVaultMessage | Self::EmptyVaultNewNote => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineRenameState {
    pub rel_path: PathBuf,
    pub text: String,
    pub all_selected: bool,
    pub is_folder: bool,
    pub is_markdown: bool,
    input: LineInput,
}

impl InlineRenameState {
    pub fn for_note(rel_path: PathBuf) -> Self {
        Self::for_file(rel_path, true)
    }

    pub fn for_file(rel_path: PathBuf, is_markdown: bool) -> Self {
        let name = rel_path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let text = if is_markdown {
            name.strip_suffix(".md")
                .or_else(|| name.strip_suffix(".MD"))
                .unwrap_or(&name)
                .to_owned()
        } else {
            name
        };
        let mut input = LineInput::new(text.clone());
        input.select_all();
        Self {
            rel_path,
            text,
            all_selected: true,
            is_folder: false,
            is_markdown,
            input,
        }
    }

    pub fn for_folder(rel_path: PathBuf) -> Self {
        let text = rel_path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut input = LineInput::new(text.clone());
        input.select_all();
        Self {
            rel_path,
            text,
            all_selected: true,
            is_folder: true,
            is_markdown: false,
            input,
        }
    }

    pub fn input(&self) -> &LineInput {
        &self.input
    }

    fn sync_from_input(&mut self) {
        self.text = self.input.text().to_owned();
        self.all_selected = !self.text.is_empty() && self.input.selection() == (0..self.text.len());
    }

    pub fn push_str(&mut self, s: &str) {
        let _ = self.input.insert_str(s);
        self.sync_from_input();
    }

    pub fn backspace(&mut self) {
        let _ = self.input.backspace();
        self.sync_from_input();
    }

    #[allow(clippy::too_many_arguments)]
    pub fn handle_key_edit(
        &mut self,
        key: &str,
        platform: bool,
        alt: bool,
        control: bool,
        shift: bool,
        text_input: Option<&str>,
        clipboard_read: impl FnOnce() -> Option<String>,
        clipboard_write: impl FnOnce(String),
    ) -> LineEditOutcome {
        let outcome = self.input.handle_key_edit(
            key,
            platform,
            alt,
            control,
            shift,
            text_input,
            clipboard_read,
            clipboard_write,
        );
        if outcome == LineEditOutcome::Changed {
            self.sync_from_input();
        }
        outcome
    }
}

#[derive(Debug, Clone)]
pub struct FileTreeState {
    expanded: HashSet<PathBuf>,
    children_cache: HashMap<PathBuf, Vec<Entry>>,
    rows: Vec<FileTreeRow>,
    selected: Option<usize>,
    show_all_files: bool,
    inline_rename: Option<InlineRenameState>,
}

impl Default for FileTreeState {
    fn default() -> Self {
        Self::new()
    }
}

impl FileTreeState {
    pub fn new() -> Self {
        Self {
            expanded: HashSet::new(),
            children_cache: HashMap::new(),
            rows: Vec::new(),
            selected: None,
            show_all_files: false,
            inline_rename: None,
        }
    }

    pub fn rows(&self) -> &[FileTreeRow] {
        &self.rows
    }

    pub fn selected_index(&self) -> Option<usize> {
        self.selected
    }

    pub fn selected_row(&self) -> Option<&FileTreeRow> {
        self.selected.and_then(|idx| self.rows.get(idx))
    }

    pub fn show_all_files(&self) -> bool {
        self.show_all_files
    }

    pub fn is_expanded(&self, folder: &Path) -> bool {
        self.expanded.contains(folder)
    }

    pub fn inline_rename(&self) -> Option<&InlineRenameState> {
        self.inline_rename.as_ref()
    }

    pub fn inline_rename_mut(&mut self) -> Option<&mut InlineRenameState> {
        self.inline_rename.as_mut()
    }

    pub fn start_inline_rename(&mut self) -> bool {
        let state = match self.selected_row() {
            Some(FileTreeRow::File {
                rel_path,
                is_markdown,
                ..
            }) => InlineRenameState::for_file(rel_path.clone(), *is_markdown),
            Some(FileTreeRow::Folder { rel_path, .. }) => {
                InlineRenameState::for_folder(rel_path.clone())
            }
            _ => return false,
        };
        self.inline_rename = Some(state);
        true
    }

    pub fn start_inline_rename_for_path(&mut self, rel_path: &Path) -> bool {
        if !self.select_path(rel_path) {
            return false;
        }
        self.start_inline_rename()
    }

    pub fn remap_expanded_folder(&mut self, old_rel: &Path, new_rel: &Path) {
        let existing: Vec<PathBuf> = self.expanded.iter().cloned().collect();
        for path in existing {
            if path == old_rel {
                self.expanded.remove(&path);
                self.expanded.insert(new_rel.to_path_buf());
            } else if let Ok(suffix) = path.strip_prefix(old_rel) {
                self.expanded.remove(&path);
                self.expanded.insert(new_rel.join(suffix));
            }
        }
    }

    pub fn cancel_inline_rename(&mut self) {
        self.inline_rename = None;
    }

    pub fn take_inline_rename(&mut self) -> Option<InlineRenameState> {
        self.inline_rename.take()
    }

    pub fn toggle_show_all_files(&mut self, vault: Option<&dyn VaultSource>) {
        self.show_all_files = !self.show_all_files;
        self.rebuild_rows(vault);
    }

    pub fn set_show_all_files(&mut self, show_all: bool, vault: Option<&dyn VaultSource>) {
        self.show_all_files = show_all;
        self.rebuild_rows(vault);
    }

    pub fn refresh(&mut self, vault: Option<&dyn VaultSource>) {
        let prev_selected = self
            .selected_row()
            .and_then(|row| row.rel_path().map(Path::to_path_buf));
        self.children_cache.clear();
        if let Some(vault) = vault {
            self.load_folder(Path::new(""), vault);
            let expanded_paths: Vec<PathBuf> = self.expanded.iter().cloned().collect();
            for folder in expanded_paths {
                if !self.load_folder(&folder, vault) {
                    self.expanded.remove(&folder);
                }
            }
        }
        self.rebuild_rows(vault);
        if let Some(prev) = prev_selected {
            self.select_path(&prev);
        }
    }

    pub fn expand_folder(&mut self, folder: &Path, vault: Option<&dyn VaultSource>) -> bool {
        if folder.as_os_str().is_empty() {
            return false;
        }
        let inserted = self.expanded.insert(folder.to_path_buf());
        if let Some(vault) = vault
            && !self.children_cache.contains_key(folder)
        {
            self.load_folder(folder, vault);
        }
        self.rebuild_rows(vault);
        inserted
    }

    pub fn collapse_folder(&mut self, folder: &Path, vault: Option<&dyn VaultSource>) -> bool {
        let removed = self.expanded.remove(folder);
        if removed {
            self.rebuild_rows(vault);
        }
        removed
    }

    pub fn toggle_folder(&mut self, folder: &Path, vault: Option<&dyn VaultSource>) -> bool {
        if self.expanded.contains(folder) {
            self.collapse_folder(folder, vault);
            false
        } else {
            self.expand_folder(folder, vault);
            true
        }
    }

    pub fn expand_ancestors(&mut self, rel_path: &Path, vault: Option<&dyn VaultSource>) {
        if let Some(vault) = vault
            && !self.children_cache.contains_key(Path::new(""))
        {
            self.load_folder(Path::new(""), vault);
        }
        let mut current = rel_path.parent();
        let mut ancestors = Vec::new();
        while let Some(parent) = current {
            if parent.as_os_str().is_empty() {
                break;
            }
            ancestors.push(parent.to_path_buf());
            current = parent.parent();
        }
        for ancestor in ancestors.into_iter().rev() {
            self.expanded.insert(ancestor.clone());
            if let Some(vault) = vault
                && !self.children_cache.contains_key(&ancestor)
            {
                self.load_folder(&ancestor, vault);
            }
        }
        self.rebuild_rows(vault);
    }

    pub fn reveal_path(&mut self, rel_path: &Path, vault: Option<&dyn VaultSource>) -> bool {
        self.expand_ancestors(rel_path, vault);
        self.select_path(rel_path)
    }

    pub fn select_path(&mut self, rel_path: &Path) -> bool {
        if let Some(idx) = self
            .rows
            .iter()
            .position(|row| row.rel_path() == Some(rel_path))
        {
            self.selected = Some(idx);
            true
        } else {
            false
        }
    }

    pub fn select_index(&mut self, index: usize) -> bool {
        if self.rows.get(index).is_some_and(FileTreeRow::is_selectable) {
            self.selected = Some(index);
            true
        } else {
            false
        }
    }

    pub fn move_up(&mut self) -> bool {
        let Some(current) = self.selected else {
            self.selected = self.rows.iter().rposition(FileTreeRow::is_selectable);
            return self.selected.is_some();
        };
        for idx in (0..current).rev() {
            if self.rows[idx].is_selectable() {
                self.selected = Some(idx);
                return true;
            }
        }
        false
    }

    pub fn move_down(&mut self) -> bool {
        let start = match self.selected {
            Some(current) => current + 1,
            None => 0,
        };
        for idx in start..self.rows.len() {
            if self.rows[idx].is_selectable() {
                self.selected = Some(idx);
                return true;
            }
        }
        false
    }

    pub fn handle_left(&mut self, vault: Option<&dyn VaultSource>) -> bool {
        let Some(row) = self.selected_row().cloned() else {
            return false;
        };
        match row {
            FileTreeRow::Folder {
                rel_path,
                expanded: true,
                ..
            } => {
                self.collapse_folder(&rel_path, vault);
                self.select_path(&rel_path);
                true
            }
            FileTreeRow::Folder { rel_path, .. } | FileTreeRow::File { rel_path, .. } => {
                let Some(parent) = rel_path.parent().filter(|p| !p.as_os_str().is_empty()) else {
                    return false;
                };
                self.select_path(parent)
            }
            _ => false,
        }
    }

    pub fn handle_right(&mut self, vault: Option<&dyn VaultSource>) -> bool {
        let Some(idx) = self.selected else {
            return false;
        };
        let Some(FileTreeRow::Folder {
            rel_path,
            expanded,
            depth,
            ..
        }) = self.rows.get(idx).cloned()
        else {
            return false;
        };
        if !expanded {
            self.expand_folder(&rel_path, vault);
            self.select_path(&rel_path);
            return true;
        }
        for next_idx in (idx + 1)..self.rows.len() {
            match &self.rows[next_idx] {
                FileTreeRow::Folder { depth: d, .. } | FileTreeRow::File { depth: d, .. }
                    if *d == depth + 1 =>
                {
                    self.selected = Some(next_idx);
                    return true;
                }
                FileTreeRow::Folder { depth: d, .. }
                | FileTreeRow::File { depth: d, .. }
                | FileTreeRow::EmptyFolder { depth: d, .. }
                    if *d <= depth =>
                {
                    break;
                }
                _ => {}
            }
        }
        false
    }

    pub fn target_folder_for_new_note(&self) -> PathBuf {
        match self.selected_row() {
            Some(FileTreeRow::Folder { rel_path, .. }) => rel_path.clone(),
            Some(FileTreeRow::File { rel_path, .. }) => {
                rel_path.parent().map(Path::to_path_buf).unwrap_or_default()
            }
            _ => PathBuf::new(),
        }
    }

    pub fn can_drop_note_on_folder(source_rel: &Path, target_folder_rel: &Path) -> bool {
        Self::can_drop_entry_on_folder(source_rel, false, target_folder_rel)
    }

    pub fn can_drop_entry_on_folder(
        source_rel: &Path,
        is_folder: bool,
        target_folder_rel: &Path,
    ) -> bool {
        let current_parent = source_rel.parent().unwrap_or_else(|| Path::new(""));
        if current_parent == target_folder_rel {
            return false;
        }
        if is_folder
            && (target_folder_rel == source_rel || target_folder_rel.starts_with(source_rel))
        {
            return false;
        }
        true
    }

    pub fn folder_item_count(&self, folder: &Path) -> Option<usize> {
        self.children_cache.get(folder).map(|entries| {
            entries
                .iter()
                .filter(|child| {
                    child.kind == EntryKind::File
                        && (self.show_all_files || is_markdown_path(&child.path))
                })
                .count()
        })
    }

    fn load_folder(&mut self, folder: &Path, vault: &dyn VaultSource) -> bool {
        match vault.list(folder) {
            Ok(mut entries) => {
                sort_entries_natural(&mut entries);
                self.children_cache.insert(folder.to_path_buf(), entries);
                true
            }
            Err(_) => {
                self.children_cache.remove(folder);
                false
            }
        }
    }

    fn rebuild_rows(&mut self, vault: Option<&dyn VaultSource>) {
        if let Some(vault) = vault
            && !self.children_cache.contains_key(Path::new(""))
        {
            self.load_folder(Path::new(""), vault);
        }
        let prev_selected_path = self
            .selected
            .and_then(|idx| self.rows.get(idx))
            .and_then(|row| row.rel_path().map(Path::to_path_buf));

        let mut rows = Vec::new();
        self.append_folder_rows(Path::new(""), 0, &mut rows);
        if rows.is_empty() {
            rows.push(FileTreeRow::EmptyVaultMessage);
            rows.push(FileTreeRow::EmptyVaultNewNote);
        }
        self.rows = rows;

        if let Some(prev) = prev_selected_path
            && self.select_path(&prev)
        {
            return;
        }
        if let Some(idx) = self.selected
            && self.rows.get(idx).is_some_and(FileTreeRow::is_selectable)
        {
            return;
        }
        self.selected = self.rows.iter().position(FileTreeRow::is_selectable);
    }

    fn append_folder_rows(&self, folder: &Path, depth: usize, out: &mut Vec<FileTreeRow>) {
        let Some(entries) = self.children_cache.get(folder) else {
            return;
        };
        let mut visible_count = 0usize;
        let mut hidden_other_files = 0usize;

        for entry in entries {
            let name = entry.name().to_string_lossy().into_owned();
            match entry.kind {
                EntryKind::Folder => {
                    visible_count += 1;
                    let expanded = self.expanded.contains(&entry.path);
                    out.push(FileTreeRow::Folder {
                        rel_path: entry.path.clone(),
                        name,
                        depth,
                        expanded,
                    });
                    if expanded {
                        self.append_folder_rows(&entry.path, depth + 1, out);
                    }
                }
                EntryKind::File => {
                    let is_markdown = is_markdown_path(&entry.path);
                    if !is_markdown && !self.show_all_files {
                        hidden_other_files += 1;
                        continue;
                    }
                    visible_count += 1;
                    let display_name = if is_markdown {
                        name.strip_suffix(".md")
                            .or_else(|| name.strip_suffix(".MD"))
                            .unwrap_or(&name)
                            .to_owned()
                    } else {
                        name.clone()
                    };
                    out.push(FileTreeRow::File {
                        rel_path: entry.path.clone(),
                        name,
                        display_name,
                        depth,
                        is_markdown,
                    });
                }
            }
        }

        if visible_count == 0 && !folder.as_os_str().is_empty() {
            let label = if !self.show_all_files && hidden_other_files > 0 {
                if hidden_other_files == 1 {
                    "No notes \u{00B7} 1 other file".to_owned()
                } else {
                    format!("No notes \u{00B7} {hidden_other_files} other files")
                }
            } else {
                "No notes".to_owned()
            };
            out.push(FileTreeRow::EmptyFolder {
                parent_rel: folder.to_path_buf(),
                depth,
                label,
            });
        }
    }
}

pub fn sanitize_entry_name(raw: &str) -> Option<String> {
    let cleaned: String = raw
        .chars()
        .filter(|&c| c != '/' && c != '\\' && c != ':' && !c.is_control())
        .collect();
    let trimmed = cleaned.trim().trim_end_matches('.');
    if trimmed.is_empty() || matches!(trimmed, "." | "..") || trimmed.starts_with('.') {
        return None;
    }
    Some(trimmed.to_owned())
}

fn existing_ci_names(dir: &Path) -> HashSet<String> {
    let mut names = HashSet::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return names;
    };
    for entry in entries.flatten() {
        names.insert(entry.file_name().to_string_lossy().to_lowercase());
    }
    names
}

pub fn create_folder_in_vault(vault_root: &Path, parent_rel: &Path) -> io::Result<PathBuf> {
    if !parent_rel.as_os_str().is_empty()
        && (!is_vault_relative(parent_rel) || is_hidden(parent_rel))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "parent folder must be a visible vault-relative path",
        ));
    }
    let parent_abs = if parent_rel.as_os_str().is_empty() {
        vault_root.to_path_buf()
    } else {
        vault_root.join(parent_rel)
    };
    fs::create_dir_all(&parent_abs)?;
    let existing = existing_ci_names(&parent_abs);
    let mut attempt = 1usize;
    loop {
        let name = if attempt == 1 {
            "Untitled Folder".to_owned()
        } else {
            format!("Untitled Folder {attempt}")
        };
        if existing.contains(&name.to_lowercase()) {
            attempt += 1;
            continue;
        }
        let target_abs = parent_abs.join(&name);
        match fs::create_dir(&target_abs) {
            Ok(()) => {
                return Ok(if parent_rel.as_os_str().is_empty() {
                    PathBuf::from(name)
                } else {
                    parent_rel.join(name)
                });
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                attempt += 1;
            }
            Err(err) => return Err(err),
        }
    }
}

pub fn duplicate_file_in_vault(vault_root: &Path, source_rel: &Path) -> io::Result<PathBuf> {
    if !is_vault_relative(source_rel) || is_hidden(source_rel) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source must be a visible vault-relative path",
        ));
    }
    let source_abs = vault_root.join(source_rel);
    if !source_abs.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            "source file does not exist",
        ));
    }
    let parent_rel = source_rel.parent().unwrap_or_else(|| Path::new(""));
    let parent_abs = if parent_rel.as_os_str().is_empty() {
        vault_root.to_path_buf()
    } else {
        vault_root.join(parent_rel)
    };
    let stem = source_rel
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "Untitled".to_owned());
    let ext = source_rel
        .extension()
        .map(|e| format!(".{}", e.to_string_lossy()))
        .unwrap_or_default();
    let existing = existing_ci_names(&parent_abs);
    let mut attempt = 1usize;
    loop {
        let candidate_name = if attempt == 1 {
            format!("{stem} copy{ext}")
        } else {
            format!("{stem} copy {attempt}{ext}")
        };
        if existing.contains(&candidate_name.to_lowercase()) {
            attempt += 1;
            continue;
        }
        let dest_abs = parent_abs.join(&candidate_name);
        if dest_abs.exists() {
            attempt += 1;
            continue;
        }
        fs::copy(&source_abs, &dest_abs)?;
        return Ok(if parent_rel.as_os_str().is_empty() {
            PathBuf::from(candidate_name)
        } else {
            parent_rel.join(candidate_name)
        });
    }
}

fn unique_trash_destination(trash_dir: &Path, source_name: &str, is_dir: bool) -> PathBuf {
    let existing = existing_ci_names(trash_dir);
    let (stem, ext) = if is_dir {
        (source_name.to_owned(), String::new())
    } else {
        let path = Path::new(source_name);
        let s = path
            .file_stem()
            .map(|v| v.to_string_lossy().into_owned())
            .unwrap_or_else(|| source_name.to_owned());
        let e = path
            .extension()
            .map(|v| format!(".{}", v.to_string_lossy()))
            .unwrap_or_default();
        (s, e)
    };
    let mut attempt = 1usize;
    loop {
        let candidate = if attempt == 1 {
            source_name.to_owned()
        } else {
            format!("{stem} {attempt}{ext}")
        };
        if !existing.contains(&candidate.to_lowercase()) && !trash_dir.join(&candidate).exists() {
            return trash_dir.join(candidate);
        }
        attempt += 1;
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let file_type = entry.file_type()?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if file_type.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else if file_type.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

pub fn move_to_trash_in(path: &Path, trash_dir: &Path) -> io::Result<PathBuf> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "refusing to trash symlink",
        ));
    }
    fs::create_dir_all(trash_dir)?;
    let source_name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "path has no file name"))?;
    let dest = unique_trash_destination(trash_dir, &source_name, meta.is_dir());
    match fs::rename(path, &dest) {
        Ok(()) => Ok(dest),
        Err(err) if err.kind() == io::ErrorKind::CrossesDevices => {
            if meta.is_dir() {
                copy_dir_recursive(path, &dest)?;
                fs::remove_dir_all(path)?;
            } else {
                fs::copy(path, &dest)?;
                fs::remove_file(path)?;
            }
            Ok(dest)
        }
        Err(err) => Err(err),
    }
}

pub fn default_trash_dir() -> io::Result<PathBuf> {
    let home = env::var_os("HOME").ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::NotFound,
            "HOME environment variable is not set",
        )
    })?;
    Ok(PathBuf::from(home).join(".Trash"))
}

pub fn move_to_trash(path: &Path) -> io::Result<PathBuf> {
    let trash_dir = default_trash_dir()?;
    move_to_trash_in(path, &trash_dir)
}
