use std::io;
use std::ops::Range;
use std::path::{Component, Path, PathBuf};

use anthology_parse::{BlockKind, parse};
use anthology_text::TextBuffer;
use anthology_vault::disk_guard::{self, SaveError, SaveOutcome};
use anthology_vault::links::Volume;

use super::{BufferState, DocumentSource, EditorSaveError, EditorState};
use crate::draft_recovery::{DraftRecord, DraftRecoveryStore, StoredDraft};
use crate::links_ui::{existing_folder_keys, sanitize_note_stem, truncate_grapheme_safe};

const DRAFT_MAX_STEM_CHARS: usize = 60;

fn skip_leading_frontmatter(text: &str) -> &str {
    let mut lines = text.split_inclusive('\n');
    let Some(first) = lines.next() else {
        return text;
    };
    if first.trim_end_matches(['\r', '\n']) != "---" {
        return text;
    }
    let mut consumed = first.len();
    for line in lines {
        consumed += line.len();
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed == "---" || trimmed == "..." {
            return &text[consumed..];
        }
    }
    text
}

fn extract_atx_heading(line: &str) -> Option<&str> {
    let trimmed_start = line.trim_start_matches(' ');
    if line.len() - trimmed_start.len() > 3 {
        return None;
    }
    let hashes = trimmed_start.bytes().take_while(|&b| b == b'#').count();
    if hashes == 0 || hashes > 6 {
        return None;
    }
    let rest = &trimmed_start[hashes..];
    if !rest.is_empty() && !rest.starts_with([' ', '\t']) {
        return None;
    }
    let rest = rest.trim();
    let without_closing = rest.trim_end_matches('#');
    let content = if without_closing.len() < rest.len()
        && (without_closing.is_empty() || without_closing.ends_with([' ', '\t']))
    {
        without_closing.trim()
    } else {
        rest
    };
    (!content.is_empty()).then_some(content)
}

fn sanitize_draft_stem(raw: &str) -> Option<String> {
    let filtered: String = raw
        .chars()
        .filter(|&c| {
            !matches!(c, '/' | '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|') && !c.is_control()
        })
        .collect();
    let collapsed = filtered.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.trim_matches(['.', ' ']).is_empty() {
        return None;
    }
    let stem = sanitize_note_stem(&collapsed, 0);
    let cap = stem
        .char_indices()
        .nth(DRAFT_MAX_STEM_CHARS)
        .map_or(stem.len(), |(at, _)| at);
    let capped = truncate_grapheme_safe(&stem, cap).trim_end_matches(['.', ' ']);
    (!capped.is_empty()).then(|| capped.to_owned())
}

fn lines_outside_fences(text: &str) -> Vec<&str> {
    let document = parse(text);
    let fences: Vec<Range<usize>> = document
        .blocks()
        .iter()
        .flat_map(|block| block.nodes())
        .filter(|node| matches!(node.kind, BlockKind::FencedCode { .. }))
        .map(|node| node.span.start..node.span.end)
        .collect();
    let mut start = text.len() - skip_leading_frontmatter(text).len();
    text[start..]
        .split_inclusive('\n')
        .filter_map(|raw| {
            let line = raw.trim_end_matches(['\r', '\n']);
            let span = start..start + line.len();
            start += raw.len();
            let fenced = fences
                .iter()
                .any(|fence| span.start < fence.end && fence.start < span.end.max(span.start + 1));
            (!fenced).then_some(line)
        })
        .collect()
}

fn is_heading_line(line: &str) -> bool {
    extract_atx_heading(line).is_some() || line.trim().trim_start_matches('#').is_empty()
}

pub fn derive_draft_stem(text: &str) -> String {
    let lines = lines_outside_fences(text);
    let headings = lines.iter().filter_map(|line| extract_atx_heading(line));
    let plain = lines.iter().copied().filter(|line| !is_heading_line(line));
    headings
        .chain(plain)
        .find_map(sanitize_draft_stem)
        .unwrap_or_else(|| "Untitled".to_owned())
}

fn draft_filename_for_attempt(stem: &str, attempt: usize) -> String {
    if attempt <= 1 {
        format!("{stem}.md")
    } else {
        format!("{stem} {attempt}.md")
    }
}

fn next_draft_attempt(target_dir: &Path, stem: &str) -> usize {
    let volume = Volume {
        case_sensitive: false,
    };
    let existing = existing_folder_keys(target_dir, volume);
    let mut attempt = 1usize;
    while existing.contains(&volume.key(&draft_filename_for_attempt(stem, attempt))) {
        attempt += 1;
    }
    attempt
}

pub fn resolve_draft_save_path(target_dir: &Path, text: &str) -> PathBuf {
    let stem = derive_draft_stem(text);
    let attempt = next_draft_attempt(target_dir, &stem);
    target_dir.join(draft_filename_for_attempt(&stem, attempt))
}

fn create_folders_below(vault_root: &Path, target_dir: &Path) -> Result<(), (PathBuf, io::Error)> {
    let failed = |path: &Path, kind: io::ErrorKind| (path.to_path_buf(), io::Error::from(kind));
    if !vault_root.is_dir() {
        return Err(failed(vault_root, io::ErrorKind::NotFound));
    }
    let below = target_dir
        .strip_prefix(vault_root)
        .map_err(|_| failed(target_dir, io::ErrorKind::InvalidInput))?;
    let mut folder = vault_root.to_path_buf();
    for part in below.components() {
        let Component::Normal(name) = part else {
            return Err(failed(target_dir, io::ErrorKind::InvalidInput));
        };
        folder.push(name);
        match std::fs::create_dir(&folder) {
            Err(err) if err.kind() != io::ErrorKind::AlreadyExists => return Err((folder, err)),
            _ => {}
        }
    }
    Ok(())
}

impl EditorState {
    pub fn new_draft(vault_root: PathBuf, target_dir: PathBuf, display_name: String) -> Self {
        let source = DocumentSource::Draft {
            vault_root,
            target_dir,
            display_name,
            stored: None,
        };
        Self::from_loaded(TextBuffer::load(Vec::new()), source)
    }

    pub fn reopened_draft(
        vault_root: PathBuf,
        target_dir: PathBuf,
        display_name: String,
        stored: StoredDraft,
    ) -> Self {
        let bytes = stored.record.text.clone().into_bytes();
        let source = DocumentSource::Draft {
            vault_root,
            target_dir,
            display_name,
            stored: Some(Box::new(stored)),
        };
        Self::from_loaded(TextBuffer::load(bytes), source)
    }

    pub fn is_draft(&self) -> bool {
        matches!(self.source, DocumentSource::Draft { .. })
    }

    pub fn draft_target_dir(&self) -> Option<&Path> {
        match &self.source {
            DocumentSource::Draft { target_dir, .. } => Some(target_dir.as_path()),
            _ => None,
        }
    }

    pub fn draft_display_name(&self) -> Option<&str> {
        match &self.source {
            DocumentSource::Draft { display_name, .. } => Some(display_name.as_str()),
            _ => None,
        }
    }

    pub fn draft_preview_filename(&self) -> Option<String> {
        let target_dir = self.draft_target_dir()?;
        let path = resolve_draft_save_path(target_dir, &self.text());
        path.file_name()
            .map(|name| name.to_string_lossy().into_owned())
    }

    pub fn link_base_path(&self) -> Option<PathBuf> {
        match &self.source {
            DocumentSource::Scratch => None,
            DocumentSource::Draft {
                target_dir,
                display_name,
                ..
            } => Some(target_dir.join(format!("{display_name}.md"))),
            DocumentSource::File { path, .. } => Some(path.clone()),
        }
    }

    pub fn retarget_draft(&mut self, moved_from: &Path, moved_to: &Path) {
        if let DocumentSource::Draft { target_dir, .. } = &mut self.source
            && let Ok(suffix) = target_dir.strip_prefix(moved_from)
        {
            *target_dir = if suffix.as_os_str().is_empty() {
                moved_to.to_path_buf()
            } else {
                moved_to.join(suffix)
            };
        }
    }

    pub fn keep_draft_for_next_launch(
        &mut self,
        store: Option<&DraftRecoveryStore>,
    ) -> Result<(), String> {
        if !self.is_dirty() {
            return Ok(());
        }
        let text = self.text();
        let (record, already_stored) = match &self.source {
            DocumentSource::Draft {
                vault_root,
                target_dir,
                stored,
                ..
            } => match stored.as_deref() {
                Some(old) => {
                    let mut record = old.record.clone();
                    if !text.trim().is_empty() {
                        record.text = text;
                    }
                    if record.text == old.record.text && old.path.is_file() {
                        return Ok(());
                    }
                    if Path::new(&record.vault_root) == vault_root {
                        record.target_dir = target_dir.to_string_lossy().into_owned();
                    }
                    (record, true)
                }
                None => (DraftRecord::new(vault_root, target_dir, text), false),
            },
            _ => return Ok(()),
        };
        let save_error = if already_stored {
            "the draft was recovered earlier".to_owned()
        } else {
            match self.save() {
                Ok(_) => return Ok(()),
                Err(EditorSaveError::Save(SaveError::Io { source, .. })) => source.to_string(),
                Err(_) => "the save was refused".to_owned(),
            }
        };
        let written = store
            .ok_or_else(|| "no recovery folder is set".to_owned())
            .and_then(|store| store.write(record))
            .map_err(|err| format!("save: {save_error}; recovery: {err}"))?;
        self.forget_stored_draft();
        if let DocumentSource::Draft { stored, .. } = &mut self.source {
            *stored = Some(Box::new(written));
        }
        Ok(())
    }

    pub fn forget_stored_draft(&mut self) {
        if let DocumentSource::Draft { stored, .. } = &mut self.source
            && let Some(old) = stored.take()
        {
            let _ = std::fs::remove_file(old.path);
        }
    }

    pub(super) fn save_draft(&mut self, bytes: &[u8]) -> Result<SaveOutcome, EditorSaveError> {
        let DocumentSource::Draft {
            vault_root,
            target_dir,
            ..
        } = &self.source
        else {
            return Err(EditorSaveError::NoFilePath);
        };
        let target_dir = target_dir.clone();
        if let Err((path, source)) = create_folders_below(vault_root, &target_dir) {
            return Err(self.draft_save_failed(SaveError::Io { path, source }));
        }
        let stem = derive_draft_stem(&self.text());
        let mut attempt = next_draft_attempt(&target_dir, &stem);
        loop {
            let path = target_dir.join(draft_filename_for_attempt(&stem, attempt));
            match disk_guard::save_new(&path, bytes) {
                Ok(outcome) => {
                    if let BufferState::Editable(buf) = &mut self.buffer {
                        buf.mark_saved();
                    }
                    self.canonical_path =
                        Some(std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone()));
                    self.status_message = format!("Saved {}", path.display());
                    self.forget_stored_draft();
                    self.source = DocumentSource::File {
                        path,
                        disk_hash: Some(outcome.disk_hash),
                    };
                    return Ok(outcome);
                }
                Err(SaveError::AlreadyExists { .. }) => attempt += 1,
                Err(err) => return Err(self.draft_save_failed(err)),
            }
        }
    }

    fn draft_save_failed(&mut self, err: SaveError) -> EditorSaveError {
        self.status_message = format!("Save failed: {err}");
        EditorSaveError::Save(err)
    }
}
