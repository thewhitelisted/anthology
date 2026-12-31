use std::path::{Path, PathBuf};

use anthology_text::TextBuffer;
use anthology_vault::disk_guard::{self, SaveError, SaveOutcome};
use anthology_vault::links::Volume;

use super::{BufferState, DocumentSource, EditorSaveError, EditorState};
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

fn sanitize_draft_stem(raw: &str) -> String {
    let filtered: String = raw
        .chars()
        .filter(|&c| {
            !matches!(c, '/' | '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|') && !c.is_control()
        })
        .collect();
    let collapsed = filtered.split_whitespace().collect::<Vec<_>>().join(" ");
    let stem = sanitize_note_stem(&collapsed, 0);
    let cap = stem
        .char_indices()
        .nth(DRAFT_MAX_STEM_CHARS)
        .map_or(stem.len(), |(at, _)| at);
    truncate_grapheme_safe(&stem, cap)
        .trim_end_matches(['.', ' '])
        .to_owned()
}

pub fn derive_draft_stem(text: &str) -> String {
    if text.trim().is_empty() {
        return "Untitled".to_owned();
    }
    let body = skip_leading_frontmatter(text);
    for line in body.lines() {
        if let Some(heading) = extract_atx_heading(line) {
            return sanitize_draft_stem(heading);
        }
    }
    for line in body.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            return sanitize_draft_stem(trimmed);
        }
    }
    "Untitled".to_owned()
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

impl EditorState {
    pub fn new_draft(target_dir: PathBuf, display_name: String) -> Self {
        let source = DocumentSource::Draft {
            target_dir,
            display_name,
        };
        Self::from_loaded(TextBuffer::load(Vec::new()), source)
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

    pub(super) fn save_draft(
        &mut self,
        target_dir: PathBuf,
        bytes: &[u8],
    ) -> Result<SaveOutcome, EditorSaveError> {
        if let Err(source) = std::fs::create_dir_all(&target_dir) {
            return Err(self.draft_save_failed(SaveError::Io {
                path: target_dir,
                source,
            }));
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
