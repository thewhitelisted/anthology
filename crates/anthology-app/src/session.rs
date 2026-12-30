use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::editor_state::EditorState;
use crate::vault::is_listed;

pub const SESSION_VERSION: u32 = 1;
pub const SESSION_FILE_NAME: &str = "session.json";
pub const WINDOW_MIN_W: u32 = 640;
pub const WINDOW_MIN_H: u32 = 420;
pub const WINDOW_DEFAULT_W: u32 = 1100;
pub const WINDOW_DEFAULT_H: u32 = 720;
pub const WINDOW_MAX_DIM: u32 = 16384;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionWindowBounds {
    pub x: i32,
    pub y: i32,
    pub width: u32,
    pub height: u32,
}

impl SessionWindowBounds {
    pub fn validated(self) -> Option<Self> {
        if self.width == 0 || self.height == 0 {
            return None;
        }
        if !(-10_000..=20_000).contains(&self.x) || !(-10_000..=20_000).contains(&self.y) {
            return None;
        }
        Some(Self {
            x: self.x,
            y: self.y,
            width: self.width.clamp(WINDOW_MIN_W, WINDOW_MAX_DIM),
            height: self.height.clamp(WINDOW_MIN_H, WINDOW_MAX_DIM),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionTab {
    pub path: String,
    pub cursor_offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionPane {
    pub active_tab: usize,
    pub tabs: Vec<SessionTab>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Session {
    pub version: u32,
    pub focused_pane: usize,
    pub panes: Vec<SessionPane>,
    #[serde(default)]
    pub sidebar_open: bool,
    #[serde(default)]
    pub sidebar_width: Option<u32>,
    #[serde(default)]
    pub window_bounds: Option<SessionWindowBounds>,
}

impl Default for Session {
    fn default() -> Self {
        Self::empty()
    }
}

impl Session {
    pub fn empty() -> Self {
        Self {
            version: SESSION_VERSION,
            focused_pane: 0,
            panes: Vec::new(),
            sidebar_open: false,
            sidebar_width: None,
            window_bounds: None,
        }
    }

    pub fn load(path: &Path) -> Option<Self> {
        let bytes = fs::read(path).ok()?;
        let session: Self = serde_json::from_slice(&bytes).ok()?;
        if session.version != SESSION_VERSION {
            return None;
        }
        Some(session)
    }

    pub fn save(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let json = serde_json::to_vec_pretty(self)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
        let mut tmp_name = path
            .file_name()
            .map(|name| name.to_os_string())
            .unwrap_or_else(|| SESSION_FILE_NAME.into());
        tmp_name.push(".tmp");
        let tmp_path = path.with_file_name(tmp_name);
        fs::write(&tmp_path, json)?;
        fs::rename(&tmp_path, path)
    }
}

pub fn relative_session_path(vault_root: &Path, file_path: &Path) -> Option<String> {
    let rel = file_path.strip_prefix(vault_root).ok()?;
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    if rel_str.is_empty() {
        None
    } else {
        Some(rel_str)
    }
}

pub struct RestoredTab {
    pub canonical_path: PathBuf,
    pub state: EditorState,
    pub cursor_offset: usize,
}

pub struct RestoredPane {
    pub active_tab: usize,
    pub tabs: Vec<RestoredTab>,
}

pub struct RestoredSession {
    pub focused_pane: usize,
    pub panes: Vec<RestoredPane>,
    pub skipped: usize,
}

pub fn resolve_session(session: &Session, vault_root: &Path) -> RestoredSession {
    let mut panes = Vec::new();
    let mut skipped = 0usize;
    let mut focused_pane = 0usize;

    for (pane_idx, pane) in session.panes.iter().enumerate() {
        let mut tabs = Vec::new();
        let mut active_tab = 0usize;
        let mut found_active = false;

        for (tab_idx, tab) in pane.tabs.iter().enumerate() {
            let rel = Path::new(&tab.path);
            if !is_listed(rel, false) {
                skipped += 1;
                continue;
            }
            let candidate = vault_root.join(rel);
            let Ok(meta) = fs::symlink_metadata(&candidate) else {
                skipped += 1;
                continue;
            };
            if meta.file_type().is_symlink() || !meta.is_file() {
                skipped += 1;
                continue;
            }
            let Ok(canonical_path) = fs::canonicalize(&candidate) else {
                skipped += 1;
                continue;
            };
            if !canonical_path.starts_with(vault_root) {
                skipped += 1;
                continue;
            }
            let Ok(mut state) = EditorState::open_file(&canonical_path) else {
                skipped += 1;
                continue;
            };
            state.set_caret(tab.cursor_offset);
            let restored_offset = state.selection().head;
            if !found_active && tab_idx >= pane.active_tab {
                active_tab = tabs.len();
                found_active = true;
            }
            tabs.push(RestoredTab {
                canonical_path,
                state,
                cursor_offset: restored_offset,
            });
        }

        if tabs.is_empty() {
            continue;
        }
        if !found_active {
            active_tab = tabs.len().saturating_sub(1);
        }
        if pane_idx == session.focused_pane {
            focused_pane = panes.len();
        }
        panes.push(RestoredPane { active_tab, tabs });
    }

    if focused_pane >= panes.len() {
        focused_pane = panes.len().saturating_sub(1);
    }

    RestoredSession {
        focused_pane,
        panes,
        skipped,
    }
}
