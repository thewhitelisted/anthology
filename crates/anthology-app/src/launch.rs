use std::path::{Path, PathBuf};

use crate::editor_state::EditorState;
use crate::vault::{DiskVault, VaultSource, is_text_file, resolve_launch};
use anthology_vault::disk_guard::read_guarded;

pub const APP_NAME: &str = "Anthology";

pub fn file_url_to_path(raw: &str) -> Option<PathBuf> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    let encoded = if let Some(rest) = trimmed.strip_prefix("file://") {
        if let Some(after_host) = rest.strip_prefix("localhost/") {
            format!("/{after_host}")
        } else if rest.starts_with('/') {
            rest.to_owned()
        } else {
            return None;
        }
    } else if trimmed.starts_with('/') {
        return Some(PathBuf::from(trimmed));
    } else {
        return None;
    };
    let bytes = encoded.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3])
            && let Ok(val) = u8::from_str_radix(hex, 16)
        {
            out.push(val);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    let decoded = String::from_utf8(out).ok()?;
    if decoded.is_empty() {
        None
    } else {
        Some(PathBuf::from(decoded))
    }
}

pub struct Startup {
    pub vault: DiskVault,
    pub note: Option<EditorState>,
    pub notice: Option<String>,
}

pub fn window_title(vault_name: Option<&str>) -> String {
    vault_name.unwrap_or(APP_NAME).to_owned()
}

pub fn not_text_notice(name: &str) -> String {
    format!("Can't open {name} because it isn't a text file")
}

pub fn start_from(arg: &Path) -> Result<Startup, String> {
    let launch = resolve_launch(arg).map_err(|err| err.to_string())?;
    let vault = DiskVault::open(&launch.vault).map_err(|err| err.to_string())?;
    let Some(rel) = launch.open else {
        return Ok(Startup {
            vault,
            note: None,
            notice: None,
        });
    };
    let path = vault.root().join(&rel);
    let read =
        read_guarded(&path).map_err(|err| format!("failed to open {}: {err}", path.display()))?;
    if !is_text_file(&read.bytes) {
        return Ok(Startup {
            vault,
            note: None,
            notice: Some(not_text_notice(&rel.to_string_lossy())),
        });
    }
    Ok(Startup {
        vault,
        note: Some(EditorState::from_read(&path, read)),
        notice: None,
    })
}
