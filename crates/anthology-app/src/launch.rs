use std::path::Path;

use crate::editor_state::EditorState;
use crate::vault::{DiskVault, VaultSource, is_text_file, resolve_launch};
use anthology_vault::disk_guard::read_guarded;

pub const APP_NAME: &str = "Anthology";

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
