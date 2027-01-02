use anthology_vault::registry::Dirs;
use gpui::{Context, Window};

use super::WorkspaceView;
use crate::draft_recovery::DraftRecoveryStore;
use crate::vault_picker::VaultPaths;

impl WorkspaceView {
    pub fn open_vault_state(
        &mut self,
        paths: VaultPaths,
        reopen_session: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if reopen_session {
            self.restore_session_file(&paths.session_path, window, cx);
            self.open_first_vault_note_if_empty(window, cx);
        }
        self.set_session_path(paths.session_path.clone());
        let _ = self.init_vault_snapshots(&paths, window, cx);
    }

    pub fn reopen_drafts_kept_in(
        &mut self,
        dirs: Option<Dirs>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(dirs) = dirs {
            self.enable_draft_recovery(DraftRecoveryStore::for_dirs(&dirs), window, cx);
        }
    }
}
