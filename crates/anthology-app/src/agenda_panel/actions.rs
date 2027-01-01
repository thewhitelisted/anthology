use std::fs;
use std::path::Path;

use anthology_vault::agenda_index::{Action as AgendaAction, TaskDate, VaultPath};
use anthology_vault::disk_guard::read_guarded;
use anthology_vault::writeback::{
    Request as WriteBackRequest, Verdict, apply_to_disk, body_of, run as run_writeback, stored_at,
};
use gpui::Context;

use super::AgendaPanel;
use crate::workspace_view::WorkspaceView;

impl AgendaPanel {
    pub(crate) fn apply_action(
        view: &mut WorkspaceView,
        rel_path: &Path,
        byte_offset: usize,
        action: AgendaAction,
        cx: &mut Context<WorkspaceView>,
    ) -> bool {
        let Some(vault_root) = view.vault().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let full_path = vault_root.join(rel_path);
        let canonical = fs::canonicalize(&full_path).unwrap_or(full_path.clone());
        let today = view.current_today();
        view.registry.set_today(today);
        let Ok(task_date) = TaskDate::new(today) else {
            return false;
        };
        let vault_path = VaultPath::new(rel_path);

        let mut agenda_refreshed = false;
        let updated_text = if let Some((pane, index)) = view.find_tab_by_path(&canonical, cx) {
            let editor = view.workspace.panes()[pane].tabs()[index].editor.clone();
            match action {
                AgendaAction::Done => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.toggle_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        let text = editor.read(cx).note().text().text();
                        show_refusal(view, &text, byte_offset, task_date, action, cx);
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                AgendaAction::Cancel => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.cancel_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        let text = editor.read(cx).note().text().text();
                        show_refusal(view, &text, byte_offset, task_date, action, cx);
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                other => {
                    let current_text = editor.read(cx).note().text().text();
                    let bytes = current_text.as_bytes();
                    let stored = stored_at(bytes, byte_offset);
                    let request = WriteBackRequest::Act {
                        stored,
                        today: task_date,
                        action: other,
                    };
                    let outcome = run_writeback(&vault_path, bytes, &request);
                    match outcome.verdict {
                        Verdict::Written(_) => {
                            let Ok(next_text) = std::str::from_utf8(body_of(&outcome.file)) else {
                                return false;
                            };
                            let replaced = editor.update(cx, |editor, cx| {
                                editor.replace_buffer_text_preserving_save(next_text, cx)
                            });
                            if !replaced {
                                return false;
                            }
                            Some(next_text.to_owned())
                        }
                        Verdict::Refused(refusal) => {
                            view.set_immediate_error_toast(refusal.to_string(), cx);
                            None
                        }
                        Verdict::Aborted(abort) => {
                            view.set_immediate_error_toast(abort.to_string(), cx);
                            None
                        }
                    }
                }
            }
        } else {
            let indexed_bytes = match view.agenda.indexed_bytes(rel_path) {
                Some(bytes) => bytes,
                None => match read_guarded(&canonical) {
                    Ok(guarded) => guarded.bytes,
                    Err(err) => {
                        view.set_immediate_error_toast(err.to_string(), cx);
                        return false;
                    }
                },
            };
            let stored = stored_at(&indexed_bytes, byte_offset);
            let request = WriteBackRequest::Act {
                stored,
                today: task_date,
                action,
            };
            let disk = match apply_to_disk(&canonical, &vault_path, &request) {
                Ok(disk) => disk,
                Err(err) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(err.to_string(), cx);
                    return false;
                }
            };
            match disk.outcome.verdict {
                Verdict::Written(_) => {
                    let body = std::str::from_utf8(body_of(&disk.outcome.file))
                        .ok()
                        .map(str::to_owned);
                    if let (Some(agenda), Some(text)) =
                        (view.agenda.state.as_mut(), body.as_deref())
                    {
                        agenda.refresh_file_from_bytes(rel_path, disk.outcome.file.clone(), text);
                        agenda_refreshed = true;
                    }
                    body
                }
                Verdict::Refused(refusal) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(refusal.to_string(), cx);
                    None
                }
                Verdict::Aborted(abort) => {
                    view.agenda.refresh_file_from_disk(&vault_root, rel_path);
                    view.set_immediate_error_toast(abort.to_string(), cx);
                    None
                }
            }
        };

        if let Some(body) = updated_text {
            view.update_indexes_after_text_write(rel_path, &body, agenda_refreshed, cx);
            cx.notify();
            true
        } else {
            false
        }
    }
}

fn show_refusal(
    view: &mut WorkspaceView,
    text: &str,
    byte_offset: usize,
    today: TaskDate,
    action: AgendaAction,
    cx: &mut Context<WorkspaceView>,
) {
    let bytes = text.as_bytes();
    let request = WriteBackRequest::Act {
        stored: stored_at(bytes, byte_offset),
        today,
        action,
    };
    let reason = match run_writeback(&VaultPath::new(Path::new("")), bytes, &request).verdict {
        Verdict::Refused(refusal) => refusal.to_string(),
        Verdict::Aborted(abort) => abort.to_string(),
        Verdict::Written(_) => return,
    };
    view.set_immediate_error_toast(reason, cx);
}
