use std::path::{Path, PathBuf};

use gpui::{Context, Pixels, Point, Window};

use crate::workspace_view::{ContextMenuAction, ContextMenuItem, WorkspaceView};

use super::SidebarPanel;

impl SidebarPanel {
    pub(crate) fn open_file_context_menu(
        view: &mut WorkspaceView,
        rel_path: PathBuf,
        is_markdown: bool,
        position: Point<Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let parent_folder = rel_path.parent().map(Path::to_path_buf).unwrap_or_default();
        let mut items = vec![ContextMenuItem::Action {
            label: "Open",
            shortcut: None,
            destructive: false,
            action: ContextMenuAction::OpenFile(rel_path.clone(), false),
        }];
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Open in Split",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::OpenFile(rel_path.clone(), true),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(parent_folder.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(parent_folder),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Duplicate",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::DuplicateFile(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
        ]);
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Copy Link",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyLink(rel_path.clone()),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, false),
            },
        ]);
        view.set_context_menu(position, items, window, cx);
    }

    pub(crate) fn open_folder_context_menu(
        view: &mut WorkspaceView,
        rel_path: PathBuf,
        position: Point<Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, true),
            },
        ];
        view.set_context_menu(position, items, window, cx);
    }

    pub(crate) fn open_empty_context_menu(
        view: &mut WorkspaceView,
        position: Point<Pixels>,
        window: &mut Window,
        cx: &mut Context<WorkspaceView>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(PathBuf::new()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(PathBuf::new()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(PathBuf::new()),
            },
        ];
        view.set_context_menu(position, items, window, cx);
    }
}
