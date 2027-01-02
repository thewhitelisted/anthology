use std::cell::{Ref, RefCell, RefMut};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use anthology_parse::Document;
use anthology_text::Content;
use anthology_vault::disk_guard::DiskHash;

use crate::editor_state::{BufferChange, EditStamp, EditorState, ViewPosition};
use crate::workspace::TabState;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ViewId(u64);

#[derive(Debug)]
struct Parked {
    position: ViewPosition,
    unseen: Vec<BufferChange>,
}

#[derive(Debug)]
struct NoteViews {
    state: EditorState,
    next_id: u64,
    active: Option<ViewId>,
    parked: BTreeMap<ViewId, Parked>,
    unseen_by_vim: BTreeMap<ViewId, Vec<BufferChange>>,
}

const ATTACHED: &str = "a NoteView keeps its id attached to the note until it drops";

impl NoteViews {
    fn attach(&mut self, position: ViewPosition) -> ViewId {
        let id = ViewId(self.next_id);
        self.next_id += 1;
        self.parked.insert(
            id,
            Parked {
                position,
                unseen: Vec::new(),
            },
        );
        self.unseen_by_vim.insert(id, Vec::new());
        id
    }

    fn record_changes(&mut self) {
        let changes = self.state.take_changes();
        if changes.is_empty() {
            return;
        }
        for parked in self.parked.values_mut() {
            parked.unseen.extend(changes.iter().cloned());
        }
        for (id, unseen) in &mut self.unseen_by_vim {
            if Some(*id) != self.active {
                unseen.extend(changes.iter().cloned());
            }
        }
    }

    fn activate(&mut self, id: ViewId) -> &mut EditorState {
        self.record_changes();
        if self.active != Some(id) {
            let parked = self.parked.remove(&id).expect(ATTACHED);
            let mut position = self.state.carry_position(parked.position, &parked.unseen);
            self.state.swap_position(&mut position);
            if let Some(previous) = self.active {
                self.parked.insert(
                    previous,
                    Parked {
                        position,
                        unseen: Vec::new(),
                    },
                );
            }
            self.active = Some(id);
        }
        &mut self.state
    }

    fn detach(&mut self, id: ViewId) {
        self.record_changes();
        self.unseen_by_vim.remove(&id);
        if self.active == Some(id) {
            self.active = None;
        } else {
            self.parked.remove(&id);
        }
    }
}

#[derive(Debug)]
pub struct NoteView {
    note: Rc<RefCell<NoteViews>>,
    id: ViewId,
}

impl NoteView {
    pub fn open(state: EditorState) -> Self {
        let id = ViewId(0);
        let mut unseen_by_vim = BTreeMap::new();
        unseen_by_vim.insert(id, Vec::new());
        Self {
            note: Rc::new(RefCell::new(NoteViews {
                state,
                next_id: 1,
                active: Some(id),
                parked: BTreeMap::new(),
                unseen_by_vim,
            })),
            id,
        }
    }

    pub fn another_view(&self) -> Self {
        let mut note = self.note.borrow_mut();
        let position = note.activate(self.id).position();
        let id = note.attach(position);
        Self {
            note: Rc::clone(&self.note),
            id,
        }
    }

    pub fn state(&mut self) -> RefMut<'_, EditorState> {
        let id = self.id;
        RefMut::map(self.note.borrow_mut(), |note| note.activate(id))
    }

    pub fn text(&self) -> NoteText<'_> {
        NoteText(self.note.borrow())
    }

    pub fn take_unseen_changes(&self) -> Vec<BufferChange> {
        let mut note = self.note.borrow_mut();
        note.record_changes();
        note.unseen_by_vim
            .get_mut(&self.id)
            .map(std::mem::take)
            .unwrap_or_default()
    }

    pub fn shows_same_note(&self, other: &NoteView) -> bool {
        Rc::ptr_eq(&self.note, &other.note)
    }

    pub fn view_count(&self) -> usize {
        self.note.borrow().unseen_by_vim.len()
    }
}

impl Drop for NoteView {
    fn drop(&mut self) {
        self.note.borrow_mut().detach(self.id);
    }
}

pub struct NoteText<'a>(Ref<'a, NoteViews>);

impl NoteText<'_> {
    pub fn text(&self) -> String {
        self.0.state.text()
    }

    pub fn content(&self) -> Option<&Content> {
        self.0.state.content()
    }

    pub fn document(&self) -> &Document {
        self.0.state.document()
    }

    pub fn file_path(&self) -> Option<&Path> {
        self.0.state.file_path()
    }

    pub fn is_draft(&self) -> bool {
        self.0.state.is_draft()
    }

    pub fn draft_target_dir(&self) -> Option<&Path> {
        self.0.state.draft_target_dir()
    }

    pub fn draft_display_name(&self) -> Option<&str> {
        self.0.state.draft_display_name()
    }

    pub fn draft_preview_filename(&self) -> Option<String> {
        self.0.state.draft_preview_filename()
    }

    pub fn link_base_path(&self) -> Option<PathBuf> {
        self.0.state.link_base_path()
    }

    pub fn canonical_path(&self) -> Option<&Path> {
        self.0.state.canonical_path()
    }

    pub fn disk_hash(&self) -> Option<DiskHash> {
        self.0.state.disk_hash()
    }

    pub fn is_dirty(&self) -> bool {
        self.0.state.is_dirty()
    }

    pub fn is_held(&self) -> bool {
        self.0.state.is_held()
    }

    pub fn close_state(&self) -> TabState {
        self.0.state.close_state()
    }

    pub fn edit_stamp(&self) -> Option<EditStamp> {
        self.0.state.edit_stamp()
    }

    pub fn status_message(&self) -> &str {
        self.0.state.status_message()
    }

    pub fn cursor_offset(&self) -> usize {
        self.0.state.selection().head
    }

    pub fn scroll_y(&self) -> f32 {
        self.0.state.scroll_y()
    }

    pub fn is_non_utf8(&self) -> bool {
        self.0.state.is_non_utf8()
    }

    pub fn is_deleted_on_disk(&self) -> bool {
        self.0.state.is_deleted_on_disk()
    }

    pub fn has_conflict(&self) -> bool {
        self.0.state.conflict().is_some()
    }

    pub fn conflict_diff(&self) -> Option<crate::integrity::ConflictDiff> {
        self.0.state.conflict_diff()
    }

    pub fn non_utf8_invalid_count(&self) -> Option<usize> {
        self.0.state.non_utf8_view().map(|v| v.invalid_count)
    }

    pub fn download_state(&self) -> Option<&crate::integrity::DownloadState> {
        self.0.state.download_state()
    }
}
