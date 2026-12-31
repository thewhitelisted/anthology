use anthology_text::{Loaded, Selection, SelectionKind, TextBuffer};
use anthology_vim::{
    CommandName, Input, Key, KeyCode, KeyMapping, MapMode, MapTarget, Mode, Modifiers, VimConfig,
    parse_key_sequence,
};

use crate::editor_state::EditorState;

pub(super) enum OverSelection {
    Delete,
    ThenEngine(Input),
}

pub(super) fn over_selection(input: &Input, mode: Mode) -> Option<OverSelection> {
    if !matches!(mode, Mode::Insert | Mode::Replace) {
        return None;
    }
    let typed = match input {
        Input::Text(text) if text.is_empty() => return Some(OverSelection::Delete),
        Input::Text(text) => text.clone(),
        Input::Key(key) if !key.modifiers().ctrl && !key.modifiers().alt => match key.code() {
            KeyCode::Backspace | KeyCode::Delete => return Some(OverSelection::Delete),
            KeyCode::Enter => {
                let enter = Key::new(KeyCode::Enter, Modifiers::NONE)
                    .expect("an unmodified Enter is a valid key");
                return Some(OverSelection::ThenEngine(Input::Key(enter)));
            }
            KeyCode::Tab if mode == Mode::Insert => {
                let tab = Key::new(KeyCode::Tab, Modifiers::NONE)
                    .expect("an unmodified Tab is a valid key");
                return Some(OverSelection::ThenEngine(Input::Key(tab)));
            }
            KeyCode::Tab => "\t".to_owned(),
            KeyCode::Char(c) => c.to_string(),
            _ => return None,
        },
        _ => return None,
    };
    Some(OverSelection::ThenEngine(Input::Text(typed)))
}

pub(super) fn empty_buffer() -> TextBuffer {
    match TextBuffer::load(Vec::new()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => unreachable!(),
    }
}

pub(super) fn apply_default_bindings(config: &mut VimConfig) {
    let leader = config.leader;
    let defaults = [
        ("<leader>tt", "task.toggle"),
        ("<leader>tc", "task.cancel"),
        ("<leader>tl", "task.toggle_line"),
        ("<leader>tb", "task.toggle_bullet"),
        ("<leader>tD", "task.date_popover"),
        ("<leader>ll", "link.insert"),
        ("<leader>r", "file.rename"),
        ("<leader>u", "view.source_mode"),
        ("gl", "link.insert"),
    ];
    for mode in [MapMode::Normal, MapMode::Visual] {
        let list = config.maps.entry(mode).or_default();
        for (lhs_str, cmd_str) in defaults {
            if let (Ok(lhs), Ok(cmd)) = (
                parse_key_sequence(lhs_str, leader),
                CommandName::new(cmd_str),
            ) && !list.iter().any(|m| m.lhs == lhs)
            {
                list.push(KeyMapping {
                    lhs,
                    rhs: MapTarget::Command(cmd),
                });
            }
        }
    }
}

pub fn selection_ranges_for_paint(state: &EditorState) -> Vec<std::ops::Range<usize>> {
    let sel = state.selection();
    if let Some(content) = state.content()
        && let Ok(ranges) = sel.ranges(content)
    {
        if sel.kind != SelectionKind::Exclusive {
            return ranges;
        }
        return ranges.into_iter().filter(|r| !r.is_empty()).collect();
    }
    let single = state.selected_range();
    if single.is_empty() {
        Vec::new()
    } else {
        vec![single]
    }
}

pub fn selection_caret_only(offset: usize) -> Selection {
    Selection::caret(offset)
}
