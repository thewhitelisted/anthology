use std::ops::Range;

use anthology_text::Edit;
use anthology_vault::agenda_index::Action;
use anthology_vault::dates::format_date;

use gpui::Context;

use super::{EditorView, InlinePopover};
use crate::date_popover::{DatePopoverState, DatePopoverTrigger, sched_token_on_line};
use crate::sched_placement::new_sched_offset;

impl EditorView {
    pub fn open_defer_popover(
        &mut self,
        line_start: usize,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        self.catch_up_with_other_views();
        self.refresh_today();
        let existing = {
            let state = self.note.state();
            state
                .content()
                .and_then(|c| sched_token_on_line(c, state.document(), line_start))
        };
        let date_pop = match existing {
            Some((span, date)) => {
                let token = format!("@sched({})", format_date(date));
                let mut date_pop =
                    DatePopoverState::for_token(span, &token, self.today, Some(date));
                date_pop.input_mut().select_all();
                date_pop
            }
            None => {
                let text = self.note.text().text();
                let offset = new_sched_offset(&text, line_start, self.today, Action::DeferOneDay)?;
                DatePopoverState::for_insert(offset, self.today, None)
            }
        };
        self.inline_popover = Some(InlinePopover::Date(date_pop));
        self.popover_opened_at = self.note.state().edit_stamp();
        cx.notify();
        Ok(())
    }

    pub(super) fn write_date_popover(&mut self, date_pop: &DatePopoverState) -> bool {
        let Some(write) = date_pop.write() else {
            return false;
        };
        let range = self.date_popover_range(date_pop);
        let moved = write.moved_sched.map(|date| {
            let token = format!("@sched({})", format_date(date));
            let state = self.note.state();
            let found = state
                .content()
                .and_then(|c| sched_token_on_line(c, state.document(), range.start))
                .map(|(span, _)| span)
                .filter(|span| span.end <= range.start || span.start >= range.end);
            (found, token)
        });
        let (token, sched_edit) = match moved {
            Some((Some(span), sched)) => (write.token, Some(Edit::new(span, sched))),
            Some((None, sched)) => (format!("{} {sched}", write.token), None),
            None => (write.token, None),
        };
        let (lead, trail) = self.spaces_around(date_pop, &range);
        let mut end = range.start + lead.len() + token.len();
        let token = format!("{lead}{token}{trail}");
        if let Some(edit) = &sched_edit
            && edit.range.end <= range.start
        {
            end = end + edit.text.len() - edit.range.len();
        }
        let mut edits = vec![Edit::new(range, token)];
        edits.extend(sched_edit);
        edits.sort_by_key(|edit| edit.range.start);
        let applied = self.note.state().replace_ranges_with_edits(&edits);
        if let Some(applied) = applied {
            self.note.state().set_caret(end);
            self.vim.mark_insert_session_external_edit();
            self.vim.notify_edited(&applied);
            self.vim.settle_normal_caret(&mut self.note.state());
            self.snippets.on_edited(&applied);
            let head = self.note.state().selection().head;
            self.snippets.on_cursor_moved(head);
        }
        true
    }

    fn spaces_around(
        &self,
        date_pop: &DatePopoverState,
        range: &Range<usize>,
    ) -> (&'static str, &'static str) {
        if !matches!(date_pop.trigger(), DatePopoverTrigger::InsertAt { .. }) {
            return ("", "");
        }
        let text = self.note.text().text();
        let touches = |neighbour: Option<char>| neighbour.is_some_and(|c| !c.is_whitespace());
        let space = |needed: bool| if needed { " " } else { "" };
        (
            space(touches(text[..range.start].chars().next_back())),
            space(touches(text[range.end..].chars().next())),
        )
    }

    pub(super) fn close_outdated_date_popover(&mut self) {
        let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_ref() else {
            return;
        };
        let current = match *date_pop.trigger() {
            DatePopoverTrigger::InlineAt { trigger_start } => {
                let caret = self.note.text().cursor_offset();
                let text = self.note.text().text();
                text.get(trigger_start..caret)
                    .is_some_and(|typed| typed.starts_with('@') && !typed.contains('\n'))
            }
            DatePopoverTrigger::ReplaceToken { .. } | DatePopoverTrigger::InsertAt { .. } => {
                self.popover_opened_at == self.note.state().edit_stamp()
            }
        };
        if !current {
            self.inline_popover = None;
        }
    }

    fn date_popover_range(&self, date_pop: &DatePopoverState) -> Range<usize> {
        match date_pop.trigger() {
            DatePopoverTrigger::InlineAt { trigger_start } => {
                let caret = self.note.text().cursor_offset();
                *trigger_start..caret.max(*trigger_start)
            }
            DatePopoverTrigger::ReplaceToken { range } => range.clone(),
            DatePopoverTrigger::InsertAt { offset } => *offset..*offset,
        }
    }
}
