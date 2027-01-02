use std::ops::Range;

use anthology_text::Edit;
use anthology_vault::agenda_index::Action;
use anthology_vault::writeback::line_start;

use gpui::Context;
use jiff::civil::Date;

use super::{EditorView, InlinePopover};
use crate::date_popover::{
    DatePopoverState, DatePopoverTrigger, is_task_line_at, sched_token, sched_token_on_line,
};
use crate::sched_placement::{act_on_line, defer_to, without_token};

impl EditorView {
    pub fn open_date_popover(&mut self, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.refresh_today();
        let caret = self.note.state().selection().head;
        let task_line = {
            let state = self.note.state();
            state
                .content()
                .filter(|content| is_task_line_at(content, state.document(), caret))
                .and_then(|content| {
                    let (line, _) = content.line_column(caret).ok()?;
                    Some(content.line_content_range(line).ok()?.start)
                })
        };
        let opened = match task_line {
            Some(line_start) => self.task_date_popover(line_start),
            None => {
                let text = self.note.text().text();
                let word_end = text[caret..]
                    .find(char::is_whitespace)
                    .map_or(text.len(), |len| caret + len);
                Ok(DatePopoverState::for_insert(word_end, self.today, None))
            }
        };
        match opened {
            Ok(date_pop) => self.show_date_popover(date_pop),
            Err(reason) => self.note.state().set_status_message(reason),
        }
        cx.notify();
    }

    pub fn open_defer_popover(
        &mut self,
        line_start: usize,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        self.catch_up_with_other_views();
        self.refresh_today();
        let date_pop = self.task_date_popover(line_start)?.keeping_due();
        self.show_date_popover(date_pop);
        cx.notify();
        Ok(())
    }

    fn task_date_popover(&mut self, line_start: usize) -> Result<DatePopoverState, String> {
        if let Some((span, date)) = self.counted_sched(line_start) {
            let token = sched_token(date);
            let mut date_pop = DatePopoverState::for_token(span, &token, self.today, Some(date));
            date_pop.input_mut().select_all();
            return Ok(date_pop);
        }
        let text = self.note.text().text();
        let edit = act_on_line(&text, line_start, self.today, Action::DeferOneDay)?;
        Ok(DatePopoverState::for_insert(
            edit.range.start,
            self.today,
            None,
        ))
    }

    fn show_date_popover(&mut self, date_pop: DatePopoverState) {
        self.inline_popover = Some(InlinePopover::Date(date_pop));
        self.popover_opened_at = self.note.state().edit_stamp();
    }

    fn counted_sched(&mut self, offset: usize) -> Option<(Range<usize>, Date)> {
        let state = self.note.state();
        sched_token_on_line(state.content()?, state.document(), offset)
    }

    pub(super) fn write_date_popover(&mut self, date_pop: &DatePopoverState) -> bool {
        let Some(write) = date_pop.write() else {
            return false;
        };
        let range = self.date_popover_range(date_pop);
        let counted = self.counted_sched(range.start).map(|(span, _)| span);
        if let Some(date) = date_pop.sched_written()
            && counted.as_ref().is_some_and(|span| *span != range)
        {
            return match self.move_sched(range, date) {
                Ok(()) => true,
                Err(reason) => {
                    self.note.state().set_status_message(reason);
                    false
                }
            };
        }
        let lead = match date_pop.trigger() {
            DatePopoverTrigger::InsertAt { .. } if self.touches_text_before(range.start) => " ",
            _ => "",
        };
        let token = format!("{lead}{}", write.token);
        let end = range.start + token.len();
        let mut edits = vec![Edit::new(range, token)];
        edits.extend(
            write
                .moved_sched
                .zip(counted)
                .map(|(date, span)| Edit::new(span, sched_token(date))),
        );
        self.apply_date_edits(edits, end);
        true
    }

    fn move_sched(&mut self, typed: Range<usize>, date: Date) -> Result<(), String> {
        let text = self.note.text().text();
        let cut = without_token(&text, typed);
        let line = line_start(text.as_bytes(), cut.range.start);
        let mut rest = text;
        rest.replace_range(cut.range.clone(), "");
        let mut moved = defer_to(&rest, line, self.today, date)?;
        if moved.range.start >= cut.range.start {
            moved.range.start += cut.range.len();
            moved.range.end += cut.range.len();
        }
        let caret = cut.range.start;
        self.apply_date_edits(vec![cut, moved], caret);
        Ok(())
    }

    pub(super) fn backspace_removes_date_token(&mut self) -> bool {
        self.close_outdated_date_popover();
        let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_ref() else {
            return false;
        };
        if !date_pop.removes_token() {
            return false;
        }
        let token = self.date_popover_range(date_pop);
        let cut = without_token(&self.note.text().text(), token);
        let caret = cut.range.start;
        self.inline_popover = None;
        self.apply_date_edits(vec![cut], caret);
        true
    }

    fn apply_date_edits(&mut self, mut edits: Vec<Edit>, caret: usize) {
        edits.sort_by_key(|edit| edit.range.start);
        let applied = self.note.state().replace_ranges_with_edits(&edits);
        if let Some(applied) = applied {
            self.note.state().set_caret(caret);
            self.vim.mark_insert_session_external_edit();
            self.vim.notify_edited(&applied);
            self.vim.settle_normal_caret(&mut self.note.state());
            self.snippets.on_edited(&applied);
            let head = self.note.state().selection().head;
            self.snippets.on_cursor_moved(head);
        }
    }

    fn touches_text_before(&self, offset: usize) -> bool {
        let text = self.note.text().text();
        text[..offset]
            .chars()
            .next_back()
            .is_some_and(|c| !c.is_whitespace())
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
