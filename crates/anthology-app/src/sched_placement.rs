use std::path::Path;

use anthology_vault::agenda_index::{Action, TaskDate, VaultPath};
use anthology_vault::writeback::{Request, Verdict, run, stored_at};
use jiff::civil::Date;

pub(crate) fn new_sched_offset(
    text: &str,
    line_start: usize,
    today: Date,
    action: Action,
) -> Result<usize, String> {
    let bytes = text.as_bytes();
    let request = Request::Act {
        stored: stored_at(bytes, line_start),
        today: TaskDate::new(today).map_err(|err| err.to_string())?,
        action,
    };
    match run(&VaultPath::new(Path::new("")), bytes, &request).verdict {
        Verdict::Written(written) => Ok(written.edit.start),
        Verdict::Refused(refusal) => Err(refusal.to_string()),
        Verdict::Aborted(abort) => Err(abort.to_string()),
    }
}
