use std::ops::Range;
use std::time::{Duration, Instant};

use crate::command_registry::RepeatCompletion;
use crate::editor_state::EditStamp;

pub const COMPLETION_HOLD: Duration = Duration::from_millis(600);
pub const TOAST_DURATION: Duration = Duration::from_millis(2500);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionFeedback {
    started: Instant,
    stamp: EditStamp,
    completions: Vec<RepeatCompletion>,
}

impl CompletionFeedback {
    pub fn start(
        completions: Vec<RepeatCompletion>,
        stamp: Option<EditStamp>,
        now: Instant,
    ) -> Option<Self> {
        let stamp = stamp?;
        (!completions.is_empty()).then_some(Self {
            started: now,
            stamp,
            completions,
        })
    }

    pub fn is_live(&self, stamp: Option<EditStamp>, now: Instant) -> bool {
        stamp == Some(self.stamp) && now < self.deadline()
    }

    pub fn shows_done(
        &self,
        checkbox: &Range<usize>,
        stamp: Option<EditStamp>,
        now: Instant,
    ) -> bool {
        self.is_live(stamp, now) && self.completions.iter().any(|c| &c.checkbox == checkbox)
    }

    pub fn flashes(&self, pill: &Range<usize>, stamp: Option<EditStamp>, now: Instant) -> bool {
        self.is_live(stamp, now)
            && self
                .completions
                .iter()
                .any(|c| c.advanced.iter().any(|a| a == pill))
    }

    pub fn deadline(&self) -> Instant {
        self.started + COMPLETION_HOLD
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Toast {
    text: String,
    restore: String,
    until: Instant,
}

impl Toast {
    pub fn show(text: String, restore: String, now: Instant) -> Self {
        Self {
            text,
            restore,
            until: now + TOAST_DURATION,
        }
    }

    pub fn after_completion(
        shown: Option<Self>,
        text: String,
        previous: String,
        now: Instant,
    ) -> Option<Self> {
        match shown {
            Some(toast) if toast.text == previous => Some(Self::show(text, toast.restore, now)),
            _ if text != previous => Some(Self::show(text, previous, now)),
            shown => shown,
        }
    }

    pub fn take_expired_restore(
        slot: &mut Option<Self>,
        current: &str,
        now: Instant,
    ) -> Option<String> {
        let toast = slot.take_if(|toast| toast.is_expired(now))?;
        toast.restore_message(current).map(str::to_owned)
    }

    pub fn deadline(&self) -> Instant {
        self.until
    }

    pub fn is_expired(&self, now: Instant) -> bool {
        now >= self.until
    }

    pub fn restore_message(&self, current: &str) -> Option<&str> {
        (current == self.text).then_some(self.restore.as_str())
    }
}
