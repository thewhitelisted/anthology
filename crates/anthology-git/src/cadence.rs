pub const SNAPSHOT_INTERVAL_MS: u64 = 5 * 60 * 1000;
const MILLIS_PER_SEC: i64 = 1000;

pub fn millis_from_secs(secs: i64) -> u64 {
    u64::try_from(secs.saturating_mul(MILLIS_PER_SEC)).unwrap_or(0)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Cause {
    Idle,
    Blur,
    TabSwitch,
    Quit,
    WindowClose,
    BeforeRestore,
    BeforeReplace,
    Manual,
}

impl Cause {
    pub fn is_forced(self) -> bool {
        match self {
            Self::Idle | Self::Blur | Self::TabSwitch => false,
            Self::Quit
            | Self::WindowClose
            | Self::BeforeRestore
            | Self::BeforeReplace
            | Self::Manual => true,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AttemptOutcome {
    TreeChanged,
    TreeSame,
    Failed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CadenceEvent {
    Edit,
    Trigger(Cause),
    Tick,
    Finished(AttemptOutcome),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    Changes,
    RestorePoint,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Decision {
    pub began: Option<Purpose>,
    pub recorded: Option<Purpose>,
    pub may_restore: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Flight {
    purpose: Purpose,
    dirty: bool,
    age: u64,
    waited: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cadence {
    interval: u64,
    dirty: bool,
    wanted: bool,
    owed: bool,
    owed_restore: bool,
    waited: u64,
    age: u64,
    seen: u64,
    flight: Option<Flight>,
}

impl Cadence {
    pub fn start(interval_ms: u64, now_ms: u64, last_version_ms: Option<u64>) -> Self {
        Self {
            interval: interval_ms,
            dirty: false,
            wanted: false,
            owed: false,
            owed_restore: false,
            waited: last_version_ms.map_or(interval_ms, |last| now_ms.saturating_sub(last)),
            age: 0,
            seen: now_ms,
            flight: None,
        }
    }

    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    pub fn is_in_flight(&self) -> bool {
        self.flight.is_some()
    }

    pub fn step(&mut self, event: CadenceEvent, now_ms: u64) -> Decision {
        self.advance(now_ms);
        let mut decision = Decision::default();
        let begun = match event {
            CadenceEvent::Edit => {
                self.dirty = true;
                None
            }
            CadenceEvent::Trigger(cause) => self.trigger(cause),
            CadenceEvent::Tick => {
                (self.flight.is_none() && self.is_needed()).then_some(Purpose::Changes)
            }
            CadenceEvent::Finished(outcome) => {
                if let Some(flight) = self.flight.take() {
                    decision.recorded = self.settle(flight, outcome);
                    decision.may_restore = decision.recorded == Some(Purpose::RestorePoint);
                }
                let owed = std::mem::take(&mut self.owed);
                if std::mem::take(&mut self.owed_restore) {
                    Some(Purpose::RestorePoint)
                } else if (owed && self.dirty) || self.is_needed() {
                    Some(Purpose::Changes)
                } else {
                    None
                }
            }
        };
        if let Some(purpose) = begun {
            self.launch(purpose);
        }
        decision.began = begun;
        decision
    }

    pub fn wake_after(&self) -> Option<u64> {
        if !self.dirty || self.flight.is_some() {
            return None;
        }
        let until_ripe = self.interval.saturating_sub(self.waited);
        Some(if self.wanted {
            until_ripe
        } else {
            until_ripe.max(self.interval.saturating_sub(self.age))
        })
    }

    fn advance(&mut self, now_ms: u64) {
        let elapsed = now_ms.saturating_sub(self.seen);
        self.waited = self.waited.saturating_add(elapsed);
        self.age = if self.dirty {
            self.age.saturating_add(elapsed)
        } else {
            0
        };
        self.seen = now_ms;
    }

    fn trigger(&mut self, cause: Cause) -> Option<Purpose> {
        if !cause.is_forced() {
            self.wanted |= self.dirty;
        } else if self.flight.is_some() {
            self.owed = true;
            self.owed_restore |= cause == Cause::BeforeRestore;
        }
        if self.flight.is_some() {
            None
        } else if cause == Cause::BeforeRestore {
            Some(Purpose::RestorePoint)
        } else {
            (self.dirty && (cause.is_forced() || self.is_ripe())).then_some(Purpose::Changes)
        }
    }

    fn settle(&mut self, flight: Flight, outcome: AttemptOutcome) -> Option<Purpose> {
        match (outcome, flight.purpose) {
            (AttemptOutcome::TreeChanged, purpose)
            | (AttemptOutcome::TreeSame, purpose @ Purpose::RestorePoint) => Some(purpose),
            (AttemptOutcome::TreeSame, Purpose::Changes) => {
                self.waited = self.waited.saturating_add(flight.waited);
                None
            }
            (AttemptOutcome::Failed, _) => {
                if flight.dirty {
                    self.dirty = true;
                    self.age = flight.age.saturating_add(self.waited);
                }
                None
            }
        }
    }

    fn is_ripe(&self) -> bool {
        self.interval <= self.waited
    }

    fn is_needed(&self) -> bool {
        self.dirty && self.is_ripe() && (self.wanted || self.interval <= self.age)
    }

    fn launch(&mut self, purpose: Purpose) {
        self.flight = Some(Flight {
            purpose,
            dirty: self.dirty,
            age: self.age,
            waited: self.waited,
        });
        self.dirty = false;
        self.wanted = false;
        self.waited = 0;
        self.age = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MINUTE: u64 = 60_000;

    fn began(cadence: &mut Cadence, event: CadenceEvent, now: u64) -> bool {
        cadence.step(event, now).began.is_some()
    }

    #[test]
    fn a_version_needs_exactly_five_minutes_since_the_last_one() {
        assert_eq!(SNAPSHOT_INTERVAL_MS, 300_000);
        let last = millis_from_secs(1_750_000_000);
        for (now, due) in [(last + 299_999, false), (last + 300_000, true)] {
            let mut cadence = Cadence::start(SNAPSHOT_INTERVAL_MS, now, Some(last));
            assert!(!began(&mut cadence, CadenceEvent::Edit, now));
            assert_eq!(
                began(&mut cadence, CadenceEvent::Trigger(Cause::Blur), now),
                due
            );
        }
    }

    #[test]
    fn seconds_before_the_epoch_count_as_the_epoch() {
        assert_eq!(millis_from_secs(7), 7_000);
        assert_eq!(millis_from_secs(-7), 0);
        assert_eq!(millis_from_secs(i64::MAX), i64::MAX as u64);
    }

    #[test]
    fn non_stop_edits_give_one_version_per_five_minutes() {
        let mut cadence = Cadence::start(SNAPSHOT_INTERVAL_MS, 0, Some(0));
        let mut versions = Vec::new();
        for now in (0..=31 * MINUTE).step_by(1_000) {
            cadence.step(CadenceEvent::Edit, now);
            if began(&mut cadence, CadenceEvent::Tick, now) {
                versions.push(now / MINUTE);
                cadence.step(CadenceEvent::Finished(AttemptOutcome::TreeChanged), now);
            }
        }
        assert_eq!(versions, [5, 10, 15, 20, 25, 30]);
    }
}
