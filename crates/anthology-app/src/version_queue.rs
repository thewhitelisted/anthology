use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use anthology_git::{
    AttemptOutcome, Cadence, CadenceEvent, Cause, Decision, Purpose, SkipReason, SkippedFile,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RequestId(u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AttemptToken(u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Settlement {
    Recorded,
    Unchanged,
    NeverVersioned,
    Failed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attempt {
    pub token: AttemptToken,
    pub paths: Vec<String>,
    pub texts: BTreeMap<String, Arc<[u8]>>,
    pub restore: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Step {
    pub begun: Option<Attempt>,
    pub settled: Vec<(RequestId, Settlement)>,
    pub finished: bool,
}

#[derive(Debug)]
struct Asked {
    request: RequestId,
    text_of: Option<String>,
}

impl Asked {
    fn settle(self, settlement: Settlement, skipped: &[SkippedFile]) -> (RequestId, Settlement) {
        let skip = self
            .text_of
            .and_then(|path| skipped.iter().find(|file| file.path == path));
        let settlement = match skip.map(|file| file.reason) {
            _ if settlement == Settlement::Failed => Settlement::Failed,
            None => settlement,
            Some(SkipReason::Ignored | SkipReason::ExceedsSizeLimit | SkipReason::GitMetadata) => {
                Settlement::NeverVersioned
            }
            Some(SkipReason::OnlineOnly | SkipReason::Symlink | SkipReason::Directory) => {
                Settlement::Failed
            }
        };
        (self.request, settlement)
    }
}

#[derive(Debug)]
struct Flight {
    token: AttemptToken,
    dirty: BTreeSet<String>,
    covers: Vec<Asked>,
}

#[derive(Debug)]
struct PendingRestore {
    request: RequestId,
    path: String,
}

#[derive(Debug)]
pub struct VersionQueue {
    cadence: Cadence,
    dirty: BTreeSet<String>,
    texts: BTreeMap<String, Arc<[u8]>>,
    edited_since_text: BTreeSet<String>,
    restore: Option<PendingRestore>,
    waiting: Vec<Asked>,
    flight: Option<Flight>,
    next_id: u64,
}

impl VersionQueue {
    pub fn new(cadence: Cadence) -> Self {
        Self {
            cadence,
            dirty: BTreeSet::new(),
            texts: BTreeMap::new(),
            edited_since_text: BTreeSet::new(),
            restore: None,
            waiting: Vec::new(),
            flight: None,
            next_id: 0,
        }
    }

    pub fn is_dirty(&self) -> bool {
        !self.dirty.is_empty()
    }

    pub fn in_flight(&self) -> Option<AttemptToken> {
        self.flight.as_ref().map(|flight| flight.token)
    }

    pub fn wake_after(&self) -> Option<u64> {
        self.cadence.wake_after()
    }

    pub fn edit(&mut self, path: impl Into<String>, now_ms: u64) {
        let path = path.into();
        if self.texts.contains_key(&path) {
            self.edited_since_text.insert(path.clone());
        }
        self.dirty.insert(path);
        self.cadence.step(CadenceEvent::Edit, now_ms);
    }

    pub fn tick(&mut self, now_ms: u64) -> Step {
        let decision = self.cadence.step(CadenceEvent::Tick, now_ms);
        self.begin(decision, now_ms)
    }

    pub fn trigger(&mut self, cause: Cause, now_ms: u64) -> Step {
        if cause == Cause::BeforeRestore {
            return Step::default();
        }
        let decision = self.cadence.step(CadenceEvent::Trigger(cause), now_ms);
        self.begin(decision, now_ms)
    }

    pub fn manual(&mut self, now_ms: u64) -> (RequestId, Step) {
        let request = self.ask(None);
        let mut step = self.trigger(Cause::Manual, now_ms);
        if self.flight.is_none() {
            self.settle_waiting(Settlement::Unchanged, &[], &mut step);
        }
        (request, step)
    }

    pub fn replace(
        &mut self,
        path: impl Into<String>,
        text: Arc<[u8]>,
        now_ms: u64,
    ) -> (RequestId, Step) {
        let path = path.into();
        let request = self.ask(Some(path.clone()));
        self.texts.remove(&path);
        self.edit(path.clone(), now_ms);
        self.texts.insert(path, text);
        let step = self.trigger(Cause::BeforeReplace, now_ms);
        (request, step)
    }

    pub fn restore(&mut self, path: impl Into<String>, now_ms: u64) -> Option<(RequestId, Step)> {
        if self.restore.is_some() {
            return None;
        }
        let request = self.request();
        self.restore = Some(PendingRestore {
            request,
            path: path.into(),
        });
        let decision = self
            .cadence
            .step(CadenceEvent::Trigger(Cause::BeforeRestore), now_ms);
        Some((request, self.begin(decision, now_ms)))
    }

    pub fn finish(
        &mut self,
        token: AttemptToken,
        outcome: AttemptOutcome,
        skipped: &[SkippedFile],
        now_ms: u64,
    ) -> Option<Step> {
        let flight = self.flight.take_if(|flight| flight.token == token)?;
        let settlement = match outcome {
            AttemptOutcome::TreeChanged => Settlement::Recorded,
            AttemptOutcome::TreeSame => Settlement::Unchanged,
            AttemptOutcome::Failed => {
                self.dirty.extend(flight.dirty);
                Settlement::Failed
            }
        };
        let decision = self.cadence.step(CadenceEvent::Finished(outcome), now_ms);
        let mut step = self.begin(decision, now_ms);
        step.finished = true;
        step.settled = flight
            .covers
            .into_iter()
            .map(|asked| asked.settle(settlement, skipped))
            .collect();
        if self.flight.is_none() {
            self.settle_waiting(settlement, skipped, &mut step);
        }
        Some(step)
    }

    fn request(&mut self) -> RequestId {
        RequestId(self.fresh_id())
    }

    fn ask(&mut self, text_of: Option<String>) -> RequestId {
        let request = self.request();
        self.waiting.push(Asked { request, text_of });
        request
    }

    fn fresh_id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    fn settle_waiting(&mut self, settlement: Settlement, skipped: &[SkippedFile], step: &mut Step) {
        let waiting = std::mem::take(&mut self.waiting);
        step.settled.extend(
            waiting
                .into_iter()
                .map(|asked| asked.settle(settlement, skipped)),
        );
    }

    fn begin(&mut self, decision: Decision, now_ms: u64) -> Step {
        let Some(purpose) = decision.began else {
            return Step::default();
        };
        let token = AttemptToken(self.fresh_id());
        let dirty = std::mem::take(&mut self.dirty);
        let mut paths = dirty.clone();
        let mut covers = std::mem::take(&mut self.waiting);
        let restore = if purpose == Purpose::RestorePoint {
            self.restore.take()
        } else {
            None
        };
        let restore = restore.map(|pending| {
            covers.push(Asked {
                request: pending.request,
                text_of: None,
            });
            paths.insert(pending.path.clone());
            pending.path
        });
        let attempt = Attempt {
            token,
            paths: paths.into_iter().collect(),
            texts: std::mem::take(&mut self.texts),
            restore,
        };
        self.flight = Some(Flight {
            token,
            dirty,
            covers,
        });
        for path in std::mem::take(&mut self.edited_since_text) {
            self.edit(path, now_ms);
        }
        Step {
            begun: Some(attempt),
            ..Step::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use anthology_git::SNAPSHOT_INTERVAL_MS as FIVE_MINUTES;

    fn queue() -> VersionQueue {
        VersionQueue::new(Cadence::start(FIVE_MINUTES, 0, Some(0)))
    }

    fn begun(step: Step) -> Attempt {
        step.begun.expect("an attempt begins")
    }

    fn text(value: &str) -> Arc<[u8]> {
        Arc::from(value.as_bytes())
    }

    #[test]
    fn edits_alone_begin_nothing_and_an_automatic_cause_waits_five_minutes() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        for cause in [Cause::Idle, Cause::Blur, Cause::TabSwitch] {
            assert_eq!(queue.trigger(cause, FIVE_MINUTES - 1), Step::default());
        }
        assert!(queue.is_dirty());
        assert_eq!(begun(queue.tick(FIVE_MINUTES)).paths, ["a.md"]);
        assert!(!queue.is_dirty());
    }

    #[test]
    fn paths_edited_during_an_attempt_belong_to_the_next_one() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        let first = begun(queue.trigger(Cause::Quit, 2));
        queue.edit("b.md", 3);
        assert_eq!(queue.trigger(Cause::Quit, 4).begun, None);
        let step = queue
            .finish(first.token, AttemptOutcome::TreeChanged, &[], 5)
            .expect("current");
        assert_eq!(begun(step).paths, ["b.md"]);
    }

    #[test]
    fn a_failed_attempt_gives_its_paths_back() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        let first = begun(queue.trigger(Cause::Manual, 2));
        queue.edit("b.md", 3);
        let step = queue
            .finish(first.token, AttemptOutcome::Failed, &[], 4)
            .expect("current");
        assert_eq!(step.begun, None);
        assert_eq!(begun(queue.trigger(Cause::Quit, 5)).paths, ["a.md", "b.md"]);
    }

    #[test]
    fn a_late_finish_changes_nothing() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        let first = begun(queue.trigger(Cause::Quit, 2));
        queue.finish(first.token, AttemptOutcome::Failed, &[], 3);
        let second = begun(queue.trigger(Cause::Quit, 4));
        assert_eq!(
            queue.finish(first.token, AttemptOutcome::TreeChanged, &[], 5),
            None
        );
        assert_eq!(queue.in_flight(), Some(second.token));
    }

    #[test]
    fn a_restore_always_begins_and_settles_only_its_own_attempt() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        let first = begun(queue.trigger(Cause::Quit, 2));
        let (request, step) = queue.restore("b.md", 3).expect("first restore");
        assert_eq!(step, Step::default());
        assert!(queue.restore("c.md", 3).is_none());
        let step = queue
            .finish(first.token, AttemptOutcome::Failed, &[], 4)
            .expect("current");
        assert!(step.settled.is_empty());
        let attempt = begun(step);
        assert_eq!(attempt.restore.as_deref(), Some("b.md"));
        assert_eq!(attempt.paths, ["a.md", "b.md"]);
        let step = queue
            .finish(attempt.token, AttemptOutcome::TreeSame, &[], 5)
            .expect("current");
        assert_eq!(step.settled, [(request, Settlement::Unchanged)]);
    }

    #[test]
    fn a_failed_restore_on_a_clean_vault_leaves_it_clean() {
        let mut queue = queue();
        let (request, step) = queue.restore("a.md", 1).expect("first restore");
        let step = queue
            .finish(begun(step).token, AttemptOutcome::Failed, &[], 2)
            .expect("current");
        assert_eq!(step.settled, [(request, Settlement::Failed)]);
        assert!(!queue.is_dirty());
        assert_eq!(queue.wake_after(), None);
    }

    #[test]
    fn a_replacement_waits_for_the_attempt_that_has_its_text() {
        let mut queue = queue();
        queue.edit("a.md", 1);
        let first = begun(queue.trigger(Cause::Quit, 2));
        let (request, step) = queue.replace("a.md", text("mine"), 3);
        assert_eq!(step, Step::default());
        let step = queue
            .finish(first.token, AttemptOutcome::TreeChanged, &[], 4)
            .expect("current");
        assert!(step.settled.is_empty());
        let attempt = begun(step);
        assert_eq!(
            attempt.texts,
            BTreeMap::from([("a.md".into(), text("mine"))])
        );
        let step = queue
            .finish(attempt.token, AttemptOutcome::TreeChanged, &[], 5)
            .expect("current");
        assert_eq!(step.settled, [(request, Settlement::Recorded)]);
    }

    #[test]
    fn a_skipped_text_is_never_called_recorded() {
        let of = |path: &str, reason| SkippedFile {
            path: path.to_owned(),
            size: None,
            reason,
        };
        for (reason, expected) in [
            (SkipReason::Ignored, Settlement::NeverVersioned),
            (SkipReason::ExceedsSizeLimit, Settlement::NeverVersioned),
            (SkipReason::GitMetadata, Settlement::NeverVersioned),
            (SkipReason::Symlink, Settlement::Failed),
            (SkipReason::OnlineOnly, Settlement::Failed),
            (SkipReason::Directory, Settlement::Failed),
        ] {
            for (outcome, skipped, expected) in [
                (AttemptOutcome::TreeChanged, "a.md", expected),
                (AttemptOutcome::TreeSame, "a.md", expected),
                (AttemptOutcome::Failed, "a.md", Settlement::Failed),
                (AttemptOutcome::TreeChanged, "b.md", Settlement::Recorded),
            ] {
                let mut queue = queue();
                let (request, step) = queue.replace("a.md", text("mine"), 1);
                let token = begun(step).token;
                let step = queue
                    .finish(token, outcome, &[of(skipped, reason)], 2)
                    .expect("current");
                assert_eq!(step.settled, [(request, expected)], "{reason:?}");
            }
        }
    }

    #[test]
    fn a_file_saved_after_its_text_was_queued_stays_dirty() {
        let mut queue = queue();
        queue.edit("z.md", 1);
        let first = begun(queue.trigger(Cause::Quit, 2));
        queue.replace("a.md", text("mine"), 3);
        queue.edit("a.md", 4);
        let step = queue
            .finish(first.token, AttemptOutcome::TreeChanged, &[], 5)
            .expect("current");
        assert_eq!(begun(step).paths, ["a.md"]);
        assert!(queue.is_dirty());
    }

    #[test]
    fn a_manual_request_is_answered_even_with_nothing_to_save() {
        let mut queue = queue();
        let (request, step) = queue.manual(1);
        assert_eq!(step.settled, [(request, Settlement::Unchanged)]);
        queue.edit("a.md", 2);
        let attempt = begun(queue.trigger(Cause::Quit, 3));
        let (request, step) = queue.manual(4);
        assert!(step.settled.is_empty());
        let step = queue
            .finish(attempt.token, AttemptOutcome::TreeChanged, &[], 5)
            .expect("current");
        assert_eq!(step.settled, [(request, Settlement::Recorded)]);
    }

    #[test]
    fn a_manual_request_survives_a_failed_attempt_before_it() {
        let mut queue = queue();
        queue.edit("a.md", 2);
        let first = begun(queue.trigger(Cause::Quit, 3));
        let (request, _) = queue.manual(4);
        let step = queue
            .finish(first.token, AttemptOutcome::Failed, &[], 5)
            .expect("current");
        assert!(step.settled.is_empty());
        let retry = begun(step);
        let step = queue
            .finish(retry.token, AttemptOutcome::Failed, &[], 6)
            .expect("current");
        assert_eq!(step.begun, None);
        assert_eq!(step.settled, [(request, Settlement::Failed)]);
    }
}
