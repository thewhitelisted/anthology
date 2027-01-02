use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Condvar, LockResult, Mutex, MutexGuard, PoisonError, TryLockError};
use std::thread;
use std::time::{Duration, Instant};

use anthology_git::{AttemptOutcome, CommitGate, SkippedFile};

use crate::version_queue::{Attempt, AttemptToken};
use crate::versions::{SnapshotService, format_relative_snapshot_age};
use crate::workspace_view::NO_SNAPSHOTS;

const LOCK_RETRY: Duration = Duration::from_millis(5);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Status {
    pub branch: Option<String>,
    pub last_snapshot_at: Option<i64>,
}

impl Status {
    pub fn label(&self, now_secs: i64) -> String {
        let age = self
            .last_snapshot_at
            .map(|at| format_relative_snapshot_age(at, now_secs));
        match (&self.branch, age) {
            (Some(branch), Some(age)) => format!("{branch} \u{00B7} snapshot {age}"),
            (Some(branch), None) => format!("{branch} \u{00B7} No snapshots yet"),
            (None, Some(age)) => format!("Snapshot {age}"),
            (None, None) => NO_SNAPSHOTS.to_owned(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    pub outcome: AttemptOutcome,
    pub skipped: Vec<SkippedFile>,
    pub status: Option<Status>,
    pub error: Option<String>,
}

impl Report {
    pub fn failed(error: impl Into<String>) -> Self {
        Self {
            outcome: AttemptOutcome::Failed,
            skipped: Vec::new(),
            status: None,
            error: Some(error.into()),
        }
    }
}

type Work = Box<dyn FnOnce(Instant, &Arc<CommitGate>) -> Report + Send>;

pub struct Job {
    token: AttemptToken,
    gate: Arc<CommitGate>,
    work: Mutex<Option<Work>>,
    report: Mutex<Option<Report>>,
    done: Condvar,
}

fn recover<T>(result: LockResult<MutexGuard<'_, T>>) -> MutexGuard<'_, T> {
    result.unwrap_or_else(PoisonError::into_inner)
}

impl Job {
    pub fn recording(attempt: Attempt, service: Arc<Mutex<SnapshotService>>) -> Self {
        Self::new(
            attempt.token,
            Box::new(move |deadline, gate| record(&attempt, &service, deadline, gate)),
        )
    }

    fn new(token: AttemptToken, work: Work) -> Self {
        Self {
            token,
            gate: Arc::new(CommitGate::new()),
            work: Mutex::new(Some(work)),
            report: Mutex::new(None),
            done: Condvar::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn start_commit(&self) -> bool {
        self.gate.enter()
    }

    pub fn token(&self) -> AttemptToken {
        self.token
    }

    pub fn run(&self, deadline: Instant) {
        let Some(work) = recover(self.work.lock()).take() else {
            return;
        };
        let report = catch_unwind(AssertUnwindSafe(|| work(deadline, &self.gate)))
            .unwrap_or_else(|_| Report::failed("the snapshot stopped unexpectedly"));
        *recover(self.report.lock()) = Some(report);
        self.done.notify_all();
    }

    pub fn report(&self) -> Option<Report> {
        recover(self.report.lock()).clone()
    }

    pub fn wait_until(&self, deadline: Instant) -> Option<Report> {
        let left = deadline.saturating_duration_since(Instant::now());
        let (report, _) = self
            .done
            .wait_timeout_while(recover(self.report.lock()), left, |report| report.is_none())
            .unwrap_or_else(PoisonError::into_inner);
        report.clone()
    }

    pub fn cancel_unstarted(&self) -> bool {
        recover(self.work.lock()).take().is_some()
    }

    pub fn give_up(&self) -> bool {
        self.gate.abandon()
    }
}

fn record(
    attempt: &Attempt,
    service: &Mutex<SnapshotService>,
    deadline: Instant,
    gate: &Arc<CommitGate>,
) -> Report {
    let Some(mut service) = lock_until(service, deadline) else {
        return Report::failed("the version history is busy");
    };
    let timeout = deadline.saturating_duration_since(Instant::now());
    let result = service.record(attempt, Some(timeout), Some(Arc::clone(gate)));
    let status = Some(Status {
        branch: service.current_branch_name(),
        last_snapshot_at: service.last_snapshot_at(),
    });
    match result {
        Ok(outcome) => {
            let made_commit = outcome.commit_oid.is_some();
            Report {
                outcome: attempt_outcome(made_commit, attempt.restore.is_some()),
                skipped: outcome.skipped,
                status,
                error: None,
            }
        }
        Err(error) => Report {
            outcome: AttemptOutcome::Failed,
            skipped: Vec::new(),
            status,
            error: Some(error.to_string()),
        },
    }
}

fn attempt_outcome(made_commit: bool, is_restore_point: bool) -> AttemptOutcome {
    match (made_commit, is_restore_point) {
        (true, _) => AttemptOutcome::TreeChanged,
        (false, false) => AttemptOutcome::TreeSame,
        (false, true) => AttemptOutcome::Failed,
    }
}

pub fn lock_if_free<T>(mutex: &Mutex<T>) -> Option<MutexGuard<'_, T>> {
    match mutex.try_lock() {
        Ok(guard) => Some(guard),
        Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
        Err(TryLockError::WouldBlock) => None,
    }
}

pub fn lock_until<T>(mutex: &Mutex<T>, deadline: Instant) -> Option<MutexGuard<'_, T>> {
    loop {
        if let Some(guard) = lock_if_free(mutex) {
            return Some(guard);
        }
        if Instant::now() >= deadline {
            return None;
        }
        thread::sleep(LOCK_RETRY);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;

    use crate::version_queue::VersionQueue;
    use anthology_git::{Cadence, Cause};

    fn token() -> AttemptToken {
        let mut queue = VersionQueue::new(Cadence::start(1, 0, None));
        queue.edit("a.md", 1);
        queue
            .trigger(Cause::Quit, 1)
            .begun
            .expect("an attempt begins")
            .token
    }

    fn soon() -> Instant {
        Instant::now() + Duration::from_millis(50)
    }

    #[test]
    fn a_panic_counts_as_a_failed_attempt() {
        let job = Job::new(token(), Box::new(|_, _| panic!("on purpose")));
        job.run(soon());
        assert_eq!(
            job.report().map(|report| report.outcome),
            Some(AttemptOutcome::Failed)
        );
    }

    #[test]
    fn a_hung_attempt_can_be_given_up_and_then_never_commits() {
        let (release, held) = mpsc::channel::<()>();
        let job = Arc::new(Job::new(
            token(),
            Box::new(move |_, gate| {
                let _ = held.recv();
                assert!(!gate.enter());
                Report::failed("given up")
            }),
        ));
        let worker = Arc::clone(&job);
        let thread = thread::spawn(move || worker.run(soon()));
        assert_eq!(job.wait_until(soon()), None);
        assert!(job.give_up());
        release.send(()).expect("worker waits");
        thread.join().expect("worker ends");
        assert_eq!(
            job.report().and_then(|report| report.error).as_deref(),
            Some("given up")
        );
    }

    #[test]
    fn an_attempt_that_reached_its_commit_cannot_be_given_up() {
        let job = Job::new(
            token(),
            Box::new(|_, gate| {
                assert!(gate.enter());
                Report::failed("unused")
            }),
        );
        job.run(soon());
        assert!(!job.give_up());
    }

    #[test]
    fn a_job_runs_once() {
        let (sender, runs) = mpsc::channel();
        let job = Job::new(
            token(),
            Box::new(move |_, _| {
                sender.send(()).expect("test listens");
                Report::failed("unused")
            }),
        );
        job.run(soon());
        job.run(soon());
        assert_eq!(runs.try_iter().count(), 1);
    }

    #[test]
    fn a_job_is_cancelled_only_before_it_starts() {
        let job = Job::new(token(), Box::new(|_, _| Report::failed("unused")));
        assert!(job.cancel_unstarted());
        job.run(soon());
        assert_eq!(job.report(), None);
        let job = Job::new(token(), Box::new(|_, _| Report::failed("unused")));
        job.run(soon());
        assert!(!job.cancel_unstarted());
    }

    #[test]
    fn a_restore_point_without_a_commit_has_failed() {
        assert_eq!(attempt_outcome(false, true), AttemptOutcome::Failed);
        assert_eq!(attempt_outcome(false, false), AttemptOutcome::TreeSame);
        for restore in [false, true] {
            assert_eq!(attempt_outcome(true, restore), AttemptOutcome::TreeChanged);
        }
    }

    #[test]
    fn a_busy_lock_is_waited_for_only_until_the_deadline() {
        let mutex = Mutex::new(());
        let guard = mutex.lock().expect("free");
        assert!(lock_until(&mutex, soon()).is_none());
        drop(guard);
        assert!(lock_until(&mutex, soon()).is_some());
    }
}
