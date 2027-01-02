use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};

use anthology_git::{AttemptOutcome, Cadence, Cause, SNAPSHOT_INTERVAL_MS, millis_from_secs};
use gpui::{App, AppContext, Context, Entity, EventEmitter, Global, Task, WeakEntity};

use crate::clock::local_now;
use crate::version_queue::{Attempt, AttemptToken, RequestId, Settlement, Step, VersionQueue};
use crate::version_worker::{Job, Report, Status, lock_if_free};
use crate::versions::{IDLE_SNAPSHOT_DELAY, SnapshotService};

pub const ATTEMPT_TIMEOUT: Duration = Duration::from_secs(10);
const WATCH_GRACE: Duration = Duration::from_secs(1);
const COMMIT_GRACE: Duration = Duration::from_millis(500);
const LONGEST_SLEEP: Duration = Duration::from_secs(30);

pub type Clock = Rc<dyn Fn() -> u64>;

type StartThread = fn(Arc<Job>, Instant) -> io::Result<()>;

fn start_thread(job: Arc<Job>, deadline: Instant) -> io::Result<()> {
    thread::Builder::new()
        .name("last-version".to_owned())
        .spawn(move || job.run(deadline))
        .map(drop)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VersionsEvent {
    Changed,
    Settled {
        request: RequestId,
        settlement: Settlement,
    },
}

#[derive(Default)]
struct OpenVaults(HashMap<PathBuf, WeakEntity<VaultVersions>>);

impl Global for OpenVaults {}

pub struct VaultVersions {
    service: Arc<Mutex<SnapshotService>>,
    queue: VersionQueue,
    clock: Clock,
    status: Status,
    idle_delay: Duration,
    attempt_timeout: Duration,
    start_thread: StartThread,
    running: Option<Arc<Job>>,
    run_task: Option<Task<()>>,
    watch_task: Option<Task<()>>,
    wake_task: Option<Task<()>>,
    idle_task: Option<Task<()>>,
}

impl EventEmitter<VersionsEvent> for VaultVersions {}

fn epoch_millis() -> u64 {
    u64::try_from(local_now().timestamp().as_millisecond()).unwrap_or(0)
}

fn starting_queue(now_ms: u64, last_snapshot_at: Option<i64>) -> VersionQueue {
    VersionQueue::new(Cadence::start(
        SNAPSHOT_INTERVAL_MS,
        now_ms,
        last_snapshot_at.map(millis_from_secs),
    ))
}

impl VaultVersions {
    pub fn open(
        vault_root: &Path,
        open_service: impl FnOnce() -> Result<SnapshotService, String>,
        cx: &mut App,
    ) -> Result<Entity<Self>, String> {
        let root = vault_root
            .canonicalize()
            .unwrap_or_else(|_| vault_root.to_path_buf());
        if let Some(open) = cx
            .default_global::<OpenVaults>()
            .0
            .get(&root)
            .and_then(WeakEntity::upgrade)
        {
            return Ok(open);
        }
        let service = open_service()?;
        let versions = cx.new(|_| Self::new(service));
        let open = &mut cx.default_global::<OpenVaults>().0;
        open.retain(|_, versions| versions.upgrade().is_some());
        open.insert(root, versions.downgrade());
        Ok(versions)
    }

    fn new(service: SnapshotService) -> Self {
        let status = Status {
            branch: service.current_branch_name(),
            last_snapshot_at: service.last_snapshot_at(),
        };
        let clock: Clock = Rc::new(epoch_millis);
        Self {
            queue: starting_queue(clock(), status.last_snapshot_at),
            service: Arc::new(Mutex::new(service)),
            clock,
            status,
            idle_delay: IDLE_SNAPSHOT_DELAY,
            attempt_timeout: ATTEMPT_TIMEOUT,
            start_thread,
            running: None,
            run_task: None,
            watch_task: None,
            wake_task: None,
            idle_task: None,
        }
    }

    pub fn service(&self) -> Option<MutexGuard<'_, SnapshotService>> {
        lock_if_free(&self.service)
    }

    pub fn shared_service(&self) -> Arc<Mutex<SnapshotService>> {
        Arc::clone(&self.service)
    }

    pub fn status(&self) -> &Status {
        &self.status
    }

    pub fn refresh_branch(&mut self) {
        if let Some(mut service) = lock_if_free(&self.service) {
            service.refresh_branch_name();
            self.status.branch = service.current_branch_name();
        }
    }

    pub fn is_dirty(&self) -> bool {
        self.queue.is_dirty()
    }

    pub fn is_recording(&self) -> bool {
        self.running.is_some()
    }

    pub fn set_idle_delay(&mut self, delay: Duration) {
        self.idle_delay = delay;
    }

    pub fn set_attempt_timeout(&mut self, timeout: Duration) {
        self.attempt_timeout = timeout;
    }

    pub fn restart_with_clock(&mut self, clock: Clock) {
        self.queue = starting_queue(clock(), self.status.last_snapshot_at);
        self.clock = clock;
        self.running = None;
        self.run_task = None;
        self.watch_task = None;
        self.wake_task = None;
        self.idle_task = None;
    }

    pub fn edit(&mut self, path: impl Into<String>, cx: &mut Context<Self>) {
        self.queue.edit(path, (self.clock)());
        let delay = self.idle_delay;
        self.idle_task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let _ = this.update(cx, |versions, cx| versions.trigger(Cause::Idle, cx));
        }));
        self.arm_wake(cx);
    }

    pub fn trigger(&mut self, cause: Cause, cx: &mut Context<Self>) {
        let step = self.queue.trigger(cause, (self.clock)());
        self.absorb(step, cx);
    }

    pub fn save_now(&mut self, cx: &mut Context<Self>) -> RequestId {
        let (request, step) = self.queue.manual((self.clock)());
        self.absorb(step, cx);
        request
    }

    pub fn before_replace(
        &mut self,
        path: impl Into<String>,
        text: Arc<[u8]>,
        cx: &mut Context<Self>,
    ) -> RequestId {
        let (request, step) = self.queue.replace(path, text, (self.clock)());
        self.absorb(step, cx);
        request
    }

    pub fn before_restore(
        &mut self,
        path: impl Into<String>,
        cx: &mut Context<Self>,
    ) -> Option<RequestId> {
        let (request, step) = self.queue.restore(path, (self.clock)())?;
        self.absorb(step, cx);
        Some(request)
    }

    pub fn finish_before(
        &mut self,
        cause: Cause,
        deadline: Instant,
        cx: &mut Context<Self>,
    ) -> bool {
        self.trigger(cause, cx);
        while let Some(job) = self.running.clone() {
            if let Err(error) = (self.start_thread)(Arc::clone(&job), deadline)
                && job.cancel_unstarted()
            {
                let report = Report::failed(format!("no thread could be started: {error}"));
                self.collect(job.token(), report, cx);
                continue;
            }
            let report = job.wait_until(deadline).or_else(|| {
                if job.give_up() {
                    Some(Report::failed("the snapshot took too long"))
                } else {
                    job.wait_until(deadline + COMMIT_GRACE)
                }
            });
            let Some(report) = report else {
                return false;
            };
            self.collect(job.token(), report, cx);
        }
        !self.queue.is_dirty()
    }

    fn absorb(&mut self, step: Step, cx: &mut Context<Self>) {
        for (request, settlement) in step.settled {
            cx.emit(VersionsEvent::Settled {
                request,
                settlement,
            });
        }
        if let Some(attempt) = step.begun {
            self.launch(attempt, cx);
        }
        self.arm_wake(cx);
    }

    fn launch(&mut self, attempt: Attempt, cx: &mut Context<Self>) {
        let token = attempt.token;
        let job = Arc::new(Job::recording(attempt, self.shared_service()));
        self.running = Some(Arc::clone(&job));
        let timeout = self.attempt_timeout;
        let worker = Arc::clone(&job);
        let finished = Arc::clone(&job);
        self.run_task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor()
                .spawn(async move { worker.run(Instant::now() + timeout) })
                .await;
            if let Some(report) = finished.report() {
                let _ = this.update(cx, |versions, cx| versions.collect(token, report, cx));
            }
        }));
        self.watch_task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(timeout + WATCH_GRACE).await;
            let report = loop {
                if let Some(report) = job.report() {
                    break report;
                }
                if job.give_up() {
                    break Report::failed("the snapshot took too long");
                }
                cx.background_executor().timer(WATCH_GRACE).await;
            };
            let _ = this.update(cx, |versions, cx| versions.collect(token, report, cx));
        }));
    }

    fn collect(&mut self, token: AttemptToken, report: Report, cx: &mut Context<Self>) {
        let Some(step) = self
            .queue
            .finish(token, report.outcome, &report.skipped, (self.clock)())
        else {
            return;
        };
        self.running = None;
        if let Some(status) = report.status {
            self.status = status;
        }
        if report.outcome == AttemptOutcome::Failed
            && let Some(error) = report.error
        {
            eprintln!("anthology: version not recorded: {error}");
        }
        cx.emit(VersionsEvent::Changed);
        self.absorb(step, cx);
    }

    fn arm_wake(&mut self, cx: &mut Context<Self>) {
        self.wake_task = self.queue.wake_after().map(|wait_ms| {
            let wait = Duration::from_millis(wait_ms).min(LONGEST_SLEEP);
            cx.spawn(async move |this, cx| {
                cx.background_executor().timer(wait).await;
                let _ = this.update(cx, |versions, cx| {
                    let step = versions.queue.tick((versions.clock)());
                    versions.absorb(step, cx);
                });
            })
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gpui::TestAppContext;

    struct Vault {
        _dir: tempfile::TempDir,
        versions: Entity<VaultVersions>,
    }

    fn vault(cx: &mut TestAppContext) -> Vault {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("vault");
        std::fs::create_dir(&root).expect("vault");
        std::fs::write(root.join("note.md"), "text").expect("note");
        let versions = cx.update(|cx| {
            let repo = dir.path().join("repo.git");
            VaultVersions::open(
                &root,
                || SnapshotService::open_in_memory_db(&root, &repo),
                cx,
            )
            .expect("open versions")
        });
        Vault {
            _dir: dir,
            versions,
        }
    }

    fn versions_made(vault: &Vault, cx: &TestAppContext) -> usize {
        vault.versions.read_with(cx, |versions, _| {
            let service = versions.service().expect("free");
            service.db().count_file_versions().expect("count")
        })
    }

    #[gpui::test]
    fn an_attempt_that_never_answers_is_given_up_and_keeps_its_notes(cx: &mut TestAppContext) {
        let vault = vault(cx);
        vault.versions.update(cx, |versions, cx| {
            versions.edit("note.md", cx);
            versions.save_now(cx);
            versions.run_task = None;
        });
        cx.executor().advance_clock(ATTEMPT_TIMEOUT);
        cx.run_until_parked();
        vault.versions.read_with(cx, |versions, _| {
            assert!(versions.is_recording());
        });
        cx.executor().advance_clock(WATCH_GRACE);
        cx.run_until_parked();
        vault.versions.update(cx, |versions, cx| {
            assert!(!versions.is_recording());
            assert!(versions.is_dirty());
            versions.save_now(cx);
        });
        cx.run_until_parked();
        assert_eq!(versions_made(&vault, cx), 1);
    }

    #[gpui::test]
    fn without_a_thread_the_last_version_is_given_up_and_not_made_here(cx: &mut TestAppContext) {
        let vault = vault(cx);
        vault.versions.update(cx, |versions, cx| {
            versions.start_thread = |_, _| Err(io::Error::other("no threads"));
            versions.edit("note.md", cx);
            let deadline = Instant::now() + Duration::from_secs(5);
            assert!(!versions.finish_before(Cause::Quit, deadline, cx));
            assert!(Instant::now() < deadline);
            assert!(versions.is_dirty());
            assert!(!versions.is_recording());
        });
        assert_eq!(versions_made(&vault, cx), 0);
    }
    #[gpui::test]
    fn all_windows_share_one_extra_wait_for_commits_that_have_begun(cx: &mut TestAppContext) {
        let vaults: Vec<Vault> = (0..5).map(|_| vault(cx)).collect();
        let started = Instant::now();
        for vault in &vaults {
            vault.versions.update(cx, |versions, cx| {
                versions.start_thread = |job, _| {
                    assert!(job.start_commit());
                    Ok(())
                };
                versions.edit("note.md", cx);
                assert!(!versions.finish_before(Cause::Quit, started, cx));
            });
        }
        let took = started.elapsed();
        assert!(took >= COMMIT_GRACE, "{took:?}");
        assert!(took < COMMIT_GRACE * 4, "{took:?}");
    }
}
