use std::backtrace::Backtrace;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::panic::{self, PanicHookInfo};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use jiff::Timestamp;

use crate::clock::local_now;

pub const DEFAULT_MAX_CRASH_LOGS: usize = 20;
const CRASH_FILE_PREFIX: &str = "crash-";
const CRASH_FILE_SUFFIX: &str = ".log";

static CRASH_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashReport {
    pub app_name: String,
    pub app_version: String,
    pub timestamp_utc: String,
    pub os: String,
    pub arch: String,
    pub pid: u32,
    pub thread_name: String,
    pub payload: String,
    pub location: String,
    pub backtrace: String,
}

fn now_utc() -> Timestamp {
    local_now().timestamp()
}

impl CrashReport {
    pub fn from_panic_info(info: &PanicHookInfo<'_>) -> Self {
        let now = now_utc();
        let payload = panic_payload_message(info);
        let location = match info.location() {
            Some(loc) => format!("{}:{}:{}", loc.file(), loc.line(), loc.column()),
            None => "<unknown location>".to_owned(),
        };
        let thread_name = thread::current().name().unwrap_or("<unnamed>").to_owned();
        let backtrace = Backtrace::force_capture().to_string();
        Self {
            app_name: env!("CARGO_PKG_NAME").to_owned(),
            app_version: env!("CARGO_PKG_VERSION").to_owned(),
            timestamp_utc: now.to_string(),
            os: env::consts::OS.to_owned(),
            arch: env::consts::ARCH.to_owned(),
            pid: std::process::id(),
            thread_name,
            payload,
            location,
            backtrace,
        }
    }

    pub fn format_log(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "Anthology Local Crash Report (local-only, never uploaded)"
        );
        let _ = writeln!(out, "app: {} {}", self.app_name, self.app_version);
        let _ = writeln!(out, "timestamp_utc: {}", self.timestamp_utc);
        let _ = writeln!(out, "platform: {}/{}", self.os, self.arch);
        let _ = writeln!(out, "pid: {}", self.pid);
        let _ = writeln!(out, "thread: {}", self.thread_name);
        let _ = writeln!(out, "location: {}", self.location);
        let _ = writeln!(out, "payload: {}", self.payload);
        let _ = writeln!(out, "backtrace:");
        let _ = writeln!(out, "{}", self.backtrace);
        out
    }
}

pub fn panic_payload_message(info: &PanicHookInfo<'_>) -> String {
    if let Some(msg) = info.payload().downcast_ref::<&str>() {
        (*msg).to_owned()
    } else if let Some(msg) = info.payload().downcast_ref::<String>() {
        msg.clone()
    } else {
        "<non-string panic payload>".to_owned()
    }
}

pub fn default_crash_log_dir() -> Option<PathBuf> {
    let home = env::var_os("HOME")?;
    Some(crash_log_dir_for_home(Path::new(&home)))
}

pub fn crash_log_dir_for_home(home: &Path) -> PathBuf {
    home.join("Library").join("Logs").join("Anthology")
}

pub fn crash_log_filename(timestamp: Timestamp, pid: u32, seq: u64) -> String {
    let secs = timestamp.as_second();
    let millis = timestamp.subsec_nanosecond() / 1_000_000;
    format!("{CRASH_FILE_PREFIX}{secs:011}-{millis:03}-{seq:04}-{pid}{CRASH_FILE_SUFFIX}")
}

pub fn is_crash_log_filename(name: &str) -> bool {
    name.starts_with(CRASH_FILE_PREFIX) && name.ends_with(CRASH_FILE_SUFFIX)
}

pub fn write_crash_log(dir: &Path, report: &CrashReport, max_files: usize) -> io::Result<PathBuf> {
    fs::create_dir_all(dir)?;
    let seq = CRASH_SEQ.fetch_add(1, Ordering::Relaxed);
    let ts = report
        .timestamp_utc
        .parse::<Timestamp>()
        .unwrap_or_else(|_| now_utc());
    let filename = crash_log_filename(ts, report.pid, seq);
    let path = dir.join(filename);
    fs::write(&path, report.format_log())?;
    let _ = prune_crash_logs(dir, max_files);
    Ok(path)
}

pub fn prune_crash_logs(dir: &Path, max_files: usize) -> io::Result<usize> {
    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if is_crash_log_filename(name) {
            entries.push((name.to_owned(), path));
        }
    }
    if entries.len() <= max_files {
        return Ok(0);
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let remove_count = entries.len() - max_files;
    let mut removed = 0usize;
    for (_, path) in entries.into_iter().take(remove_count) {
        if fs::remove_file(path).is_ok() {
            removed += 1;
        }
    }
    Ok(removed)
}

pub fn install_panic_hook() {
    let Some(dir) = default_crash_log_dir() else {
        return;
    };
    install_panic_hook_in(dir, DEFAULT_MAX_CRASH_LOGS);
}

pub fn install_panic_hook_in(dir: PathBuf, max_files: usize) {
    let previous = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        let report = CrashReport::from_panic_info(info);
        let _ = write_crash_log(&dir, &report, max_files);
        previous(info);
    }));
}
