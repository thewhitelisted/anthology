use std::env;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use long_run::{Outcome, header, plan, recorded, report};
use rustix::process::{Pid, Signal, kill_process_group};

fn main() -> ExitCode {
    match run() {
        Ok(name) => {
            println!("long run {name}: clean");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn commit() -> String {
    if let Ok(sha) = env::var("GITHUB_SHA") {
        return sha;
    }
    Command::new("git")
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .map_or_else(
            || "unknown: no GITHUB_SHA and git rev-parse failed".to_owned(),
            |output| String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        )
}

fn toolchain() -> String {
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    match Command::new(&rustc).arg("-V").output() {
        Ok(output) if output.status.success() => {
            String::from_utf8_lossy(&output.stdout).trim().to_owned()
        }
        Ok(output) => format!(
            "unknown: rustc -V failed with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ),
        Err(error) => format!("unknown: rustc -V did not start: {error}"),
    }
}

fn copy_output(
    dir: &Path,
    reader: io::PipeReader,
    output: &mut String,
) -> Result<(), (&'static str, io::Error)> {
    let mut log = File::create(dir.join("output.log")).map_err(|error| ("output.log", error))?;
    let mut lines = BufReader::new(reader);
    let mut line = Vec::new();
    let mut shown = io::stdout().lock();
    while lines
        .read_until(b'\n', &mut line)
        .map_err(|error| ("read cargo's output", error))?
        > 0
    {
        let text = String::from_utf8_lossy(&line);
        shown
            .write_all(&line)
            .map_err(|error| ("long-run's own output", error))?;
        log.write_all(&line)
            .map_err(|error| ("output.log", error))?;
        output.push_str(&text);
        line.clear();
    }
    Ok(())
}

fn run() -> Result<String, String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let plan = plan(&args)?;
    let unknown = test_knobs::unknown_knobs(env::vars_os().map(|(name, _)| name));
    if !unknown.is_empty() {
        return Err(format!(
            "unknown test knobs are set, so the run would not be the one asked for:\n{}",
            unknown.join("\n")
        ));
    }
    let variables = env::vars_os().map(|(name, value)| {
        (
            name.to_string_lossy().into_owned(),
            value.to_string_lossy().into_owned(),
        )
    });
    let env = recorded(variables);
    let seed = test_knobs::seed().ok_or_else(|| {
        format!(
            "a long run needs {}: set it to a fresh u64, and keep it to run the same cases again",
            test_knobs::SEED
        )
    })?;
    let dir = PathBuf::from("long-run").join(&plan.name);
    let failed_at = |what: &'static str| {
        let dir = dir.display().to_string();
        move |error: io::Error| format!("{dir}: {what}: {error}")
    };
    fs::create_dir_all(&dir).map_err(failed_at("create"))?;
    let header = header(&plan.name, &commit(), &toolchain(), &env, &plan.cargo);
    fs::write(dir.join("run.txt"), &header).map_err(failed_at("write run.txt"))?;
    print!("{header}");
    println!("seed {seed}");

    let (reader, writer) = io::pipe().map_err(failed_at("pipe"))?;
    let mut child = {
        let mut cargo = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
        cargo
            .args(&plan.cargo)
            .env("CARGO_TERM_COLOR", "never")
            .process_group(0)
            .stdout(writer.try_clone().map_err(failed_at("pipe"))?)
            .stderr(writer);
        cargo.spawn().map_err(failed_at("start cargo"))?
    };
    let mut output = String::new();
    let copied = copy_output(&dir, reader, &mut output);
    if let Err(error) = copied {
        let stopped = kill_process_group(Pid::from_child(&child), Signal::KILL)
            .map_err(io::Error::from)
            .and_then(|()| child.wait());
        return Err(match stopped {
            Ok(status) => format!(
                "{}; cargo was stopped ({status})",
                failed_at(error.0)(error.1)
            ),
            Err(stop) => format!(
                "{}; cargo could not be stopped: {stop}",
                failed_at(error.0)(error.1)
            ),
        });
    }
    let status = child.wait().map_err(failed_at("wait for cargo"))?;
    let outcome = Outcome {
        succeeded: status.success(),
        status: status.to_string(),
        output: &output,
    };
    match report(&header, &env, &plan, &outcome) {
        None => Ok(plan.name),
        Some(text) => {
            fs::write(dir.join("failures.txt"), &text).map_err(failed_at("failures.txt"))?;
            Err(text)
        }
    }
}
