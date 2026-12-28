mod args;
mod clock;
mod vault_ops;

use std::env;
use std::process::ExitCode;

use args::{Command, USAGE, parse_args};
use vault_ops::{
    AgendaItem, AgendaOutput, BacklinksOutput, CliError, DoneOutput, IndexSummary, MoveOutput,
    VaultContext, run_agenda, run_backlinks, run_done, run_index, run_mv,
};

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("anthology: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let parsed = parse_args(env::args().skip(1)).map_err(|e| e.to_string())?;
    if parsed.command == Command::Help {
        println!("{USAGE}");
        return Ok(());
    }
    let ctx = VaultContext::open(&parsed.options).map_err(format_err)?;
    let today = parsed.options.today.unwrap_or_else(clock::local_today);
    let now = clock::now_nanos();

    match parsed.command {
        Command::Help => unreachable!(),
        Command::Index => {
            let summary = run_index(&ctx, now).map_err(format_err)?;
            print_index(&summary, parsed.options.json)?;
        }
        Command::Agenda => {
            let out = run_agenda(&ctx, today, now).map_err(format_err)?;
            print_agenda(&out, parsed.options.json)?;
        }
        Command::Backlinks { file } => {
            let out = run_backlinks(&ctx, &file).map_err(format_err)?;
            print_backlinks(&out, parsed.options.json)?;
        }
        Command::Mv { src, dst } => {
            let out = run_mv(&ctx, &src, &dst).map_err(format_err)?;
            print_mv(&out, parsed.options.json)?;
        }
        Command::Done { target } => {
            let out = run_done(&ctx, &target, today).map_err(format_err)?;
            print_done(&out, parsed.options.json)?;
        }
    }
    Ok(())
}

fn format_err(err: CliError) -> String {
    err.to_string()
}

fn print_json<T: serde::Serialize>(value: &T) -> Result<(), String> {
    let text = serde_json::to_string_pretty(value).map_err(|e| e.to_string())?;
    println!("{text}");
    Ok(())
}

fn print_index(summary: &IndexSummary, json: bool) -> Result<(), String> {
    if json {
        return print_json(summary);
    }
    println!(
        "Indexed {} notes, {} tasks, {} links",
        summary.notes, summary.tasks, summary.links
    );
    Ok(())
}

fn format_agenda_item(item: &AgendaItem) -> String {
    let mut parts = Vec::new();
    if let Some(priority) = &item.priority {
        parts.push(format!("!{priority}"));
    }
    parts.push(item.text.clone());
    if let Some(days) = item.scheduled_days_ago {
        parts.push(format!("(Scheduled {days}d ago)"));
    }
    if let Some(due) = &item.due {
        parts.push(format!("@due({due})"));
    }
    if let Some(sched) = &item.sched {
        parts.push(format!("@sched({sched})"));
    }
    parts.push(format!("[{}:{}]", item.file, item.line));
    parts.join(" ")
}

fn print_agenda(out: &AgendaOutput, json: bool) -> Result<(), String> {
    if json {
        return print_json(out);
    }
    println!("Overdue");
    for item in &out.overdue {
        println!("  - [ ] {}", format_agenda_item(item));
    }
    println!("Today");
    for item in &out.today_tasks {
        println!("  - [ ] {}", format_agenda_item(item));
    }
    println!("Upcoming");
    for group in &out.upcoming {
        println!("  {}", group.date);
        for item in &group.tasks {
            println!("    - [ ] {}", format_agenda_item(item));
        }
    }
    println!("Inbox");
    for item in &out.inbox {
        println!("  - [ ] {}", format_agenda_item(item));
    }
    Ok(())
}

fn print_backlinks(out: &BacklinksOutput, json: bool) -> Result<(), String> {
    if json {
        return print_json(out);
    }
    for hit in &out.backlinks {
        println!("{}", hit.source);
    }
    Ok(())
}

fn print_mv(out: &MoveOutput, json: bool) -> Result<(), String> {
    if json {
        return print_json(out);
    }
    println!(
        "Updated {} links in {} files",
        out.updated_links, out.updated_files
    );
    Ok(())
}

fn print_done(out: &DoneOutput, json: bool) -> Result<(), String> {
    if json {
        return print_json(out);
    }
    if out.repeated {
        let next = out
            .next_sched
            .as_deref()
            .or(out.next_due.as_deref())
            .unwrap_or("unknown");
        println!("Advanced {}:{} -> {next}", out.file, out.line);
    } else {
        println!("Completed {}:{}", out.file, out.line);
    }
    Ok(())
}
