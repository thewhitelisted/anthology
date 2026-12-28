use std::path::PathBuf;

use anthology_vault::dates::parse_date;
use jiff::civil::Date;
use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Options {
    pub vault: PathBuf,
    pub today: Option<Date>,
    pub json: bool,
    pub db: Option<PathBuf>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            vault: PathBuf::from("."),
            today: None,
            json: false,
            db: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskTarget {
    pub file: PathBuf,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    Help,
    Index,
    Agenda,
    Backlinks { file: PathBuf },
    Mv { src: PathBuf, dst: PathBuf },
    Done { target: TaskTarget },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedArgs {
    pub options: Options,
    pub command: Command,
}

#[derive(Debug, Error)]
pub enum ArgError {
    #[error("missing value for {0}")]
    MissingValue(&'static str),
    #[error("invalid date for --today: {0} (expected YYYY-MM-DD)")]
    InvalidDate(String),
    #[error("unknown option: {0}")]
    UnknownOption(String),
    #[error("unknown command: {0}")]
    UnknownCommand(String),
    #[error("{0}")]
    Usage(&'static str),
    #[error("invalid task target '{0}' (expected <file>:<line> with 1-based line number)")]
    InvalidTaskTarget(String),
}

pub const USAGE: &str = "\
usage: anthology <command> [options]

Commands:
  index                     Build or update the vault SQLite index
  agenda                    Show Overdue, Today, Upcoming, and Inbox tasks
  backlinks <file>          List notes that link to <file>
  mv <src> <dst>            Move <src> to <dst> and rewrite vault links
  done <file>:<line>        Complete (or advance repeating) task at <file>:<line>

Options:
  --vault <dir>             Vault directory (default: current directory)
  --today <YYYY-MM-DD>      Override today's date
  --json                    Emit structured JSON output
  --db <path>               Override SQLite index path
  -h, --help                Show this help message";

pub fn parse_task_target(raw: &str) -> Result<TaskTarget, ArgError> {
    let Some((file, line_str)) = raw.rsplit_once(':') else {
        return Err(ArgError::InvalidTaskTarget(raw.to_owned()));
    };
    if file.is_empty() {
        return Err(ArgError::InvalidTaskTarget(raw.to_owned()));
    }
    let line = line_str
        .parse::<usize>()
        .ok()
        .filter(|&n| n >= 1)
        .ok_or_else(|| ArgError::InvalidTaskTarget(raw.to_owned()))?;
    Ok(TaskTarget {
        file: PathBuf::from(file),
        line,
    })
}

pub fn parse_args<I>(iter: I) -> Result<ParsedArgs, ArgError>
where
    I: IntoIterator<Item = String>,
{
    let mut options = Options::default();
    let mut positionals: Vec<String> = Vec::new();
    let mut iter = iter.into_iter();
    let mut after_double_dash = false;

    while let Some(arg) = iter.next() {
        if after_double_dash {
            positionals.push(arg);
            continue;
        }
        match arg.as_str() {
            "--" => after_double_dash = true,
            "-h" | "--help" => {
                return Ok(ParsedArgs {
                    options,
                    command: Command::Help,
                });
            }
            "--json" => options.json = true,
            "--vault" => {
                let value = iter.next().ok_or(ArgError::MissingValue("--vault"))?;
                options.vault = PathBuf::from(value);
            }
            "--today" => {
                let value = iter.next().ok_or(ArgError::MissingValue("--today"))?;
                let date = parse_date(&value).map_err(|_| ArgError::InvalidDate(value))?;
                options.today = Some(date);
            }
            "--db" => {
                let value = iter.next().ok_or(ArgError::MissingValue("--db"))?;
                options.db = Some(PathBuf::from(value));
            }
            other if other.starts_with("--vault=") => {
                options.vault = PathBuf::from(&other["--vault=".len()..]);
            }
            other if other.starts_with("--today=") => {
                let raw = &other["--today=".len()..];
                let date = parse_date(raw).map_err(|_| ArgError::InvalidDate(raw.to_owned()))?;
                options.today = Some(date);
            }
            other if other.starts_with("--db=") => {
                options.db = Some(PathBuf::from(&other["--db=".len()..]));
            }
            other if other.starts_with('-') => {
                return Err(ArgError::UnknownOption(other.to_owned()));
            }
            _ => positionals.push(arg),
        }
    }

    let Some((cmd, rest)) = positionals.split_first() else {
        return Err(ArgError::Usage(USAGE));
    };

    let command = match cmd.as_str() {
        "help" => Command::Help,
        "index" => {
            if !rest.is_empty() {
                return Err(ArgError::Usage(
                    "usage: anthology index [--vault <dir>] [--json]",
                ));
            }
            Command::Index
        }
        "agenda" => {
            if !rest.is_empty() {
                return Err(ArgError::Usage(
                    "usage: anthology agenda [--vault <dir>] [--today YYYY-MM-DD] [--json]",
                ));
            }
            Command::Agenda
        }
        "backlinks" => {
            let [file] = rest else {
                return Err(ArgError::Usage(
                    "usage: anthology backlinks <file> [--vault <dir>] [--json]",
                ));
            };
            Command::Backlinks {
                file: PathBuf::from(file),
            }
        }
        "mv" => {
            let [src, dst] = rest else {
                return Err(ArgError::Usage(
                    "usage: anthology mv <src> <dst> [--vault <dir>] [--json]",
                ));
            };
            Command::Mv {
                src: PathBuf::from(src),
                dst: PathBuf::from(dst),
            }
        }
        "done" => {
            let [raw_target] = rest else {
                return Err(ArgError::Usage(
                    "usage: anthology done <file>:<line> [--vault <dir>] [--today YYYY-MM-DD] [--json]",
                ));
            };
            Command::Done {
                target: parse_task_target(raw_target)?,
            }
        }
        other => return Err(ArgError::UnknownCommand(other.to_owned())),
    };

    Ok(ParsedArgs { options, command })
}
