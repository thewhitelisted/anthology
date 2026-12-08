use std::ffi::OsString;
use std::path::PathBuf;

use anthology_vault::dates::parse_date;
use jiff::civil::Date;
use thiserror::Error;

use crate::Config;

pub const USAGE: &str = "usage: gen-vault --out <dir> --notes <N> --tasks <M> --seed <S> \
[--today YYYY-MM-DD] [--links-per-note <K>] [--hub-inbound <H>] [--force]

  --out             directory to write; created if missing; must be empty unless --force
  --notes           number of notes (1..=1000000)
  --tasks           number of task lines spread across the notes (0..=5000000)
  --seed            u64 seed; the same arguments always write byte-identical files
  --today           date that task dates are placed around (default 2026-12-01)
  --links-per-note  mean outgoing links per note, drawn uniformly from 0..=2K (0..=1000, default 5)
  --hub-inbound     extra links from distinct notes into the most-linked note (default 200);
                    any whole number is accepted, and it is capped at notes - 1
  --force           write into a non-empty directory, overwriting files with the same names

  Total links are bounded by notes x (2K + 1) + min(H, notes - 1), which must be at most 12000000.
  Arguments must be valid UTF-8.";

pub const DEFAULT_TODAY: Date = jiff::civil::date(2026, 12, 1);
pub const DEFAULT_LINKS_PER_NOTE: usize = 5;
pub const DEFAULT_HUB_INBOUND: usize = 200;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Args {
    pub out: PathBuf,
    pub force: bool,
    pub config: Config,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum UsageError {
    #[error("help requested")]
    Help,
    #[error("unknown argument {0:?}")]
    Unknown(String),
    #[error("--out must not be empty")]
    EmptyOut,
    #[error("{0} needs a value")]
    MissingValue(String),
    #[error("{flag} expects a whole number, got {value:?}")]
    NotANumber { flag: String, value: String },
    #[error("--today expects YYYY-MM-DD, got {0:?}")]
    BadToday(String),
    #[error("{0} was given more than once")]
    Repeated(String),
    #[error("missing required {0}")]
    Missing(&'static str),
    #[error("argument {0:?} is not valid UTF-8")]
    NotUtf8(String),
}

pub fn utf8_args<I: IntoIterator<Item = OsString>>(args: I) -> Result<Vec<String>, UsageError> {
    args.into_iter()
        .map(|arg| {
            arg.into_string()
                .map_err(|arg| UsageError::NotUtf8(arg.to_string_lossy().into_owned()))
        })
        .collect()
}

fn number<T: std::str::FromStr>(flag: &str, value: &str) -> Result<T, UsageError> {
    if !value.bytes().all(|b| b.is_ascii_digit()) {
        return Err(UsageError::NotANumber {
            flag: flag.to_owned(),
            value: value.to_owned(),
        });
    }
    value.parse().map_err(|_| UsageError::NotANumber {
        flag: flag.to_owned(),
        value: value.to_owned(),
    })
}

fn set<T>(slot: &mut Option<T>, flag: &str, value: T) -> Result<(), UsageError> {
    if slot.replace(value).is_some() {
        return Err(UsageError::Repeated(flag.to_owned()));
    }
    Ok(())
}

pub fn parse_args<I: IntoIterator<Item = String>>(args: I) -> Result<Args, UsageError> {
    let mut out = None;
    let mut notes = None;
    let mut tasks = None;
    let mut seed = None;
    let mut today = None;
    let mut links_per_note = None;
    let mut hub_inbound = None;
    let mut force = false;
    let mut args = args.into_iter();
    while let Some(flag) = args.next() {
        if flag == "--help" || flag == "-h" {
            return Err(UsageError::Help);
        }
        if flag == "--force" {
            if force {
                return Err(UsageError::Repeated(flag));
            }
            force = true;
            continue;
        }
        let known = [
            "--out",
            "--notes",
            "--tasks",
            "--seed",
            "--today",
            "--links-per-note",
            "--hub-inbound",
        ];
        if !known.contains(&flag.as_str()) {
            return Err(UsageError::Unknown(flag));
        }
        let value = args
            .next()
            .ok_or_else(|| UsageError::MissingValue(flag.clone()))?;
        match flag.as_str() {
            "--out" if value.is_empty() => return Err(UsageError::EmptyOut),
            "--out" => set(&mut out, &flag, PathBuf::from(&value))?,
            "--notes" => set(&mut notes, &flag, number(&flag, &value)?)?,
            "--tasks" => set(&mut tasks, &flag, number(&flag, &value)?)?,
            "--seed" => set(&mut seed, &flag, number(&flag, &value)?)?,
            "--today" => set(
                &mut today,
                &flag,
                parse_date(&value).map_err(|_| UsageError::BadToday(value.clone()))?,
            )?,
            "--links-per-note" => set(&mut links_per_note, &flag, number(&flag, &value)?)?,
            _ => set(&mut hub_inbound, &flag, number(&flag, &value)?)?,
        }
    }
    Ok(Args {
        out: out.ok_or(UsageError::Missing("--out"))?,
        force,
        config: Config {
            notes: notes.ok_or(UsageError::Missing("--notes"))?,
            tasks: tasks.ok_or(UsageError::Missing("--tasks"))?,
            seed: seed.ok_or(UsageError::Missing("--seed"))?,
            today: today.unwrap_or(DEFAULT_TODAY),
            links_per_note: links_per_note.unwrap_or(DEFAULT_LINKS_PER_NOTE),
            hub_inbound: hub_inbound.unwrap_or(DEFAULT_HUB_INBOUND),
        },
    })
}
