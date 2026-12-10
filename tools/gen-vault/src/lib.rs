pub mod cli;

use std::fs;
use std::io;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};

use anthology_vault::dates::{Interval, RepeatRule, Unit, format_date};
use jiff::Span;
use jiff::civil::Date;
use thiserror::Error;

pub const MAX_NOTES: usize = 1_000_000;
pub const MAX_TASKS: usize = 5_000_000;
pub const MAX_LINKS_PER_NOTE: usize = 1000;
pub const MAX_TOTAL_LINKS: usize = 12_000_000;
pub const MAX_OFFSET_DAYS: i64 = 400;
const NOTES_PER_FOLDER: usize = 50;
const MAX_FOLDER_DEPTH: usize = 3;
const NASTY_PER_MILLE: u64 = 20;
const ZIPF_SCALE: u64 = 1_000_000_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    pub notes: usize,
    pub tasks: usize,
    pub seed: u64,
    pub today: Date,
    pub links_per_note: usize,
    pub hub_inbound: usize,
}

#[derive(Debug, Error)]
pub enum GenError {
    #[error("--notes must be at least 1")]
    NoNotes,
    #[error("--notes must be at most {MAX_NOTES}, got {0}")]
    TooManyNotes(usize),
    #[error("--tasks must be at most {MAX_TASKS}, got {0}")]
    TooManyTasks(usize),
    #[error("--links-per-note must be at most {MAX_LINKS_PER_NOTE}, got {0}")]
    TooManyLinks(usize),
    #[error(
        "these arguments allow up to {0} links (notes x (2 x links-per-note + 1) + min(hub-inbound, notes - 1)); the maximum is {MAX_TOTAL_LINKS}"
    )]
    TooManyTotalLinks(usize),
    #[error(
        "--today {0} is too close to 0000-01-01 or 9999-12-31: generated dates reach {MAX_OFFSET_DAYS} days either side"
    )]
    TodayOutOfRange(String),
    #[error("{0} is not empty; pass --force to write into it anyway")]
    NotEmpty(PathBuf),
    #[error("{0} exists and is not a directory")]
    NotADirectory(PathBuf),
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Nasty {
    DollarInCode,
    DollarAmounts,
    EscapedDollar,
    TokenInMath,
    GtInPath,
    Crlf,
    NfdName,
}

pub const NASTY_KINDS: [Nasty; 7] = [
    Nasty::DollarInCode,
    Nasty::DollarAmounts,
    Nasty::EscapedDollar,
    Nasty::TokenInMath,
    Nasty::GtInPath,
    Nasty::Crlf,
    Nasty::NfdName,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TaskKind {
    Overdue,
    Today,
    MissedScheduled,
    Upcoming,
    Inbox,
    Done,
    Cancelled,
}

pub const TASK_KINDS: [TaskKind; 7] = [
    TaskKind::Overdue,
    TaskKind::Today,
    TaskKind::MissedScheduled,
    TaskKind::Upcoming,
    TaskKind::Inbox,
    TaskKind::Done,
    TaskKind::Cancelled,
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Note {
    pub path: String,
    pub title: String,
    pub nasty: Option<Nasty>,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub source: usize,
    pub target: usize,
    pub destination: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskRecord {
    pub note: usize,
    pub kind: TaskKind,
    pub line: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vault {
    pub folders: Vec<String>,
    pub notes: Vec<Note>,
    pub links: Vec<Link>,
    pub tasks: Vec<TaskRecord>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Summary {
    pub notes: usize,
    pub tasks: usize,
    pub links: usize,
    pub folders: usize,
    pub bytes: u64,
    pub max_inbound: usize,
}

impl Vault {
    pub fn inbound_counts(&self) -> Vec<usize> {
        let mut counts = vec![0; self.notes.len()];
        for link in &self.links {
            counts[link.target] += 1;
        }
        counts
    }

    pub fn summary(&self) -> Summary {
        Summary {
            notes: self.notes.len(),
            tasks: self.tasks.len(),
            links: self.links.len(),
            folders: self.folders.len(),
            bytes: self.notes.iter().map(|note| note.text.len() as u64).sum(),
            max_inbound: self.inbound_counts().into_iter().max().unwrap_or(0),
        }
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below_u64(&mut self, bound: u64) -> u64 {
        ((u128::from(self.next()) * u128::from(bound)) >> 64) as u64
    }

    fn below(&mut self, bound: usize) -> usize {
        self.below_u64(bound as u64) as usize
    }

    fn chance(&mut self, per_mille: u64) -> bool {
        self.below_u64(1000) < per_mille
    }

    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + self.below_u64((high - low + 1) as u64) as i64
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
    }
}

struct Zipf {
    order: Vec<usize>,
    cumulative: Vec<u64>,
}

impl Zipf {
    fn new(rng: &mut Rng, size: usize) -> Zipf {
        let mut order: Vec<usize> = (0..size).collect();
        rng.shuffle(&mut order);
        let mut total = 0u64;
        let cumulative = (0..size as u64)
            .map(|rank| {
                total += (ZIPF_SCALE / (rank + 1)).max(1);
                total
            })
            .collect();
        Zipf { order, cumulative }
    }

    fn sample_rank(&self, rng: &mut Rng) -> usize {
        let total = self.cumulative[self.cumulative.len() - 1];
        let x = rng.below_u64(total);
        self.cumulative.partition_point(|&c| c <= x)
    }

    fn sample(&self, rng: &mut Rng) -> usize {
        self.order[self.sample_rank(rng)]
    }
}

const FOLDER_WORDS: &[&str] = &[
    "Projects", "Areas", "Archive", "Reading", "Lectures", "Research", "Journal", "Ideas",
    "Meetings", "Courses",
];
const NFD_FOLDER: &str = "Re\u{301}sume\u{301}s";
const TITLE_WORDS: &[&str] = &[
    "storage", "engine", "spectral", "graph", "lemma", "proof", "design", "review", "budget",
    "kernel", "parser", "rope", "agenda", "measure", "integral", "notes", "plan", "draft",
    "theory", "markov", "chain", "cache", "index", "latency", "vector", "field",
];
const PROSE_WORDS: &[&str] = &[
    "the",
    "a",
    "of",
    "and",
    "to",
    "in",
    "we",
    "show",
    "that",
    "every",
    "bounded",
    "sequence",
    "has",
    "convergent",
    "subsequence",
    "this",
    "note",
    "covers",
    "why",
    "index",
    "stays",
    "fast",
    "under",
    "load",
    "see",
    "also",
    "follows",
    "from",
    "argument",
    "above",
];
const TAGS: &[&str] = &[
    "ml",
    "project/alpha",
    "project/beta",
    "deep-work",
    "reading",
    "caf\u{e9}",
    "admin",
    "q4_review",
    "math",
    "errands",
];
const INLINE_MATH: &[&str] = &[
    "$x^2 + y^2 = z^2$",
    "$\\sum_{i=1}^{n} x_i \\le C$",
    "$\\mathbb{E}[X] = \\mu$",
    "$\\frac{a}{b}$",
    "$\\operatorname{rank}(A) = r$",
];
const DISPLAY_MATH: &[&str] = &[
    "\\int_0^1 f(x)\\,dx = F(1) - F(0)",
    "\\begin{pmatrix} a & b \\\\ c & d \\end{pmatrix}",
    "\\mathcal{L}(\\theta) = \\sum_i \\log p(x_i \\mid \\theta)",
];

fn shift(today: Date, days: i64) -> Date {
    today
        .checked_add(Span::new().days(days))
        .expect("generate checks that today ± MAX_OFFSET_DAYS stays in range and every offset is within that bound")
}

fn today_in_range(today: Date) -> bool {
    let span = Span::new().days(MAX_OFFSET_DAYS);
    let low = today.checked_sub(span).ok().is_some_and(|d| d.year() >= 0);
    let high = today
        .checked_add(span)
        .ok()
        .is_some_and(|d| d.year() <= 9999);
    low && high
}

pub fn escape_destination(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for c in path.chars() {
        if matches!(c, '<' | '>' | '\\') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

fn escape_label(label: &str) -> String {
    let mut out = String::with_capacity(label.len());
    for c in label.chars() {
        if matches!(c, '[' | ']' | '\\') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

fn folder_of(path: &str) -> &str {
    path.rfind('/').map_or("", |i| &path[..i])
}

pub fn relative_path(from_note: &str, to_note: &str) -> String {
    let from: Vec<&str> = folder_of(from_note)
        .split('/')
        .filter(|c| !c.is_empty())
        .collect();
    let to: Vec<&str> = to_note.split('/').collect();
    let to_folder = &to[..to.len() - 1];
    let common = from
        .iter()
        .zip(to_folder)
        .take_while(|(a, b)| a == b)
        .count();
    let mut parts: Vec<&str> = vec![".."; from.len() - common];
    parts.extend_from_slice(&to[common..]);
    parts.join("/")
}

fn folder_depth(folder: &str) -> usize {
    if folder.is_empty() {
        0
    } else {
        folder.split('/').count()
    }
}

fn make_folders(rng: &mut Rng, count: usize) -> Vec<String> {
    let mut folders = vec![String::new()];
    for k in 1..count {
        let mut parent = folders[rng.below(k)].clone();
        if folder_depth(&parent) >= MAX_FOLDER_DEPTH {
            parent.clear();
        }
        let word = if rng.chance(25) {
            NFD_FOLDER
        } else {
            rng.pick(FOLDER_WORDS)
        };
        let name = format!("{word} {k}");
        folders.push(if parent.is_empty() {
            name
        } else {
            format!("{parent}/{name}")
        });
    }
    folders
}

fn make_title(rng: &mut Rng, index: usize, nasty: Option<Nasty>) -> String {
    match nasty {
        Some(Nasty::GtInPath) => format!("Inputs > outputs {index}"),
        Some(Nasty::NfdName) => format!("Cafe\u{301} notes {index}"),
        _ => {
            let first = rng.pick(TITLE_WORDS);
            let second = rng.pick(TITLE_WORDS);
            let mut title = format!("{first} {second} {index}");
            title[..1].make_ascii_uppercase();
            title
        }
    }
}

fn sentence(rng: &mut Rng, words: usize) -> String {
    let mut out = String::new();
    for i in 0..words {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(rng.pick(PROSE_WORDS));
    }
    out[..1].make_ascii_uppercase();
    out.push('.');
    out
}

fn interval(rng: &mut Rng) -> Interval {
    let count = *rng.pick(&[1u32, 1, 1, 2, 2, 3, 4, 10, 14]);
    let unit = *rng.pick(&[Unit::Day, Unit::Week, Unit::Week, Unit::Month, Unit::Year]);
    Interval {
        count: NonZeroU32::new(count).expect("every count in the table is non-zero"),
        unit,
    }
}

fn pick_kind(rng: &mut Rng) -> TaskKind {
    match rng.below_u64(100) {
        0..15 => TaskKind::Done,
        15..20 => TaskKind::Cancelled,
        20..30 => TaskKind::Overdue,
        30..40 => TaskKind::Today,
        40..45 => TaskKind::MissedScheduled,
        45..80 => TaskKind::Upcoming,
        _ => TaskKind::Inbox,
    }
}

fn task_dates(rng: &mut Rng, kind: TaskKind, today: Date) -> (Option<Date>, Option<Date>) {
    match kind {
        TaskKind::Overdue => {
            let due = shift(today, -rng.between(1, 60));
            let sched = rng.chance(500).then(|| shift(due, -rng.between(0, 14)));
            (sched, Some(due))
        }
        TaskKind::Today => {
            if rng.chance(500) {
                let due = rng.chance(400).then(|| shift(today, rng.between(0, 30)));
                (Some(today), due)
            } else {
                (None, Some(today))
            }
        }
        TaskKind::MissedScheduled => {
            let sched = shift(today, -rng.between(1, 30));
            let due = rng.chance(500).then(|| shift(today, rng.between(0, 30)));
            (Some(sched), due)
        }
        TaskKind::Upcoming => {
            if rng.chance(300) {
                (None, Some(shift(today, rng.between(1, 120))))
            } else {
                let sched = shift(today, rng.between(1, 120));
                let due = rng.chance(400).then(|| shift(sched, rng.between(0, 14)));
                (Some(sched), due)
            }
        }
        TaskKind::Inbox => (None, None),
        TaskKind::Done | TaskKind::Cancelled => {
            let sched = rng.chance(500).then(|| shift(today, rng.between(-60, 60)));
            let due = rng.chance(300).then(|| shift(today, rng.between(-60, 60)));
            (sched, due)
        }
    }
}

fn task_line(rng: &mut Rng, kind: TaskKind, today: Date) -> String {
    let state = match kind {
        TaskKind::Done => "x",
        TaskKind::Cancelled => "-",
        _ => " ",
    };
    let (sched, due) = task_dates(rng, kind, today);
    let mut tokens: Vec<String> = Vec::new();
    if let Some(sched) = sched {
        tokens.push(format!("@sched({})", format_date(sched)));
    }
    if let Some(due) = due {
        tokens.push(format!("@due({})", format_date(due)));
    }
    let dated = sched.is_some() || due.is_some();
    if (dated && rng.chance(200)) || (!dated && rng.chance(50)) {
        let rule = if !dated || rng.chance(200) {
            RepeatRule::After(interval(rng))
        } else {
            RepeatRule::Every(interval(rng))
        };
        tokens.push(rule.to_string());
    }
    match rng.below_u64(100) {
        0..10 => tokens.push("!high".to_owned()),
        10..25 => tokens.push("!med".to_owned()),
        25..35 => tokens.push("!low".to_owned()),
        _ => {}
    }
    for _ in 0..rng.below(3) {
        tokens.push(format!("#{}", rng.pick(TAGS)));
    }
    rng.shuffle(&mut tokens);
    let words = rng.between(2, 7) as usize;
    let mut text = sentence(rng, words);
    text.pop();
    let mut line = format!("- [{state}] {text}");
    for token in tokens {
        line.push(' ');
        line.push_str(&token);
    }
    line
}

fn frontmatter(rng: &mut Rng, index: usize, lines: &mut Vec<String>) {
    lines.push("---".to_owned());
    let a = rng.pick(TAGS);
    let b = rng.pick(TAGS);
    match rng.below(3) {
        0 => lines.push(format!("tags: [{a}, {b}]")),
        1 => lines.push(format!("tags: {a}, {b}")),
        _ => {
            lines.push("tags:".to_owned());
            lines.push(format!("  - {a}"));
            lines.push(format!("  - {b}"));
        }
    }
    if rng.chance(300) {
        lines.push(format!("aliases: [Alias {index}]"));
    }
    lines.push("---".to_owned());
}

fn nasty_lines(nasty: Nasty, lines: &mut Vec<String>) {
    match nasty {
        Nasty::DollarInCode => {
            lines.push("Run `echo $PATH` before the build.".to_owned());
            lines.push("```sh".to_owned());
            lines.push("echo \"$HOME costs $5 and $6\"".to_owned());
            lines.push("```".to_owned());
        }
        Nasty::DollarAmounts => lines.push("Lunch was $5 and $6 for coffee.".to_owned()),
        Nasty::EscapedDollar => {
            lines.push("The fee is \\$10, not math, and \\$x\\$ stays literal.".to_owned())
        }
        Nasty::TokenInMath => {
            lines.push("Inline $@due(2026-01-01) + !high$ is math, not a token.".to_owned());
            lines.push("$$".to_owned());
            lines.push("@sched(2026-01-01) \\; \\#tag".to_owned());
            lines.push("$$".to_owned());
        }
        Nasty::GtInPath | Nasty::Crlf | Nasty::NfdName => {}
    }
}

struct NoteBody<'a> {
    index: usize,
    title: &'a str,
    nasty: Option<Nasty>,
    links: &'a [String],
    tasks: &'a [String],
}

fn render_note(rng: &mut Rng, body: &NoteBody<'_>) -> String {
    let mut lines: Vec<String> = Vec::new();
    if rng.chance(700) {
        frontmatter(rng, body.index, &mut lines);
    }
    lines.push(format!("# {}", body.title));
    lines.push(String::new());
    let words = rng.between(8, 20) as usize;
    lines.push(sentence(rng, words));
    for chunk in body.links.chunks(3) {
        lines.push(String::new());
        if rng.chance(300) {
            for link in chunk {
                lines.push(format!("- {link}"));
            }
        } else {
            let words = rng.between(4, 10) as usize;
            let mut paragraph = sentence(rng, words);
            for link in chunk {
                paragraph.push_str(" See ");
                paragraph.push_str(link);
                paragraph.push('.');
            }
            lines.push(paragraph);
        }
    }
    if rng.chance(400) {
        lines.push(String::new());
        lines.push(format!("The key step is {}.", rng.pick(INLINE_MATH)));
    }
    if rng.chance(200) {
        lines.push(String::new());
        lines.push("$$".to_owned());
        lines.push((*rng.pick(DISPLAY_MATH)).to_owned());
        lines.push("$$".to_owned());
    }
    if rng.chance(150) {
        lines.push(String::new());
        lines.push("```rust".to_owned());
        lines.push("fn main() {".to_owned());
        lines.push("    println!(\"index ready\");".to_owned());
        lines.push("}".to_owned());
        lines.push("```".to_owned());
    }
    if let Some(nasty) = body.nasty {
        lines.push(String::new());
        nasty_lines(nasty, &mut lines);
    }
    if !body.tasks.is_empty() {
        lines.push(String::new());
        lines.push("## Tasks".to_owned());
        lines.push(String::new());
        for (i, task) in body.tasks.iter().enumerate() {
            if i > 0 && rng.chance(150) {
                lines.push(format!("  {task}"));
            } else {
                lines.push(task.clone());
            }
        }
    }
    lines.push(String::new());
    lines.push("## Notes".to_owned());
    lines.push(String::new());
    let words = rng.between(10, 30) as usize;
    lines.push(sentence(rng, words));
    let eol = if body.nasty == Some(Nasty::Crlf) {
        "\r\n"
    } else {
        "\n"
    };
    let mut text = lines.join(eol);
    text.push_str(eol);
    text
}

pub fn link_bound(config: &Config) -> usize {
    let per_note = config.links_per_note.saturating_mul(2).saturating_add(1);
    config
        .notes
        .saturating_mul(per_note)
        .saturating_add(config.hub_inbound.min(config.notes.saturating_sub(1)))
}

pub fn validate(config: &Config) -> Result<(), GenError> {
    if config.notes == 0 {
        return Err(GenError::NoNotes);
    }
    if config.notes > MAX_NOTES {
        return Err(GenError::TooManyNotes(config.notes));
    }
    if config.tasks > MAX_TASKS {
        return Err(GenError::TooManyTasks(config.tasks));
    }
    if config.links_per_note > MAX_LINKS_PER_NOTE {
        return Err(GenError::TooManyLinks(config.links_per_note));
    }
    let bound = link_bound(config);
    if bound > MAX_TOTAL_LINKS {
        return Err(GenError::TooManyTotalLinks(bound));
    }
    if !today_in_range(config.today) {
        return Err(GenError::TodayOutOfRange(format_date(config.today)));
    }
    Ok(())
}

pub fn generate(config: &Config) -> Result<Vault, GenError> {
    validate(config)?;
    let mut rng = Rng(config.seed);
    let n = config.notes;
    let folders = make_folders(&mut rng, (n / NOTES_PER_FOLDER).max(1));

    let nasty: Vec<Option<Nasty>> = (0..n)
        .map(|i| {
            if i < NASTY_KINDS.len() {
                Some(NASTY_KINDS[i])
            } else if rng.chance(NASTY_PER_MILLE) {
                Some(*rng.pick(&NASTY_KINDS))
            } else {
                None
            }
        })
        .collect();
    let mut titles = Vec::with_capacity(n);
    let mut paths = Vec::with_capacity(n);
    for (i, kind) in nasty.iter().enumerate() {
        let folder = rng.pick(&folders);
        let title = make_title(&mut rng, i, *kind);
        paths.push(if folder.is_empty() {
            format!("{title}.md")
        } else {
            format!("{folder}/{title}.md")
        });
        titles.push(title);
    }

    let mut targets: Vec<Vec<usize>> = vec![Vec::new(); n];
    if n > 1 {
        let link_zipf = Zipf::new(&mut rng, n);
        for (source, out) in targets.iter_mut().enumerate() {
            let count = rng.below(2 * config.links_per_note + 1);
            for _ in 0..count {
                let rank = link_zipf.sample_rank(&mut rng);
                let mut target = link_zipf.order[rank];
                if target == source {
                    target = link_zipf.order[(rank + 1) % n];
                }
                out.push(target);
            }
        }
        let hub = link_zipf.order[0];
        for source in (0..n).filter(|&s| s != hub).take(config.hub_inbound) {
            let at = rng.below(targets[source].len() + 1);
            targets[source].insert(at, hub);
        }
        for (target, kind) in nasty.iter().enumerate() {
            if matches!(kind, Some(Nasty::GtInPath | Nasty::NfdName)) {
                targets[(target + 1) % n].push(target);
            }
        }
    }

    let mut task_counts = vec![0usize; n];
    let task_zipf = Zipf::new(&mut rng, n);
    for _ in 0..config.tasks {
        let note = if rng.chance(500) {
            rng.below(n)
        } else {
            task_zipf.sample(&mut rng)
        };
        task_counts[note] += 1;
    }

    let mut notes = Vec::with_capacity(n);
    let mut links = Vec::new();
    let mut tasks = Vec::with_capacity(config.tasks);
    for i in 0..n {
        let mut rendered_links = Vec::with_capacity(targets[i].len());
        for &target in &targets[i] {
            let destination = escape_destination(&relative_path(&paths[i], &paths[target]));
            rendered_links.push(format!(
                "[{}](<{destination}>)",
                escape_label(&titles[target])
            ));
            links.push(Link {
                source: i,
                target,
                destination,
            });
        }
        let mut lines = Vec::with_capacity(task_counts[i]);
        for _ in 0..task_counts[i] {
            let kind = match TASK_KINDS.get(tasks.len()) {
                Some(kind) => *kind,
                None => pick_kind(&mut rng),
            };
            let line = task_line(&mut rng, kind, config.today);
            tasks.push(TaskRecord {
                note: i,
                kind,
                line: line.clone(),
            });
            lines.push(line);
        }
        let text = render_note(
            &mut rng,
            &NoteBody {
                index: i,
                title: &titles[i],
                nasty: nasty[i],
                links: &rendered_links,
                tasks: &lines,
            },
        );
        notes.push(Note {
            path: paths[i].clone(),
            title: titles[i].clone(),
            nasty: nasty[i],
            text,
        });
    }
    Ok(Vault {
        folders,
        notes,
        links,
        tasks,
    })
}

fn io_error(path: &Path) -> impl FnOnce(io::Error) -> GenError + '_ {
    move |source| GenError::Io {
        path: path.to_owned(),
        source,
    }
}

fn prepare_out_dir(out: &Path, force: bool) -> Result<(), GenError> {
    match fs::metadata(out) {
        Ok(meta) if !meta.is_dir() => Err(GenError::NotADirectory(out.to_owned())),
        Ok(_) => {
            let mut entries = fs::read_dir(out).map_err(io_error(out))?;
            if !force && entries.next().is_some() {
                return Err(GenError::NotEmpty(out.to_owned()));
            }
            Ok(())
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            fs::create_dir_all(out).map_err(io_error(out))?;
            match fs::metadata(out) {
                Ok(meta) if meta.is_dir() => Ok(()),
                Ok(_) => Err(GenError::NotADirectory(out.to_owned())),
                Err(error) => Err(io_error(out)(error)),
            }
        }
        Err(error) => Err(io_error(out)(error)),
    }
}

pub fn write_vault(vault: &Vault, out: &Path, force: bool) -> Result<(), GenError> {
    prepare_out_dir(out, force)?;
    for folder in vault.folders.iter().filter(|f| !f.is_empty()) {
        let dir = out.join(folder);
        fs::create_dir_all(&dir).map_err(io_error(&dir))?;
    }
    for note in &vault.notes {
        let path = out.join(&note.path);
        fs::write(&path, &note.text).map_err(io_error(&path))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Rng, sentence};

    #[test]
    fn between_covers_both_ends_only() {
        let mut rng = Rng(3);
        let draws: Vec<i64> = (0..5_000).map(|_| rng.between(-3, 3)).collect();
        assert_eq!(draws.iter().min(), Some(&-3));
        assert_eq!(draws.iter().max(), Some(&3));
        assert!((0..100).all(|_| rng.between(4, 4) == 4));
    }

    #[test]
    fn shuffle_permutes() {
        let mut rng = Rng(5);
        let mut items: Vec<usize> = (0..50).collect();
        rng.shuffle(&mut items);
        assert_ne!(items, (0..50).collect::<Vec<_>>());
        let mut sorted = items.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..50).collect::<Vec<_>>());
        let mut seen_last = [false; 3];
        for _ in 0..300 {
            let mut three = [0, 1, 2];
            rng.shuffle(&mut three);
            seen_last[three[2]] = true;
        }
        assert_eq!(seen_last, [true; 3]);
    }

    #[test]
    fn sentences_have_the_requested_words() {
        let mut rng = Rng(1);
        for words in 1..8 {
            let text = sentence(&mut rng, words);
            assert_eq!(text.split(' ').count(), words, "{text}");
            assert!(text.ends_with('.') && !text.ends_with(" ."));
            assert!(text.starts_with(|c: char| c.is_ascii_uppercase()), "{text}");
        }
    }

    #[test]
    fn rng_is_splitmix64() {
        let mut rng = Rng(0);
        assert_eq!(rng.next(), 0xE220_A839_7B1D_CDAF);
        assert_eq!(rng.next(), 0x6E78_9E6A_A1B9_65F4);
        assert_eq!(rng.next(), 0x06C4_5D18_8009_454F);
    }

    #[test]
    fn chance_bounds_are_exact() {
        let mut rng = Rng(7);
        assert!((0..20_000).all(|_| !rng.chance(0)));
        assert!((0..20_000).all(|_| rng.chance(1000)));
        let hits = (0..20_000).filter(|_| rng.chance(500)).count();
        assert!((9_000..11_000).contains(&hits), "{hits}");
    }
}
