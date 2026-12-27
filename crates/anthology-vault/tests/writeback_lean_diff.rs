use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Arc;

use anthology_parse::Span;
use anthology_vault::agenda::{Priority, TaskState};
use anthology_vault::agenda_index::{
    Action, AgendaIndex, Edit, Loc, Refusal, Row, TaskDate, VaultPath, WriteTicket,
};
use anthology_vault::dates::{RepeatRule, Unit, format_date};
use anthology_vault::index::{
    Change, Content, Env, Event, Index, Kind, Link, Meta, Msg, Name, Parsed as IndexParsed, Path,
    Report, View, Written as IndexWritten,
};
use anthology_vault::writeback::{
    Abort, FeedOp, Located, Mark, MarkKind, Outcome, Parsed, Request, TaskSyntax, Token, Verdict,
    body_of, entries_of_with_parser, feed_with_parser, follow_with_parser, is_blank, is_eol,
    locate, run_with_parser, stored_at, tasks_of_with_parser, wrote_of,
};
use jiff::civil::Date;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

fn to_hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn text_key_decimal(bytes: &[u8]) -> String {
    let mut digits: Vec<u32> = vec![1];
    for &b in bytes {
        let mut carry = u32::from(b);
        for d in &mut digits {
            let val = *d * 256 + carry;
            *d = val % 10;
            carry = val / 10;
        }
        while carry > 0 {
            digits.push(carry % 10);
            carry /= 10;
        }
    }
    digits
        .into_iter()
        .rev()
        .map(|d| char::from(b'0' + d as u8))
        .collect()
}

fn show_status(s: TaskState) -> &'static str {
    match s {
        TaskState::Open => "o",
        TaskState::Done => "d",
        TaskState::Cancelled => "c",
    }
}

fn show_prio(p: Option<Priority>) -> &'static str {
    match p {
        Some(Priority::High) => "h",
        Some(Priority::Med) => "m",
        Some(Priority::Low) => "l",
        None => "n",
    }
}

fn show_unit(u: Unit) -> &'static str {
    match u {
        Unit::Day => "d",
        Unit::Week => "w",
        Unit::Month => "m",
        Unit::Year => "y",
    }
}

fn show_rule(r: Option<RepeatRule>) -> String {
    match r {
        None => "-".to_owned(),
        Some(RepeatRule::Every(i)) => format!("e{}{}", i.count, show_unit(i.unit)),
        Some(RepeatRule::After(i)) => format!("a{}{}", i.count, show_unit(i.unit)),
    }
}

fn show_opt_date(d: Option<Date>) -> String {
    d.map_or_else(|| "-".to_owned(), format_date)
}

fn show_task(t: &Row) -> String {
    format!(
        "{}.{}.{}.{}.{}.{}.{}.{}.{}",
        t.loc.byte_offset,
        show_status(t.state),
        show_prio(t.priority),
        show_opt_date(t.dates.sched),
        show_opt_date(t.dates.due),
        show_rule(t.repeat),
        t.invalid_tokens,
        u8::from(t.repeat_past_max),
        text_key_decimal(t.text.as_bytes()),
    )
}

fn show_tasks(ts: &[Row]) -> String {
    if ts.is_empty() {
        "-".to_owned()
    } else {
        ts.iter().map(show_task).collect::<Vec<_>>().join(",")
    }
}

fn show_edit(e: Edit) -> String {
    format!("{}.{}.{}", e.start, e.old_len, e.new_len)
}

fn show_abort(a: Abort) -> &'static str {
    match a {
        Abort::NotUtf8 => "notUtf8",
        Abort::NotFound => "notFound",
        Abort::Ambiguous => "ambiguous",
        Abort::UnsafeEdit => "unsafeEdit",
    }
}

fn show_refusal(r: Refusal) -> &'static str {
    match r {
        Refusal::NotOnAgenda => "notOnAgenda",
        Refusal::RepeatPastMax => "repeatPastMax",
        Refusal::DeferPastMax => "deferPastMax",
        Refusal::NoSuchToken => "noSuchToken",
    }
}

fn show_verdict(v: &Verdict) -> String {
    match v {
        Verdict::Aborted(why) => format!("aborted:{}", show_abort(*why)),
        Verdict::Refused(why) => format!("refused:{}", show_refusal(*why)),
        Verdict::Written(w) => {
            let tasks: Vec<Row> = w.after.iter().map(|e| e.task.clone()).collect();
            format!(
                "written:{}:{}:{}",
                show_edit(w.edit),
                show_tasks(&tasks),
                w.receipt.offset
            )
        }
    }
}

fn show_outcome(o: &Outcome) -> String {
    format!(
        "{} | {} | {}",
        to_hex(&o.base),
        to_hex(&o.file),
        show_verdict(&o.verdict)
    )
}

fn show_located(loc: &Located) -> String {
    match loc {
        Located::Found(e) => format!("found:{}:{}", e.offset(), to_hex(&e.line)),
        Located::NotFound => "notFound".to_owned(),
        Located::Ambiguous => "ambiguous".to_owned(),
    }
}

fn show_feed_op(op: &FeedOp) -> String {
    match op {
        FeedOp::File { tasks, .. } => format!("file:1:{}", show_tasks(tasks)),
        FeedOp::ResolveOk {
            id, tasks, edit, ..
        } => format!("ok:{id}:1:{}:{}", show_edit(*edit), show_tasks(tasks)),
        FeedOp::ResolveFail { id } => format!("fail:{id}"),
    }
}

fn show_action(a: Action) -> String {
    match a {
        Action::Done => "done".to_owned(),
        Action::Cancel => "cancel".to_owned(),
        Action::Defer(d) => format!("defer:{}", format_date(d.get())),
        Action::DeferOneDay => "deferDay".to_owned(),
        Action::RemoveInvalidToken => "removeInvalid".to_owned(),
        Action::RemoveRepeatToken => "removeRepeat".to_owned(),
    }
}

fn is_space(c: u8) -> bool {
    is_blank(c) || is_eol(c)
}

fn is_letter(c: u8) -> bool {
    c.is_ascii_alphabetic()
}

fn is_word(c: u8) -> bool {
    is_letter(c) || c.is_ascii_digit() || matches!(c, b'-' | b'/' | b'_')
}

fn priority_at(pos: usize, rest: &[u8]) -> Option<(Span, Priority)> {
    let table: &[(&[u8], Priority)] = &[
        (b"!high", Priority::High),
        (b"!med", Priority::Med),
        (b"!low", Priority::Low),
    ];
    for &(pat, prio) in table {
        if rest.starts_with(pat) && rest.get(pat.len()).is_none_or(|&c| !is_word(c)) {
            return Some((Span::new(pos, pos + pat.len()), prio));
        }
    }
    None
}

fn token_at(pos: usize, rest: &[u8]) -> Option<Token> {
    if rest.first() != Some(&b'@') {
        return None;
    }
    let name_len = rest[1..]
        .iter()
        .take_while(|&&c| c.is_ascii_lowercase())
        .count();
    if name_len == 0 || rest.get(name_len + 1) != Some(&b'(') {
        return None;
    }
    let arg_len = rest[name_len + 2..]
        .iter()
        .take_while(|&&c| !is_eol(c) && c != b')')
        .count();
    if rest.get(name_len + arg_len + 2) != Some(&b')') {
        return None;
    }
    let name_stop = pos + 1 + name_len;
    Some(Token {
        span: Span::new(pos, name_stop + arg_len + 2),
        name: Span::new(pos + 1, name_stop),
        arg: Span::new(name_stop + 1, name_stop + 1 + arg_len),
    })
}

fn tag_at(pos: usize, rest: &[u8]) -> Option<Mark> {
    if rest.first() != Some(&b'#') {
        return None;
    }
    let name = &rest[1..1 + rest[1..].iter().take_while(|&&c| is_word(c)).count()];
    if name.iter().any(|&c| is_letter(c)) {
        Some(Mark {
            kind: MarkKind::Tag,
            spans: vec![
                Span::new(pos, pos + 1 + name.len()),
                Span::new(pos + 1, pos + 1 + name.len()),
            ],
        })
    } else {
        None
    }
}

fn spaces_in(rest: &[u8]) -> usize {
    rest.iter().take_while(|&&c| is_space(c)).count()
}

fn link_at(pos: usize, rest: &[u8]) -> Option<(Mark, usize)> {
    if rest.first() != Some(&b'[') {
        return None;
    }
    let label_len = rest[1..].iter().take_while(|&&c| c != b']').count();
    if rest.get(label_len + 2) != Some(&b'(') {
        return None;
    }
    let target = label_len + 3;
    let target_stop = target
        + rest
            .get(target..)
            .unwrap_or(&[])
            .iter()
            .take_while(|&&c| !is_space(c) && c != b')')
            .count();
    let next = target_stop + spaces_in(rest.get(target_stop..).unwrap_or(&[]));
    let quoted = target_stop < next && rest.get(next) == Some(&b'"');
    let title_len = rest
        .get(next + 1..)
        .unwrap_or(&[])
        .iter()
        .take_while(|&&c| c != b'"')
        .count();
    let title_stop = next + 1 + title_len;
    let close = if quoted {
        title_stop + 1 + spaces_in(rest.get(title_stop + 1..).unwrap_or(&[]))
    } else {
        next
    };
    if rest.get(close) == Some(&b')') {
        let mut spans = vec![
            Span::new(pos, pos + close + 1),
            Span::new(pos + 1, pos + 1 + label_len),
            Span::new(pos + target, pos + target_stop),
        ];
        if quoted {
            spans.push(Span::new(pos + next + 1, pos + title_stop));
        }
        Some((
            Mark {
                kind: MarkKind::Link,
                spans,
            },
            close + 1,
        ))
    } else {
        None
    }
}

fn code_at(pos: usize, rest: &[u8]) -> Option<Mark> {
    if rest.first() != Some(&b'`') {
        return None;
    }
    let body_len = rest[1..].iter().take_while(|&&c| c != b'`').count();
    if rest.get(body_len + 1) == Some(&b'`') {
        Some(Mark {
            kind: MarkKind::Code,
            spans: vec![
                Span::new(pos, pos + body_len + 2),
                Span::new(pos + 1, pos + body_len + 1),
            ],
        })
    } else {
        None
    }
}

fn math_at(pos: usize, rest: &[u8]) -> Option<Mark> {
    if rest.first() != Some(&b'$') {
        return None;
    }
    let body_len = rest[1..].iter().take_while(|&&c| c != b'$').count();
    let body = &rest[1..1 + body_len];
    if rest.get(body_len + 1) == Some(&b'$')
        && body.first().is_some_and(|&c| !is_space(c))
        && body.last().is_some_and(|&c| !is_space(c))
        && rest.get(body_len + 2).is_none_or(|&c| !c.is_ascii_digit())
    {
        Some(Mark {
            kind: MarkKind::Math,
            spans: vec![
                Span::new(pos, pos + body_len + 2),
                Span::new(pos + 1, pos + body_len + 1),
            ],
        })
    } else {
        None
    }
}

fn html_at(pos: usize, rest: &[u8]) -> Option<Mark> {
    if rest.first() != Some(&b'<') {
        return None;
    }
    let body_len = rest[1..].iter().take_while(|&&c| c != b'>').count();
    let body = &rest[1..1 + body_len];
    if rest.get(body_len + 1) == Some(&b'>')
        && body.first().is_some_and(|&c| is_letter(c))
        && body.iter().all(|&c| is_letter(c) || is_blank(c))
    {
        Some(Mark {
            kind: MarkKind::Html,
            spans: vec![Span::new(pos, pos + body_len + 2)],
        })
    } else {
        None
    }
}

struct Inlines {
    tokens: Vec<Token>,
    priorities: Vec<(Span, Priority)>,
    marks: Vec<Mark>,
}

fn scan_inline(tasks: bool, mut pos: usize, mut edge: bool, mut slice: &[u8]) -> Inlines {
    let mut out = Inlines {
        tokens: Vec::new(),
        priorities: Vec::new(),
        marks: Vec::new(),
    };
    while let Some(&c) = slice.first() {
        let plain = code_at(pos, slice)
            .or_else(|| math_at(pos, slice))
            .or_else(|| html_at(pos, slice))
            .or_else(|| if edge { tag_at(pos, slice) } else { None });
        let tok = if edge && tasks {
            token_at(pos, slice)
        } else {
            None
        };
        let prio = if edge && tasks {
            priority_at(pos, slice)
        } else {
            None
        };
        if let Some((m, len)) = link_at(pos, slice) {
            let label_end = slice[1..].iter().take_while(|&&b| b != b']').count();
            let label = scan_inline(tasks, pos + 1, false, &slice[1..1 + label_end]);
            out.marks.push(m);
            out.marks.extend(label.marks);
            out.tokens.extend(label.tokens);
            out.priorities.extend(label.priorities);
            let step = len.min(slice.len());
            edge = step == 1 && is_space(c);
            pos += step;
            slice = &slice[step..];
        } else if let Some(m) = plain {
            let stop = m.spans.first().map_or(pos + 1, |s| s.end);
            out.marks.push(m);
            let step = (stop - pos).min(slice.len());
            edge = step == 1 && is_space(c);
            pos += step;
            slice = &slice[step..];
        } else if let Some(t) = tok {
            let stop = t.span.end;
            out.tokens.push(t);
            let step = (stop - pos).min(slice.len());
            edge = step == 1 && is_space(c);
            pos += step;
            slice = &slice[step..];
        } else if let Some(p) = prio {
            let stop = p.0.end;
            out.priorities.push(p);
            let step = (stop - pos).min(slice.len());
            edge = step == 1 && is_space(c);
            pos += step;
            slice = &slice[step..];
        } else {
            edge = is_space(c);
            pos += 1;
            slice = &slice[1..];
        }
    }
    out
}

fn eol_length(rest: &[u8]) -> usize {
    if rest.starts_with(b"\r\n") {
        2
    } else if !rest.is_empty() {
        1
    } else {
        0
    }
}

fn task_mark(line: &[u8]) -> Option<(usize, TaskState)> {
    let indent = line
        .iter()
        .take_while(|&&c| is_blank(c) || c == b'>')
        .count();
    let rest = &line[indent..];
    if rest.len() >= 5 && rest[0] == b'-' && rest[1] == b' ' && rest[2] == b'[' && rest[4] == b']' {
        if rest.get(5).is_some_and(|&c| !is_blank(c)) {
            return None;
        }
        let st = match rest[3] {
            b' ' => TaskState::Open,
            b'x' | b'X' => TaskState::Done,
            b'-' => TaskState::Cancelled,
            _ => return None,
        };
        Some((indent + 2, st))
    } else {
        None
    }
}

fn paragraph_length(mut text: &[u8]) -> usize {
    let mut total = 0;
    loop {
        let line_len = text.iter().take_while(|&&c| !is_eol(c)).count();
        let rest = &text[line_len..];
        let eol = eol_length(rest);
        let next = &rest[eol..];
        let words = next.iter().skip_while(|&&c| is_blank(c)).copied().next();
        if next.starts_with(b"  ") && words.is_some_and(|c| !is_eol(c) && c != b'-') {
            total += line_len + eol;
            text = next;
        } else {
            return total + line_len;
        }
    }
}

fn examples_parse(mut text: &[u8]) -> Parsed {
    let mut pos = 0usize;
    let mut fenced = false;
    let mut tasks = Vec::new();
    let mut marks = Vec::new();
    while !text.is_empty() {
        let line_len = text.iter().take_while(|&&c| !is_eol(c)).count();
        let line = &text[..line_len];
        let rest = &text[line_len..];
        let eol = eol_length(rest);
        let after = line_len + eol;
        if line.starts_with(b"```") {
            fenced = !fenced;
            pos += after;
            text = &text[after..];
        } else if fenced {
            pos += after;
            text = &text[after..];
        } else if let Some((at, status)) = task_mark(line) {
            let len = paragraph_length(text);
            let inner = &text[at + 3..len];
            let found = scan_inline(true, pos + at + 3, true, inner);
            let skipped = len + eol_length(&text[len..]);
            tasks.push(TaskSyntax {
                checkbox: Span::new(pos + at, pos + at + 3),
                status,
                tokens: found.tokens,
                priorities: found.priorities,
            });
            marks.extend(found.marks);
            pos += skipped;
            text = &text[skipped..];
        } else {
            let found = scan_inline(false, pos, true, line);
            marks.extend(found.marks);
            pos += after;
            text = &text[after..];
        }
    }
    Parsed { tasks, marks }
}

struct ComposeEnv {
    vault_path: VaultPath,
}

impl Env for ComposeEnv {
    type Task = Row;

    fn fold(&self, name: &[u8]) -> Name {
        Name::from(name)
    }

    fn hidden(&self, _name: &[u8]) -> bool {
        false
    }

    fn note(&self, _name: &[u8]) -> bool {
        true
    }

    fn parse(&self, content: &[u8]) -> IndexParsed<Row> {
        IndexParsed {
            links: Vec::<Link>::new(),
            tasks: tasks_of_with_parser(&examples_parse, &self.vault_path, content),
        }
    }

    fn link_key(&self, _src: &Path, _link: &[u8]) -> Path {
        Arc::from(Vec::new())
    }

    fn resolve(&self, _src: &Path, _link: &[u8], _candidates: &[Path]) -> Option<Path> {
        None
    }
}

struct SingleView {
    path: Path,
    stat: Meta,
    content: Content,
}

impl View for SingleView {
    fn read(&self, path: &Path, expected: &Meta) -> Option<Content> {
        (path == &self.path && expected == &self.stat).then(|| self.content.clone())
    }
}

fn note_path() -> Path {
    Arc::from(vec![Name::from(&b"1"[..])])
}

fn note_stat(stamp: i128) -> Meta {
    Meta {
        ino: 10,
        kind: Kind::File,
        size: 0,
        mtime_ns: stamp,
        ctime_ns: stamp,
        online_only: false,
    }
}

fn run_compose_rust(
    held: &[u8],
    file: &[u8],
    clicks: &[usize],
    target_idx: usize,
    today: TaskDate,
    action: Action,
) -> String {
    let vp = VaultPath::new("1");
    let np = note_path();
    let target_off = clicks[target_idx];
    let q = Request::Act {
        stored: stored_at(held, target_off),
        today,
        action,
    };
    let r = run_with_parser(&examples_parse, &vp, file, &q);
    let env = ComposeEnv {
        vault_path: vp.clone(),
    };
    let mut index = Index::new();
    let view1 = SingleView {
        path: np.clone(),
        stat: note_stat(1),
        content: Content::from(held),
    };
    let _ = index.step(
        &env,
        &view1,
        &Msg::Startup {
            table: vec![(np.clone(), note_stat(1))],
            unreadable: Vec::new(),
        },
        2,
    );
    let view2 = SingleView {
        path: np.clone(),
        stat: note_stat(3),
        content: Content::from(r.file.as_slice()),
    };
    let out = index.step(
        &env,
        &view2,
        &Msg::Own {
            reports: vec![Report {
                event: Event::Changed(np.clone(), Kind::File),
                stat: Some(note_stat(3)),
            }],
            written: Some(IndexWritten {
                path: np.clone(),
                what: wrote_of(target_idx as u64, &r),
                since: 4,
            }),
        },
        5,
    );
    let initial_rows = tasks_of_with_parser(&examples_parse, &vp, held);
    let mut agenda = AgendaIndex::build(initial_rows, today).expect("valid initial rows");
    let mut tickets: HashMap<u64, WriteTicket> = HashMap::new();
    let mut active_pending: Vec<(u64, usize)> = Vec::new();
    for &off in clicks {
        if let Ok(ticket) = agenda.act(
            &Loc {
                path: vp.clone(),
                byte_offset: off,
            },
            action,
        ) {
            let id = ticket.id();
            active_pending.push((id, off));
            tickets.insert(id, ticket);
        }
    }
    let mut disk_rows = tasks_of_with_parser(&examples_parse, &vp, held);
    for change in out.agenda {
        match change {
            Change::External { tasks, .. } => {
                disk_rows = tasks.clone();
                active_pending.clear();
                agenda.apply_file(&vp, tasks).expect("apply external");
            }
            Change::Ours {
                tasks, id, edit, ..
            } => {
                disk_rows = tasks.clone();
                if let Some(ticket) = tickets.remove(&id) {
                    agenda
                        .succeed(ticket, &vp, tasks.clone(), edit)
                        .expect("succeed ours");
                }
                let text_by_off: HashMap<usize, &str> = tasks
                    .iter()
                    .map(|t| (t.loc.byte_offset, t.text.as_str()))
                    .collect();
                active_pending.retain_mut(|(pid, off)| {
                    if *pid == id {
                        return false;
                    }
                    let Some(new_off) = edit.remap(*off) else {
                        return false;
                    };
                    if let Some(row) = agenda.row(&Loc {
                        path: vp.clone(),
                        byte_offset: new_off,
                    }) && text_by_off.get(&new_off).copied() == Some(row.text.as_str())
                    {
                        *off = new_off;
                        true
                    } else {
                        false
                    }
                });
            }
            Change::Failed { id, .. } => {
                if let Some(ticket) = tickets.remove(&id) {
                    if let Some(failed_off) = active_pending
                        .iter()
                        .find(|(pid, _)| *pid == id)
                        .map(|&(_, o)| o)
                    {
                        active_pending.retain(|&(pid, o)| !(o == failed_off && pid >= id));
                    }
                    agenda.fail(ticket);
                }
            }
        }
    }
    let mut disp_rows: Vec<Row> = agenda.rows().cloned().collect();
    disp_rows.sort_by_key(|r| r.loc.byte_offset);
    let pend_str = if active_pending.is_empty() {
        "-".to_owned()
    } else {
        active_pending
            .iter()
            .map(|(id, off)| format!("{id}@{off}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    format!(
        "{} | {} | {} | {}",
        show_verdict(&r.verdict),
        show_tasks(&disk_rows),
        show_tasks(&disp_rows),
        pend_str
    )
}

fn model() -> PathBuf {
    let lean_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean");
    lake_build::lake_build(&lean_dir, &["anthology-writeback-model"])
        .expect("lake builds anthology-writeback-model");
    lean_dir.join(".lake/build/bin/anthology-writeback-model")
}

fn ask(binary: &PathBuf, lines: &[String]) -> Vec<String> {
    let mut child = Command::new(binary)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("model binary starts");
    let mut stdin = child.stdin.take().expect("piped stdin");
    let input: String = lines.iter().map(|l| format!("{l}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).expect("write"));
    let answers: Vec<String> = BufReader::new(child.stdout.take().expect("piped stdout"))
        .lines()
        .map(|l| l.expect("utf-8 output"))
        .collect();
    writer.join().expect("writer thread");
    assert!(child.wait().expect("model exits").success());
    answers
}

fn date(y: i16, m: i8, d: i8) -> TaskDate {
    TaskDate::new(Date::new(y, m, d).expect("valid date")).expect("canonical date")
}

fn gen_doc(rng: &mut Rng) -> Vec<u8> {
    let bom = rng.below(4) == 0;
    let crlf = rng.below(3) == 0;
    let eol: &[u8] = if crlf { b"\r\n" } else { b"\n" };
    let mut out = Vec::new();
    if bom {
        out.extend_from_slice(b"\xef\xbb\xbf");
    }
    let titles = [
        "Plan", "Gym", "Run", "Pay", "Tax", "Call é", "Audit", "Water",
    ];
    let scheds = [
        "",
        " @sched(2026-12-01)",
        " @sched(2026-12-07)",
        " @sched(9990-01-01)",
        " @sched(9999-12-31)",
        " @sched(soon)",
    ];
    let dues = [
        "",
        " @due(2026-12-03)",
        " @due(2026-12-10)",
        " @due(9999-12-31)",
        " @due(bad)",
    ];
    let repeats = [
        "",
        " @every(1d)",
        " @every(1w)",
        " @every(1m)",
        " @after(2w)",
        " @every(10y)",
        " @every(0d)",
    ];
    let prios = ["", " !high", " !med", " !low"];
    let trailers = ["", "  ", " #work", " [doc](a.md)", " `code`"];
    let line_count = 1 + rng.below(5);
    for i in 0..line_count {
        if i > 0 {
            out.extend_from_slice(eol);
        }
        match rng.below(6) {
            0 => out.extend_from_slice(b"# Heading"),
            1 => {
                let title = rng.pick(&titles);
                out.extend_from_slice(format!("- [x] {title}").as_bytes());
            }
            _ => {
                let title = rng.pick(&titles);
                let s = rng.pick(&scheds);
                let d = rng.pick(&dues);
                let r = rng.pick(&repeats);
                let p = rng.pick(&prios);
                let tr = rng.pick(&trailers);
                out.extend_from_slice(format!("- [ ] {title}{s}{d}{r}{p}{tr}").as_bytes());
            }
        }
    }
    if rng.below(2) == 0 {
        out.extend_from_slice(eol);
    }
    out
}

fn mutate_doc(rng: &mut Rng, doc: &[u8]) -> Vec<u8> {
    match rng.below(6) {
        0 => doc.to_vec(),
        1 => {
            let mut out = Vec::new();
            if doc.starts_with(b"\xef\xbb\xbf") {
                out.extend_from_slice(b"\xef\xbb\xbf");
                out.extend_from_slice(b"# Top\n");
                out.extend_from_slice(&doc[3..]);
            } else {
                out.extend_from_slice(b"# Top\n");
                out.extend_from_slice(doc);
            }
            out
        }
        2 => {
            let mut out = doc.to_vec();
            out.extend_from_slice(b"\n- [ ] Extra\n");
            out
        }
        3 => {
            let mut out = doc.to_vec();
            out.push(0xff);
            out
        }
        4 => {
            let body = body_of(doc);
            let mut lines: Vec<&[u8]> = body.split(|&b| b == b'\n').collect();
            if lines.len() >= 2 {
                lines.reverse();
            }
            let mut out = Vec::new();
            if doc.starts_with(b"\xef\xbb\xbf") {
                out.extend_from_slice(b"\xef\xbb\xbf");
            }
            out.extend_from_slice(&lines.join(&b'\n'));
            out
        }
        _ => {
            let mut out = doc.to_vec();
            if let Some(first_line) = body_of(doc).split(|&b| is_eol(b)).next() {
                out.push(b'\n');
                out.extend_from_slice(first_line);
            }
            out
        }
    }
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_writeback_model_matches_rust() {
    let binary = model();
    let vp = VaultPath::new("1");
    let today = date(2026, 12, 7);
    let actions = [
        Action::Done,
        Action::Cancel,
        Action::Defer(date(2026, 12, 15)),
        Action::DeferOneDay,
        Action::RemoveInvalidToken,
        Action::RemoveRepeatToken,
    ];

    let fixtures: Vec<Vec<u8>> = vec![
        b"\xef\xbb\xbf# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high\r\n- [x] Call \xc3\xa9".to_vec(),
        b"- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n".to_vec(),
        b"# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [ ] Plan\n".to_vec(),
        b"- [ ] Plan\n- [ ] Gym\n".to_vec(),
        b"- [ ] Tax @due(soon) @sched(fri) now\n- [ ] Next".to_vec(),
        b"- [ ] Pay @sched(soon) @sched(2026-12-01) @due(2026-12-03) @sched(2026-12-09) @due(2026-12-20) @after(1w)\n".to_vec(),
        b"- [ ] Audit @sched(9990-01-01) @every(10y)\n".to_vec(),
        b"- [ ] Audit @sched(9990-01-01) @every(10y) #tax @every(1w)\n".to_vec(),
        b"- [ ] Audit @sched(9999-12-29) @due(9999-12-31) @every(1d)\n".to_vec(),
        b"- [ ] Water  \n  the plants\n".to_vec(),
        b"- [ ] [Call @sched(2026-12-03)](call.md) Ann\n".to_vec(),
        b"- [ ] Tax @due(bad)#work\n".to_vec(),
        b"- [ ] A\n- [ ] B\n\xff".to_vec(),
        b"```\n- [ ] Water\n```\n- [ ] Water\n".to_vec(),
    ];

    let mut queries: Vec<String> = Vec::new();
    let mut rust_answers: Vec<String> = Vec::new();

    for seen in &fixtures {
        let entries = entries_of_with_parser(&examples_parse, &vp, body_of(seen));
        for e in &entries {
            let off = e.offset();
            for file in &fixtures {
                queries.push(format!("L {} {} {}", to_hex(seen), off, to_hex(file)));
                let file_entries = entries_of_with_parser(&examples_parse, &vp, body_of(file));
                rust_answers.push(show_located(&locate(
                    file,
                    &file_entries,
                    &stored_at(seen, off),
                )));
            }
            for &act in &actions {
                queries.push(format!(
                    "R {} {} {} {} {}",
                    to_hex(seen),
                    off,
                    to_hex(seen),
                    format_date(today.get()),
                    show_action(act)
                ));
                let r = run_with_parser(
                    &examples_parse,
                    &vp,
                    seen,
                    &Request::Act {
                        stored: stored_at(seen, off),
                        today,
                        action: act,
                    },
                );
                rust_answers.push(show_outcome(&r));

                queries.push(format!(
                    "U {} {} {} {} {} {}",
                    to_hex(seen),
                    off,
                    to_hex(seen),
                    format_date(today.get()),
                    show_action(act),
                    to_hex(&r.file)
                ));
                let undo_ans = match &r.verdict {
                    Verdict::Written(w) => {
                        let r2 = run_with_parser(
                            &examples_parse,
                            &vp,
                            &r.file,
                            &Request::Undo(w.receipt.clone()),
                        );
                        show_outcome(&r2)
                    }
                    _ => "no_receipt".to_owned(),
                };
                rust_answers.push(undo_ans);
            }
        }
    }

    let three = b"- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n";
    let three_moved = b"# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [ ] Plan\n";
    let one_gym = b"- [ ] Plan\n- [ ] Gym\n";
    type ComposeCase<'a> = (&'a [u8], &'a [u8], &'a [usize], usize, Action);
    let compose_cases: &[ComposeCase<'_>] = &[
        (three, three_moved, &[0, 11], 0, Action::Done),
        (three, one_gym, &[21, 0], 0, Action::Done),
        (three, three, &[0, 11], 0, Action::Done),
        (three, three, &[0, 11], 0, Action::Defer(date(2026, 12, 15))),
        (three, three, &[0, 11], 0, Action::Cancel),
        (three, three_moved, &[0, 11], 0, Action::DeferOneDay),
    ];
    for &(held, file, clicks, target_idx, act) in compose_cases {
        let clicks_csv = clicks
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",");
        queries.push(format!(
            "C {} {} {} {} {} {}",
            to_hex(held),
            to_hex(file),
            clicks_csv,
            target_idx,
            format_date(today.get()),
            show_action(act)
        ));
        rust_answers.push(run_compose_rust(held, file, clicks, target_idx, today, act));
    }

    let mut rng = Rng(test_knobs::generator_seed(0x5eed_0b07_0000_0001));
    let count = test_knobs::scaled(1_500);
    for case in 0..count {
        let seen = gen_doc(&mut rng);
        let entries = entries_of_with_parser(&examples_parse, &vp, body_of(&seen));
        if entries.is_empty() {
            continue;
        }
        let target = rng.pick(&entries);
        let off = target.offset();
        let file = mutate_doc(&mut rng, &seen);
        let act = *rng.pick(&actions);

        queries.push(format!("L {} {} {}", to_hex(&seen), off, to_hex(&file)));
        let file_entries = entries_of_with_parser(&examples_parse, &vp, body_of(&file));
        rust_answers.push(show_located(&locate(
            &file,
            &file_entries,
            &stored_at(&seen, off),
        )));

        queries.push(format!(
            "R {} {} {} {} {}",
            to_hex(&seen),
            off,
            to_hex(&file),
            format_date(today.get()),
            show_action(act)
        ));
        let r = run_with_parser(
            &examples_parse,
            &vp,
            &file,
            &Request::Act {
                stored: stored_at(&seen, off),
                today,
                action: act,
            },
        );
        rust_answers.push(show_outcome(&r));

        let later = mutate_doc(&mut rng, &r.file);
        queries.push(format!(
            "U {} {} {} {} {} {}",
            to_hex(&seen),
            off,
            to_hex(&file),
            format_date(today.get()),
            show_action(act),
            to_hex(&later)
        ));
        let undo_ans = match &r.verdict {
            Verdict::Written(w) => {
                let r2 = run_with_parser(
                    &examples_parse,
                    &vp,
                    &later,
                    &Request::Undo(w.receipt.clone()),
                );
                show_outcome(&r2)
            }
            _ => "no_receipt".to_owned(),
        };
        rust_answers.push(undo_ans);

        let other = rng.pick(&entries);
        let other_off = other.offset();
        queries.push(format!(
            "F {} {} {} {} {} {} {}",
            to_hex(&seen),
            off,
            to_hex(&file),
            format_date(today.get()),
            show_action(act),
            to_hex(&seen),
            other_off
        ));
        let follow_ans =
            match follow_with_parser(&examples_parse, &vp, &stored_at(&seen, other_off), &r) {
                None => "none".to_owned(),
                Some(s) => format!("some:{}:{}", s.offset, to_hex(&s.line)),
            };
        rust_answers.push(follow_ans);

        let id = (case % 7) as u64;
        queries.push(format!(
            "E {} {} {} {} {} {} {}",
            to_hex(&seen),
            to_hex(&seen),
            off,
            to_hex(&file),
            format_date(today.get()),
            show_action(act),
            id
        ));
        let ops = feed_with_parser(&examples_parse, &vp, &seen, id, &r);
        rust_answers.push(ops.iter().map(show_feed_op).collect::<Vec<_>>().join(" ; "));

        let open_offsets: Vec<usize> = entries
            .iter()
            .filter(|e| e.task.state == TaskState::Open)
            .map(|e| e.offset())
            .collect();
        if !open_offsets.is_empty() && rng.below(3) == 0 {
            let initial_rows = tasks_of_with_parser(&examples_parse, &vp, &seen);
            if let Ok(mut probe) = AgendaIndex::build(initial_rows, today) {
                let mut clicks = Vec::new();
                for &o in &open_offsets {
                    if clicks.len() >= 3 {
                        break;
                    }
                    if probe
                        .act(
                            &Loc {
                                path: vp.clone(),
                                byte_offset: o,
                            },
                            act,
                        )
                        .is_ok()
                    {
                        clicks.push(o);
                    }
                }
                if !clicks.is_empty() {
                    let target_idx = rng.below(clicks.len());
                    let clicks_csv = clicks
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",");
                    queries.push(format!(
                        "C {} {} {} {} {} {}",
                        to_hex(&seen),
                        to_hex(&file),
                        clicks_csv,
                        target_idx,
                        format_date(today.get()),
                        show_action(act)
                    ));
                    rust_answers.push(run_compose_rust(
                        &seen, &file, &clicks, target_idx, today, act,
                    ));
                }
            }
        }
    }

    let lean_answers = ask(&binary, &queries);
    assert_eq!(lean_answers.len(), queries.len());

    let mut mismatches = Vec::new();
    for ((q, r), l) in queries.iter().zip(&rust_answers).zip(&lean_answers) {
        if r != l {
            mismatches.push(format!("query: {q}\n  rust: {r}\n  lean: {l}"));
        }
    }
    println!(
        "writeback lean differential: {} queries, {} mismatches",
        queries.len(),
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{}",
        mismatches
            .iter()
            .take(5)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
