use std::io;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

pub const DEFAULT_AUTOSAVE_DELAY: Duration = Duration::from_millis(300);
pub const CONFLICT_BANNER_TEXT: &str =
    "This note changed on disk while you had unsaved edits. Nothing is lost until you choose.";
pub const DELETED_BANNER_TEXT: &str = "Deleted on disk";
pub const DELETED_CLOSE: &str = "Cannot close: note was deleted on disk";
pub const DOWNLOADING_TEXT: &str = "Downloading from iCloud\u{2026}";
pub const DOWNLOAD_FAILED_TEXT: &str = "Couldn't download this note";
pub const BYTE_MARKER_RADIUS: f32 = 3.0;
pub const BANNER_H: f32 = 36.0;
pub const TAB_DOWNLOAD_RING: f32 = 12.0;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DownloadState {
    Downloading { progress_pct: u8 },
    Failed { message: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndexingProgress {
    pub indexed: usize,
    pub total: usize,
}

impl IndexingProgress {
    pub fn new(indexed: usize, total: usize) -> Self {
        Self { indexed, total }
    }

    pub fn label(self) -> String {
        format!("Indexing\u{2026} ({} / {})", self.indexed, self.total)
    }

    pub fn fraction(self) -> f32 {
        if self.total == 0 {
            0.0
        } else {
            (self.indexed.min(self.total) as f32) / (self.total as f32)
        }
    }
}

pub fn evicted_banner_text(count: usize) -> String {
    format!(
        "{count} files are online-only. Set this folder to Keep Downloaded. Renames don't update links in files Anthology hasn't read."
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NonUtf8Span {
    Text(String),
    BadByte { byte: u8, offset: usize },
}

impl NonUtf8Span {
    pub fn hex_label(byte: u8) -> String {
        format!("0x{byte:02X}")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonUtf8Line {
    pub line_number: usize,
    pub spans: Vec<NonUtf8Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonUtf8View {
    pub lines: Vec<NonUtf8Line>,
    pub invalid_count: usize,
    pub first_invalid_line: usize,
}

impl NonUtf8View {
    pub fn from_bytes(bytes: &[u8]) -> Self {
        let mut lines: Vec<NonUtf8Line> = vec![NonUtf8Line {
            line_number: 1,
            spans: Vec::new(),
        }];
        let mut invalid_count = 0usize;
        let mut first_invalid_line = 0usize;
        let mut offset = 0usize;

        while offset < bytes.len() {
            match std::str::from_utf8(&bytes[offset..]) {
                Ok(valid) => {
                    push_valid_text(&mut lines, valid);
                    break;
                }
                Err(err) => {
                    let valid_len = err.valid_up_to();
                    if valid_len > 0 {
                        let valid =
                            std::str::from_utf8(&bytes[offset..offset + valid_len]).unwrap_or("");
                        push_valid_text(&mut lines, valid);
                        offset += valid_len;
                    }
                    let bad_len = err.error_len().unwrap_or(bytes.len() - offset).max(1);
                    for i in 0..bad_len {
                        let byte_offset = offset + i;
                        let byte = bytes[byte_offset];
                        invalid_count += 1;
                        if first_invalid_line == 0 {
                            first_invalid_line = lines.len();
                        }
                        if let Some(current) = lines.last_mut() {
                            current.spans.push(NonUtf8Span::BadByte {
                                byte,
                                offset: byte_offset,
                            });
                        }
                    }
                    offset += bad_len;
                }
            }
        }

        if first_invalid_line == 0 {
            first_invalid_line = 1;
        }

        Self {
            lines,
            invalid_count,
            first_invalid_line,
        }
    }

    pub fn banner_text(&self) -> String {
        format!(
            "Read-only: this file isn't valid UTF-8. Anthology can't edit it without risking your bytes. {} invalid bytes are boxed below; the first is on line {}.",
            self.invalid_count, self.first_invalid_line
        )
    }

    pub fn status_bar_text(&self) -> String {
        format!(
            "Not UTF-8 \u{00B7} read-only \u{00B7} {} invalid bytes",
            self.invalid_count
        )
    }
}

fn push_valid_text(lines: &mut Vec<NonUtf8Line>, text: &str) {
    let mut parts = text.split('\n');
    if let Some(first) = parts.next() {
        let cleaned = first.strip_suffix('\r').unwrap_or(first);
        if !cleaned.is_empty()
            && let Some(current) = lines.last_mut()
        {
            current.spans.push(NonUtf8Span::Text(cleaned.to_owned()));
        }
    }
    for part in parts {
        let cleaned = part.strip_suffix('\r').unwrap_or(part);
        let line_number = lines.len() + 1;
        let mut spans = Vec::new();
        if !cleaned.is_empty() {
            spans.push(NonUtf8Span::Text(cleaned.to_owned()));
        }
        lines.push(NonUtf8Line { line_number, spans });
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffSegment {
    pub text: String,
    pub emphasized: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffLineKind {
    Context,
    Added,
    Deleted,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffLine {
    pub kind: DiffLineKind,
    pub disk_line: Option<usize>,
    pub buffer_line: Option<usize>,
    pub segments: Vec<DiffSegment>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffItem {
    Line(DiffLine),
    Collapsed { count: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictDiff {
    pub items: Vec<DiffItem>,
    pub added: usize,
    pub deleted: usize,
}

impl ConflictDiff {
    pub fn compute(disk_text: &str, buffer_text: &str) -> Self {
        let old_lines: Vec<&str> = split_lines(disk_text);
        let new_lines: Vec<&str> = split_lines(buffer_text);

        let ops = diff_line_slices(&old_lines, &new_lines);
        let mut raw_lines: Vec<DiffLine> = Vec::with_capacity(ops.len());
        let mut added = 0usize;
        let mut deleted = 0usize;
        let mut old_no = 1usize;
        let mut new_no = 1usize;

        let mut i = 0usize;
        while i < ops.len() {
            match ops[i] {
                LineOp::Equal(line) => {
                    raw_lines.push(DiffLine {
                        kind: DiffLineKind::Context,
                        disk_line: Some(old_no),
                        buffer_line: Some(new_no),
                        segments: vec![DiffSegment {
                            text: line.to_owned(),
                            emphasized: false,
                        }],
                    });
                    old_no += 1;
                    new_no += 1;
                    i += 1;
                }
                LineOp::Delete(_) | LineOp::Insert(_) => {
                    let mut del_block: Vec<&str> = Vec::new();
                    let mut add_block: Vec<&str> = Vec::new();
                    while i < ops.len() {
                        match ops[i] {
                            LineOp::Delete(line) => {
                                del_block.push(line);
                                i += 1;
                            }
                            LineOp::Insert(line) => {
                                add_block.push(line);
                                i += 1;
                            }
                            LineOp::Equal(_) => break,
                        }
                    }
                    let paired = del_block.len().min(add_block.len());
                    let mut del_segments: Vec<Vec<DiffSegment>> =
                        Vec::with_capacity(del_block.len());
                    let mut add_segments: Vec<Vec<DiffSegment>> =
                        Vec::with_capacity(add_block.len());
                    for k in 0..paired {
                        let (d_segs, a_segs) = word_diff_segments(del_block[k], add_block[k]);
                        del_segments.push(d_segs);
                        add_segments.push(a_segs);
                    }
                    for line in &del_block[paired..] {
                        del_segments.push(vec![DiffSegment {
                            text: (*line).to_owned(),
                            emphasized: false,
                        }]);
                    }
                    for line in &add_block[paired..] {
                        add_segments.push(vec![DiffSegment {
                            text: (*line).to_owned(),
                            emphasized: false,
                        }]);
                    }
                    for segments in del_segments {
                        deleted += 1;
                        raw_lines.push(DiffLine {
                            kind: DiffLineKind::Deleted,
                            disk_line: Some(old_no),
                            buffer_line: None,
                            segments,
                        });
                        old_no += 1;
                    }
                    for segments in add_segments {
                        added += 1;
                        raw_lines.push(DiffLine {
                            kind: DiffLineKind::Added,
                            disk_line: None,
                            buffer_line: Some(new_no),
                            segments,
                        });
                        new_no += 1;
                    }
                }
            }
        }

        let items = collapse_unchanged(raw_lines, 2);
        Self {
            items,
            added,
            deleted,
        }
    }

    pub fn summary_badge(&self) -> String {
        format!("+{} /\u{2212}{}", self.added, self.deleted)
    }
}

fn split_lines(text: &str) -> Vec<&str> {
    if text.is_empty() {
        return Vec::new();
    }
    text.split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect()
}

#[derive(Clone, Copy)]
enum LineOp<'a> {
    Equal(&'a str),
    Delete(&'a str),
    Insert(&'a str),
}

fn diff_line_slices<'a>(old: &[&'a str], new: &[&'a str]) -> Vec<LineOp<'a>> {
    let mut prefix = 0usize;
    while prefix < old.len() && prefix < new.len() && old[prefix] == new[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < (old.len() - prefix)
        && suffix < (new.len() - prefix)
        && old[old.len() - 1 - suffix] == new[new.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let mut out = Vec::with_capacity(old.len() + new.len());
    for line in &old[..prefix] {
        out.push(LineOp::Equal(line));
    }

    let old_mid = &old[prefix..old.len() - suffix];
    let new_mid = &new[prefix..new.len() - suffix];

    if old_mid.len().saturating_mul(new_mid.len()) <= 250_000 {
        let m = old_mid.len();
        let n = new_mid.len();
        let stride = n + 1;
        let mut dp = vec![0u32; (m + 1) * stride];
        for i in (0..m).rev() {
            for j in (0..n).rev() {
                dp[i * stride + j] = if old_mid[i] == new_mid[j] {
                    dp[(i + 1) * stride + (j + 1)] + 1
                } else {
                    dp[(i + 1) * stride + j].max(dp[i * stride + (j + 1)])
                };
            }
        }
        let mut i = 0usize;
        let mut j = 0usize;
        while i < m && j < n {
            if old_mid[i] == new_mid[j] {
                out.push(LineOp::Equal(old_mid[i]));
                i += 1;
                j += 1;
            } else if dp[(i + 1) * stride + j] >= dp[i * stride + (j + 1)] {
                out.push(LineOp::Delete(old_mid[i]));
                i += 1;
            } else {
                out.push(LineOp::Insert(new_mid[j]));
                j += 1;
            }
        }
        while i < m {
            out.push(LineOp::Delete(old_mid[i]));
            i += 1;
        }
        while j < n {
            out.push(LineOp::Insert(new_mid[j]));
            j += 1;
        }
    } else {
        for line in old_mid {
            out.push(LineOp::Delete(line));
        }
        for line in new_mid {
            out.push(LineOp::Insert(line));
        }
    }

    for line in &old[old.len() - suffix..] {
        out.push(LineOp::Equal(line));
    }
    out
}

fn word_diff_segments(old_line: &str, new_line: &str) -> (Vec<DiffSegment>, Vec<DiffSegment>) {
    let old_tokens = tokenize_words(old_line);
    let new_tokens = tokenize_words(new_line);
    if old_tokens.len().saturating_mul(new_tokens.len()) > 25_000 {
        return (
            vec![DiffSegment {
                text: old_line.to_owned(),
                emphasized: true,
            }],
            vec![DiffSegment {
                text: new_line.to_owned(),
                emphasized: true,
            }],
        );
    }

    let m = old_tokens.len();
    let n = new_tokens.len();
    let stride = n + 1;
    let mut dp = vec![0u32; (m + 1) * stride];
    for i in (0..m).rev() {
        for j in (0..n).rev() {
            dp[i * stride + j] = if old_tokens[i] == new_tokens[j] {
                dp[(i + 1) * stride + (j + 1)] + 1
            } else {
                dp[(i + 1) * stride + j].max(dp[i * stride + (j + 1)])
            };
        }
    }

    let mut del_segs: Vec<DiffSegment> = Vec::new();
    let mut add_segs: Vec<DiffSegment> = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < m && j < n {
        if old_tokens[i] == new_tokens[j] {
            push_segment(&mut del_segs, old_tokens[i], false);
            push_segment(&mut add_segs, new_tokens[j], false);
            i += 1;
            j += 1;
        } else if dp[(i + 1) * stride + j] >= dp[i * stride + (j + 1)] {
            push_segment(&mut del_segs, old_tokens[i], true);
            i += 1;
        } else {
            push_segment(&mut add_segs, new_tokens[j], true);
            j += 1;
        }
    }
    while i < m {
        push_segment(&mut del_segs, old_tokens[i], true);
        i += 1;
    }
    while j < n {
        push_segment(&mut add_segs, new_tokens[j], true);
        j += 1;
    }
    (del_segs, add_segs)
}

fn push_segment(segs: &mut Vec<DiffSegment>, text: &str, emphasized: bool) {
    if text.is_empty() {
        return;
    }
    if let Some(last) = segs.last_mut()
        && last.emphasized == emphasized
    {
        last.text.push_str(text);
        return;
    }
    segs.push(DiffSegment {
        text: text.to_owned(),
        emphasized,
    });
}

fn tokenize_words(line: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    let mut start = 0usize;
    let mut prev_class = 0u8;
    for (idx, ch) in line.char_indices() {
        let class = if ch.is_whitespace() {
            1
        } else if ch.is_alphanumeric() || ch == '_' {
            2
        } else {
            3
        };
        if idx > start && class != prev_class {
            tokens.push(&line[start..idx]);
            start = idx;
        }
        prev_class = class;
    }
    if start < line.len() {
        tokens.push(&line[start..]);
    }
    tokens
}

fn collapse_unchanged(lines: Vec<DiffLine>, context: usize) -> Vec<DiffItem> {
    let total = lines.len();
    if total == 0 {
        return Vec::new();
    }
    let mut keep = vec![false; total];
    for (idx, line) in lines.iter().enumerate() {
        if line.kind != DiffLineKind::Context {
            let lo = idx.saturating_sub(context);
            let hi = (idx + context + 1).min(total);
            for slot in &mut keep[lo..hi] {
                *slot = true;
            }
        }
    }

    let mut items = Vec::new();
    let mut idx = 0usize;
    while idx < total {
        if keep[idx] {
            items.push(DiffItem::Line(lines[idx].clone()));
            idx += 1;
        } else {
            let start = idx;
            while idx < total && !keep[idx] {
                idx += 1;
            }
            let gap = idx - start;
            if gap <= 2 {
                for line in &lines[start..idx] {
                    items.push(DiffItem::Line(line.clone()));
                }
            } else {
                items.push(DiffItem::Collapsed { count: gap });
            }
        }
    }
    items
}

pub fn reveal_in_finder(path: &Path) -> io::Result<()> {
    #[cfg(target_os = "macos")]
    {
        Command::new("open").arg("-R").arg(path).spawn()?;
        Ok(())
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = path;
        Ok(())
    }
}
