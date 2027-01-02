use std::ops::Range;

use anthology_parse::{BlockKind, Document, Inline};

use crate::links_ui::format_url_link;

fn extract_single_http_url(clipboard: &str) -> Option<&str> {
    let trimmed = clipboard.trim();
    let after_scheme = trimmed
        .strip_prefix("https://")
        .or_else(|| trimmed.strip_prefix("http://"))?;
    if after_scheme.is_empty()
        || trimmed.chars().any(char::is_whitespace)
        || trimmed.contains('<')
        || trimmed.contains('>')
    {
        return None;
    }
    Some(trimmed)
}

fn paste_url_over_selection(selected: &str, clipboard: &str) -> Option<String> {
    if selected.is_empty() || selected.contains('\n') || selected.contains('\r') {
        return None;
    }
    let trimmed = extract_single_http_url(clipboard)?;
    let sel_trimmed = selected.trim();
    if sel_trimmed.starts_with("http://") || sel_trimmed.starts_with("https://") {
        return None;
    }
    Some(format_url_link(trimmed, Some(selected)))
}

fn is_closing_fence_line(line: &str) -> bool {
    let trimmed = line.trim_start_matches(' ');
    if line.len() - trimmed.len() > 3 {
        return false;
    }
    let Some(first) = trimmed.as_bytes().first().copied() else {
        return false;
    };
    if first != b'`' && first != b'~' {
        return false;
    }
    let fence_len = trimmed.bytes().take_while(|&b| b == first).count();
    fence_len >= 3 && trimmed[fence_len..].trim().is_empty()
}

fn is_in_markdown_link_destination(before: &str) -> bool {
    let bytes = before.as_bytes();
    let mut depth = 0usize;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        match bytes[i] {
            b')' => depth += 1,
            b'(' => {
                if depth > 0 {
                    depth -= 1;
                } else {
                    return i > 0 && bytes[i - 1] == b']';
                }
            }
            _ => {}
        }
    }
    false
}

fn is_in_angle_brackets(before: &str) -> bool {
    for ch in before.chars().rev() {
        if ch == '<' {
            return true;
        }
        if ch == '>' || ch.is_whitespace() {
            return false;
        }
    }
    false
}

fn is_paste_url_suppressed(text: &str, document: &Document, offset: usize) -> bool {
    let offset = offset.min(text.len());
    for block in document.blocks() {
        let span = block.span();
        if offset < span.start || offset > span.end {
            continue;
        }
        for node in block.nodes() {
            if matches!(
                node.kind,
                BlockKind::FencedCode { .. }
                    | BlockKind::IndentedCode { .. }
                    | BlockKind::Frontmatter(_)
                    | BlockKind::Html
                    | BlockKind::DisplayMath { .. }
            ) && offset >= node.span.start
                && offset <= node.span.end
            {
                let at_trailing_newline_end = offset == node.span.end
                    && node.span.end > node.span.start
                    && text.as_bytes().get(node.span.end - 1) == Some(&b'\n');
                if at_trailing_newline_end {
                    let closed = match node.kind {
                        BlockKind::FencedCode { .. } => {
                            let block_text = &text[node.span.start..node.span.end];
                            let mut lines = block_text.lines();
                            let _ = lines.next();
                            lines.last().is_some_and(is_closing_fence_line)
                        }
                        BlockKind::IndentedCode { .. }
                        | BlockKind::Frontmatter(_)
                        | BlockKind::Html
                        | BlockKind::DisplayMath { .. } => true,
                        _ => false,
                    };
                    if closed {
                        continue;
                    }
                }
                return true;
            }
            for inline in &node.inlines {
                match inline {
                    Inline::Code { span, .. } if offset > span.start && offset < span.end => {
                        return true;
                    }
                    Inline::Link { target, .. }
                        if offset >= target.start && offset <= target.end =>
                    {
                        return true;
                    }
                    Inline::Autolink { span, .. } | Inline::EmailAutolink { span, .. }
                        if offset > span.start && offset < span.end =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    let line_start = text[..offset].rfind('\n').map_or(0, |pos| pos + 1);
    let before = &text[line_start..offset];
    is_in_markdown_link_destination(before) || is_in_angle_brackets(before)
}

pub fn smart_paste_text(
    text: &str,
    document: &Document,
    range: Range<usize>,
    clipboard: &str,
) -> String {
    if !range.is_empty() {
        if let Some(selected) = text.get(range)
            && let Some(link) = paste_url_over_selection(selected, clipboard)
        {
            return link;
        }
        return clipboard.to_owned();
    }
    if let Some(url) = extract_single_http_url(clipboard)
        && !is_paste_url_suppressed(text, document, range.start)
    {
        return format!("<{url}>");
    }
    clipboard.to_owned()
}
