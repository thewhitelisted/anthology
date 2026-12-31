use std::ops::Range;

use anthology_parse::{Content, Inline, Span};

fn delimiters(outer: Span, inner: Span) -> [Range<usize>; 2] {
    [outer.start..inner.start, inner.end..outer.end]
}

fn hidden_ranges(inlines: &[Inline]) -> Vec<Range<usize>> {
    let mut hidden: Vec<Range<usize>> = Vec::new();
    for inline in inlines {
        match inline {
            Inline::Code { span, content } | Inline::Math { span, content, .. } => {
                hidden.extend(delimiters(*span, content.span));
            }
            Inline::Link { span, label, .. } => hidden.extend(delimiters(*span, *label)),
            Inline::Autolink { span, target } => hidden.extend(delimiters(*span, *target)),
            Inline::EmailAutolink { span, address } => {
                hidden.extend(delimiters(*span, *address));
            }
            Inline::Emphasis { span, content, .. } | Inline::Strong { span, content, .. } => {
                hidden.extend(delimiters(*span, *content));
            }
            Inline::Html { span } => hidden.push(span.start..span.end),
            Inline::Tag { .. } | Inline::TaskToken { .. } | Inline::Priority { .. } => {}
        }
    }
    hidden.retain(|range| !range.is_empty());
    hidden.sort_by_key(|range| (range.start, range.end));
    hidden
}

fn collapse_whitespace(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub(super) fn heading_title(
    text: &str,
    base: usize,
    content: &Content,
    inlines: &[Inline],
) -> String {
    let slice = |range: Range<usize>| {
        text.get(base.saturating_add(range.start)..base.saturating_add(range.end))
            .unwrap_or_default()
    };
    let hidden = hidden_ranges(inlines);
    let mut raw = String::new();
    let mut shown = String::new();
    for line in &content.lines {
        raw.push(' ');
        raw.push_str(slice(line.start..line.end));
        shown.push(' ');
        let mut at = line.start;
        for range in &hidden {
            if range.start >= line.end {
                break;
            }
            if range.start > at {
                shown.push_str(slice(at..range.start));
            }
            at = at.max(range.end);
        }
        if at < line.end {
            shown.push_str(slice(at..line.end));
        }
    }
    let shown = collapse_whitespace(&shown);
    if shown.is_empty() {
        collapse_whitespace(&raw)
    } else {
        shown
    }
}

#[cfg(test)]
mod tests {
    use anthology_parse::parse;

    use crate::outline::extract_document_headings;

    fn title(text: &str) -> String {
        let headings = extract_document_headings(&parse(text), text);
        assert_eq!(headings.len(), 1, "{text:?}");
        headings[0].title.clone()
    }

    #[test]
    fn inline_markup_is_shown_as_its_text() {
        for (source, expected) in [
            ("# Plain  title", "Plain title"),
            ("# **Bold** and *soft* words", "Bold and soft words"),
            ("# ***Both***", "Both"),
            ("# Use `cargo test` now", "Use cargo test now"),
            ("# Read [the guide](https://a.b \"t\")", "Read the guide"),
            ("# **[Bold link](x.md)** end", "Bold link end"),
            ("# [**Inner** `code`](x.md)", "Inner code"),
            ("# ![Company logo](logo.png) About", "Company logo About"),
            ("# See <https://a.b>", "See https://a.b"),
            ("# Area $x^2$", "Area x^2"),
            ("# A<br>B", "AB"),
            ("# Keep `**stars**`", "Keep **stars**"),
            (
                "# 2 * 3 * 4 and snake_case_name",
                "2 * 3 * 4 and snake_case_name",
            ),
            (
                "# caf\u{e9} **\u{6f22}\u{5b57}** \u{1f980}",
                "caf\u{e9} \u{6f22}\u{5b57} \u{1f980}",
            ),
            ("Two **line\ntitle** here\n===", "Two line title here"),
        ] {
            assert_eq!(title(source), expected, "{source:?}");
        }
    }

    #[test]
    fn offsets_hold_for_headings_after_other_blocks() {
        let text = "Intro.\n\n> ## Quoted **title**\n\n- # Listed `item`\n";
        let titles: Vec<String> = extract_document_headings(&parse(text), text)
            .into_iter()
            .map(|heading| heading.title)
            .collect();
        assert_eq!(titles, ["Quoted title", "Listed item"]);
    }

    #[test]
    fn a_title_that_renders_to_nothing_falls_back_to_its_source() {
        assert_eq!(title("# ![](logo.png)"), "![](logo.png)");
    }
}
