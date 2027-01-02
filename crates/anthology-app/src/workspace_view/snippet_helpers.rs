use std::fs;
use std::path::{Path, PathBuf};

use gpui::prelude::FluentBuilder;
use gpui::{
    FontWeight, HighlightStyle, IntoElement, Keystroke, ParentElement, SharedString, Styled,
    StyledText, UnderlineStyle, div, px,
};

use crate::line_input::LineInput;
use crate::theme::EditorTheme;

use super::{MODAL_ROW_H, MODAL_VISIBLE_ROWS};

pub(super) fn one_line(text: String) -> impl IntoElement {
    div().truncate().child(SharedString::from(text))
}

pub(super) fn empty_modal_row(theme: &EditorTheme, message: &'static str) -> impl IntoElement {
    div()
        .flex()
        .items_center()
        .h(px(MODAL_ROW_H))
        .px(px(16.0))
        .text_size(px(13.0))
        .text_color(theme.text_muted)
        .child(message)
}

pub(super) fn visible_window(selected: usize, total: usize) -> (usize, usize) {
    if total <= MODAL_VISIBLE_ROWS {
        return (0, total);
    }
    let half = MODAL_VISIBLE_ROWS / 2;
    let start = selected
        .saturating_sub(half)
        .min(total - MODAL_VISIBLE_ROWS);
    (start, start + MODAL_VISIBLE_ROWS)
}

pub(super) fn render_highlighted_chars(
    text: &str,
    indices: &[u32],
    theme: &EditorTheme,
) -> impl IntoElement {
    let mut row = div().flex().flex_row().items_center();
    let mut current = String::new();
    let mut in_match = false;

    for (char_idx, ch) in text.chars().enumerate() {
        let matched = indices.binary_search(&(char_idx as u32)).is_ok();
        if matched != in_match && !current.is_empty() {
            row = push_styled_run(row, std::mem::take(&mut current), in_match, theme);
        }
        in_match = matched;
        current.push(ch);
    }
    if !current.is_empty() {
        row = push_styled_run(row, current, in_match, theme);
    }
    row
}

fn push_styled_run(
    row: gpui::Div,
    segment: String,
    highlighted: bool,
    theme: &EditorTheme,
) -> gpui::Div {
    if highlighted {
        row.child(
            div()
                .font_weight(FontWeight::SEMIBOLD)
                .text_color(theme.accent)
                .border_b_1()
                .border_color(theme.accent_line)
                .child(SharedString::from(segment)),
        )
    } else {
        row.child(
            div()
                .text_color(theme.text)
                .child(SharedString::from(segment)),
        )
    }
}

pub(crate) fn render_line_input_text(
    input: &LineInput,
    theme: &EditorTheme,
    caret_visible: bool,
    caret_h: f32,
) -> gpui::Div {
    let text = input.text();
    let caret_color = theme.caret;
    let caret_bar = move || {
        div()
            .w(px(1.5))
            .h(px(caret_h))
            .when(caret_visible, |el| el.bg(caret_color))
    };
    if input.has_selection() {
        let sel = input.selection();
        let before = text[..sel.start].to_owned();
        let selected = text[sel.start..sel.end].to_owned();
        let after = text[sel.end..].to_owned();
        div()
            .flex()
            .flex_row()
            .items_center()
            .text_color(theme.text)
            .when(!before.is_empty(), |el| {
                el.child(SharedString::from(before))
            })
            .child(
                div()
                    .rounded(px(2.0))
                    .bg(theme.accent_soft)
                    .text_color(theme.text)
                    .child(SharedString::from(selected)),
            )
            .when(!after.is_empty(), |el| el.child(SharedString::from(after)))
    } else {
        let before = input.before_cursor().to_owned();
        let after = input.after_cursor().to_owned();
        div()
            .flex()
            .flex_row()
            .items_center()
            .text_color(theme.text)
            .when(!before.is_empty(), |el| {
                el.child(SharedString::from(before))
            })
            .child(caret_bar())
            .when(!after.is_empty(), |el| el.child(SharedString::from(after)))
    }
}

pub(super) fn render_backlink_snippet(
    snippet: &str,
    highlight: &std::ops::Range<usize>,
    theme: &EditorTheme,
) -> impl IntoElement {
    let valid_range = highlight.start < highlight.end
        && highlight.end <= snippet.len()
        && snippet.is_char_boundary(highlight.start)
        && snippet.is_char_boundary(highlight.end);
    let styled = if valid_range {
        StyledText::new(snippet.to_owned()).with_highlights([(
            highlight.clone(),
            HighlightStyle {
                color: Some(theme.link),
                underline: Some(UnderlineStyle {
                    color: Some(theme.link_underline),
                    thickness: px(1.0),
                    wavy: false,
                }),
                ..Default::default()
            },
        )])
    } else {
        StyledText::new(snippet.to_owned())
    };
    div()
        .w_full()
        .font_family(theme.body_font_family)
        .text_size(px(13.0))
        .line_height(px(19.0))
        .text_color(theme.text_secondary)
        .child(styled)
}

pub(super) fn render_search_snippet(
    snippet: &str,
    highlight: Option<&std::ops::Range<usize>>,
    theme: &EditorTheme,
) -> impl IntoElement {
    let base = div()
        .flex()
        .flex_row()
        .items_center()
        .font_family(theme.body_font_family)
        .text_size(px(13.0))
        .text_color(theme.text_secondary)
        .overflow_hidden()
        .whitespace_nowrap();

    let Some(range) = highlight else {
        return base.child(SharedString::from(snippet.to_owned()));
    };
    if range.start > range.end
        || range.end > snippet.len()
        || !snippet.is_char_boundary(range.start)
        || !snippet.is_char_boundary(range.end)
    {
        return base.child(SharedString::from(snippet.to_owned()));
    }

    let before = &snippet[..range.start];
    let matched = &snippet[range.start..range.end];
    let after = &snippet[range.end..];

    base.when(!before.is_empty(), |el| {
        el.child(SharedString::from(before.to_owned()))
    })
    .child(
        div()
            .bg(theme.selection)
            .text_color(theme.text)
            .font_weight(FontWeight::SEMIBOLD)
            .rounded(px(2.0))
            .child(SharedString::from(matched.to_owned())),
    )
    .when(!after.is_empty(), |el| {
        el.child(SharedString::from(after.to_owned()))
    })
}

pub(super) fn normalize_path_for_match(path: &Path) -> PathBuf {
    if let Ok(resolved) = fs::canonicalize(path) {
        return resolved;
    }
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name())
        && let Ok(resolved_parent) = fs::canonicalize(parent)
    {
        return resolved_parent.join(name);
    }
    path.to_path_buf()
}

pub(crate) fn printable_input(keystroke: &Keystroke) -> Option<String> {
    if let Some(ch) = keystroke.key_char.as_deref()
        && !ch.is_empty()
        && !ch.chars().any(char::is_control)
    {
        return Some(ch.to_owned());
    }
    if keystroke.key == "space" {
        return Some(" ".to_owned());
    }
    let mut chars = keystroke.key.chars();
    let first = chars.next()?;
    if chars.next().is_none() && !first.is_control() {
        if keystroke.modifiers.shift {
            Some(first.to_uppercase().collect())
        } else {
            Some(first.to_string())
        }
    } else {
        None
    }
}
