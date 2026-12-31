use std::path::PathBuf;

use gpui::{AnyElement, FontWeight, IntoElement, SharedString, div, prelude::*, px};

use crate::icons::Icon;
use crate::integrity::{BANNER_H, BYTE_MARKER_RADIUS, NonUtf8Span, NonUtf8View, reveal_in_finder};
use crate::theme::EditorTheme;

pub(crate) fn render_fuzzy_highlighted(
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
            let segment = std::mem::take(&mut current);
            row = if in_match {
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
            };
        }
        in_match = matched;
        current.push(ch);
    }
    if !current.is_empty() {
        row = if in_match {
            row.child(
                div()
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.accent)
                    .border_b_1()
                    .border_color(theme.accent_line)
                    .child(SharedString::from(current)),
            )
        } else {
            row.child(
                div()
                    .text_color(theme.text)
                    .child(SharedString::from(current)),
            )
        };
    }
    row
}

pub(crate) fn render_non_utf8_banner(
    theme: &EditorTheme,
    view: &NonUtf8View,
    path: Option<PathBuf>,
) -> AnyElement {
    let hover_bg = theme.hover;
    div()
        .id("non-utf8-banner")
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .gap(px(12.0))
        .w_full()
        .min_h(px(BANNER_H))
        .px(px(16.0))
        .py(px(6.0))
        .bg(theme.surface_2)
        .border_b_1()
        .border_color(theme.border)
        .font_family(theme.ui_font_family)
        .text_size(px(12.5))
        .child(
            div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(8.0))
                .flex_1()
                .text_color(theme.text_secondary)
                .child(Icon::Lock.render(14.0, theme.text_secondary))
                .child(SharedString::from(view.banner_text())),
        )
        .when_some(path, |el, target| {
            el.child(
                div()
                    .id("non-utf8-reveal")
                    .flex()
                    .items_center()
                    .h(px(24.0))
                    .px(px(10.0))
                    .rounded(px(5.0))
                    .bg(theme.surface)
                    .border_1()
                    .border_color(theme.border_strong)
                    .text_color(theme.text)
                    .font_weight(FontWeight::MEDIUM)
                    .cursor_pointer()
                    .hover(move |s| s.bg(hover_bg))
                    .child("Reveal in Finder")
                    .on_click(move |_, _, cx| {
                        cx.stop_propagation();
                        let _ = reveal_in_finder(&target);
                    }),
            )
        })
        .into_any_element()
}

pub(crate) fn render_non_utf8_viewer(
    theme: &EditorTheme,
    view: &NonUtf8View,
    padding_x: f32,
) -> AnyElement {
    let mut container = div()
        .id("non-utf8-viewer")
        .flex()
        .flex_col()
        .items_center()
        .flex_1()
        .w_full()
        .overflow_y_scroll()
        .px(px(padding_x))
        .py(px(28.0))
        .gap(px(4.0))
        .font_family(theme.mono_font_family)
        .text_size(px(13.5));

    for line in &view.lines {
        let mut row = div()
            .flex()
            .flex_row()
            .flex_wrap()
            .items_center()
            .gap(px(2.0))
            .w_full()
            .max_w(px(theme.max_measure))
            .child(
                div()
                    .w(px(36.0))
                    .text_size(px(11.5))
                    .text_color(theme.text_muted)
                    .child(SharedString::from(line.line_number.to_string())),
            );
        for span in &line.spans {
            match span {
                NonUtf8Span::Text(text) => {
                    row = row.child(
                        div()
                            .text_color(theme.text)
                            .child(SharedString::from(text.clone())),
                    );
                }
                NonUtf8Span::BadByte { byte, .. } => {
                    row = row.child(
                        div()
                            .px(px(4.0))
                            .py(px(1.0))
                            .rounded(px(BYTE_MARKER_RADIUS))
                            .bg(theme.warning_soft)
                            .border_1()
                            .border_color(theme.warning_line)
                            .font_family(theme.mono_font_family)
                            .text_size(px(10.5))
                            .text_color(theme.warning)
                            .child(SharedString::from(NonUtf8Span::hex_label(*byte))),
                    );
                }
            }
        }
        container = container.child(row);
    }

    container.into_any_element()
}
