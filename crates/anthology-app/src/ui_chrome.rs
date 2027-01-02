use gpui::{Div, FontWeight, SharedString, div, prelude::*, px};

use crate::theme::EditorTheme;

pub fn render_keycap(label: &str, theme: &EditorTheme) -> Div {
    div()
        .h(px(16.0))
        .min_w(px(16.0))
        .px(px(4.0))
        .flex()
        .flex_none()
        .items_center()
        .justify_center()
        .rounded(px(3.5))
        .bg(theme.surface_2)
        .border_1()
        .border_b_2()
        .border_color(theme.border_strong)
        .text_size(px(10.0))
        .font_weight(FontWeight::MEDIUM)
        .text_color(theme.text_secondary)
        .child(SharedString::from(label.to_owned()))
}

fn render_keybind_footer_with_spacing(
    hints: &[(&str, &str)],
    right_text: Option<&str>,
    theme: &EditorTheme,
    pad_x: f32,
    pair_gap: f32,
    inner_gap: f32,
    label_size: f32,
) -> Div {
    let mut left = div()
        .flex()
        .flex_row()
        .items_center()
        .gap(px(pair_gap))
        .min_w_0()
        .overflow_hidden();

    for (key, action) in hints {
        let mut pair = div()
            .flex()
            .flex_row()
            .flex_none()
            .items_center()
            .gap(px(inner_gap))
            .child(render_keycap(key, theme));
        if !action.is_empty() {
            pair = pair.child(
                div()
                    .text_size(px(label_size))
                    .text_color(theme.text_muted)
                    .whitespace_nowrap()
                    .child(SharedString::from((*action).to_owned())),
            );
        }
        left = left.child(pair);
    }

    div()
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .gap(px(pair_gap))
        .w_full()
        .h(px(30.0))
        .flex_none()
        .px(px(pad_x))
        .bg(theme.surface_2)
        .border_t_1()
        .border_color(theme.border)
        .font_family(theme.ui_font_family)
        .child(left)
        .when_some(right_text, |bar, text| {
            bar.child(
                div()
                    .flex_none()
                    .text_size(px(label_size))
                    .text_color(theme.text_muted)
                    .whitespace_nowrap()
                    .child(SharedString::from(text.to_owned())),
            )
        })
}

pub fn render_keybind_footer(
    hints: &[(&str, &str)],
    right_text: Option<&str>,
    theme: &EditorTheme,
) -> Div {
    render_keybind_footer_with_spacing(hints, right_text, theme, 12.0, 12.0, 4.0, 11.0)
}

pub fn render_keybind_footer_compact(
    hints: &[(&str, &str)],
    right_text: Option<&str>,
    theme: &EditorTheme,
) -> Div {
    render_keybind_footer_with_spacing(hints, right_text, theme, 8.0, 8.0, 3.5, 10.5)
}

pub fn render_settings_row(label: &str, control: impl IntoElement, theme: &EditorTheme) -> Div {
    div()
        .flex()
        .flex_row()
        .items_center()
        .justify_between()
        .child(
            div()
                .text_size(px(13.0))
                .text_color(theme.text)
                .child(SharedString::from(label.to_owned())),
        )
        .child(control)
}
