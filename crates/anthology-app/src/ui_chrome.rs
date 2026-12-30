use gpui::{Div, FontWeight, SharedString, div, prelude::*, px};

use crate::theme::EditorTheme;

pub fn render_keycap(label: &str, theme: &EditorTheme) -> Div {
    div()
        .h(px(18.0))
        .min_w(px(18.0))
        .px(px(5.0))
        .flex()
        .flex_none()
        .items_center()
        .justify_center()
        .rounded(px(4.0))
        .bg(theme.surface_2)
        .border_1()
        .border_b_2()
        .border_color(theme.border_strong)
        .text_size(px(10.5))
        .font_weight(FontWeight::MEDIUM)
        .text_color(theme.text_secondary)
        .child(SharedString::from(label.to_owned()))
}

pub fn render_keybind_footer(
    hints: &[(&str, &str)],
    right_text: Option<&str>,
    theme: &EditorTheme,
) -> Div {
    let mut left = div()
        .flex()
        .flex_row()
        .items_center()
        .gap(px(12.0))
        .min_w_0()
        .overflow_hidden();

    for (key, action) in hints {
        let mut pair = div()
            .flex()
            .flex_row()
            .flex_none()
            .items_center()
            .gap(px(4.0))
            .child(render_keycap(key, theme));
        if !action.is_empty() {
            pair = pair.child(
                div()
                    .text_size(px(11.0))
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
        .gap(px(12.0))
        .w_full()
        .h(px(30.0))
        .flex_none()
        .px(px(12.0))
        .bg(theme.surface_2)
        .border_t_1()
        .border_color(theme.border)
        .font_family(theme.ui_font_family)
        .child(left)
        .when_some(right_text, |bar, text| {
            bar.child(
                div()
                    .flex_none()
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .whitespace_nowrap()
                    .child(SharedString::from(text.to_owned())),
            )
        })
}
