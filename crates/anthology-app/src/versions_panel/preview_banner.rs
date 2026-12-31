use gpui::{
    Context, FontWeight, InteractiveElement, IntoElement, MouseButton, ParentElement, SharedString,
    StatefulInteractiveElement, Styled, div, px,
};

use crate::icons::Icon;
use crate::ui_chrome::render_keycap;
use crate::versions::{format_version_timestamp, now_epoch_secs};
use crate::workspace_view::WorkspaceView;

use super::{VersionPreview, VersionsPanel};

impl VersionsPanel {
    pub(crate) fn render_preview_banner(
        view: &WorkspaceView,
        preview: &VersionPreview,
        cx: &mut Context<WorkspaceView>,
    ) -> impl IntoElement + use<> {
        let theme = view.theme();
        let hover_bg = theme.hover;
        let formatted = format_version_timestamp(preview.entry.timestamp, now_epoch_secs());
        let label = format!(
            "Previewing {} \u{00B7} {} \u{00B7} read-only",
            formatted,
            preview.entry.source_label()
        );
        div()
            .id("version-preview-banner")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .w_full()
            .h(px(36.0))
            .px(px(16.0))
            .bg(theme.accent_soft)
            .border_b_1()
            .border_color(theme.accent_line)
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .text_color(theme.text)
                    .child(Icon::History.render(14.0, theme.accent))
                    .child(SharedString::from(label)),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .child(
                        div()
                            .id("preview-back-to-current")
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_size(px(12.0))
                            .text_color(theme.text)
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .child("Back to current")
                            .child(render_keycap("Esc", theme))
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.exit_version_preview(window, cx);
                            })),
                    )
                    .child(
                        div()
                            .id("preview-restore-version")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.accent)
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent_ink)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .child("Restore this version")
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.restore_previewed_version(window, cx);
                            })),
                    ),
            )
    }
}
