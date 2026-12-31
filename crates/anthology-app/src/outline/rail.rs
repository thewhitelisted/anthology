use std::rc::Rc;

use gpui::prelude::FluentBuilder;
use gpui::{
    AnyElement, Bounds, Context, Font, FontWeight, InteractiveElement, IntoElement, MouseButton,
    ParentElement, Pixels, ScrollHandle, SharedString, StatefulInteractiveElement, Styled, TextRun,
    Window, canvas, div, font, linear_color_stop, linear_gradient, point, px,
};

use super::rows::{
    OUTLINE_ROW_LINE_H, OUTLINE_ROW_PAD_Y, OutlineRow, build_rows, listed_outline_start,
    outline_scroll_to_show,
};
use super::{
    OUTLINE_MIN_HEADINGS, OUTLINE_MIN_PANE_H, OutlineHeading, OutlineRail, active_heading_index,
    outline_rail,
};
use crate::a11y::a11y_tooltip;
use crate::editor_state::EditStamp;
use crate::editor_view::{CANVAS_PAD_Y, EditorView, run_baseline_offset};
use crate::shaper::pixels_to_f32;
use anthology_layout::{Emphasis, RunStyle};

const ROW_FONT_SIZE: f32 = 12.0;
const BAR_W: f32 = 2.0;
const BAR_OFFSET: f32 = 9.0;
const BAR_INSET_Y: f32 = 6.0;
const BAR_ROOM: f32 = 12.0;
const BOTTOM_GAP: f32 = 24.0;
const FADE_H: f32 = 28.0;

#[derive(Debug, Clone, Copy, PartialEq)]
struct ContentKey {
    stamp: Option<EditStamp>,
    width: f32,
    body_font_size: f32,
}

struct RailContent {
    headings: Vec<OutlineHeading>,
    start: usize,
    rows: Vec<OutlineRow>,
    top: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Followed {
    row: usize,
    viewport: f32,
    width: f32,
}

#[derive(Default)]
pub(crate) struct OutlineRailState {
    pub(super) area_height: Option<f32>,
    content: Option<(ContentKey, Rc<RailContent>)>,
    scroll: ScrollHandle,
    followed: Option<Followed>,
}

fn title_run(font: &Font, len: usize) -> TextRun {
    TextRun {
        len,
        font: font.clone(),
        color: gpui::black(),
        background_color: None,
        underline: None,
        strikethrough: None,
    }
}

fn baseline(window: &Window, font: &Font, font_size: Pixels, line_height: f32) -> f32 {
    let shaped =
        window
            .text_system()
            .shape_line("H".into(), font_size, &[title_run(font, 1)], None);
    run_baseline_offset(&shaped, line_height)
}

fn wrapped_line_count(window: &Window, font: &Font, text: &str, width: f32) -> usize {
    window
        .text_system()
        .shape_text(
            SharedString::from(text.to_owned()),
            px(ROW_FONT_SIZE),
            &[title_run(font, text.len())],
            Some(px(width)),
            None,
        )
        .map_or(1, |lines| {
            lines
                .iter()
                .map(|line| line.wrap_boundaries().len() + 1)
                .sum()
        })
}

impl EditorView {
    pub fn outline_scroll(&self) -> f32 {
        -pixels_to_f32(self.outline_rail.scroll.offset().y)
    }

    pub(crate) fn render_outline_area_tracker(&self, cx: &mut Context<Self>) -> AnyElement {
        self.bounds_tracker(cx, |view, bounds, cx| {
            let height = Some(pixels_to_f32(bounds.size.height));
            if view.outline_rail.area_height != height {
                view.outline_rail.area_height = height;
                if view.outline_enabled {
                    cx.notify();
                }
            }
        })
    }

    pub(super) fn bounds_tracker(
        &self,
        cx: &mut Context<Self>,
        record: impl Fn(&mut Self, Bounds<Pixels>, &mut Context<Self>) + 'static,
    ) -> AnyElement {
        let editor = cx.entity();
        canvas(
            move |bounds, _, cx| editor.update(cx, |view, cx| record(view, bounds, cx)),
            |_, _, _, _| {},
        )
        .absolute()
        .inset_0()
        .into_any_element()
    }

    fn outline_content(&mut self, rail: OutlineRail, window: &Window) -> Rc<RailContent> {
        let key = ContentKey {
            stamp: self.note.text().edit_stamp(),
            width: rail.width,
            body_font_size: self.theme.body_font_size,
        };
        if let Some((cached, content)) = &self.outline_rail.content
            && *cached == key
        {
            return content.clone();
        }
        let row_font = font(self.theme.ui_font_family);
        let headings = self.outline_headings();
        let start = listed_outline_start(&headings);
        let rows = build_rows(&headings[start..], rail.width, |text, width| {
            wrapped_line_count(window, &row_font, text, width)
        });
        let h1 = RunStyle::Heading(1, Emphasis::NONE);
        let title_baseline = baseline(
            window,
            &self.theme.font_for_style(h1),
            self.theme.font_size_for_style(h1),
            self.theme.line_height_for_style(h1),
        );
        let row_baseline = baseline(window, &row_font, px(ROW_FONT_SIZE), OUTLINE_ROW_LINE_H);
        let top = CANVAS_PAD_Y + title_baseline - OUTLINE_ROW_PAD_Y - row_baseline;
        let content = Rc::new(RailContent {
            headings,
            start,
            rows,
            top: (top * 2.0).round() * 0.5,
        });
        self.outline_rail.content = Some((key, content.clone()));
        content
    }

    pub(crate) fn render_contents_outline(
        &mut self,
        window: &Window,
        cx: &mut Context<Self>,
    ) -> Option<AnyElement> {
        if !self.outline_enabled {
            return None;
        }
        let rail = outline_rail(self.outline_left_margin())?;
        let area_height = self
            .outline_rail
            .area_height
            .filter(|height| *height >= OUTLINE_MIN_PANE_H)?;
        let content = self.outline_content(rail, window);
        let rows = &content.rows;
        if rows.len() < OUTLINE_MIN_HEADINGS {
            return None;
        }
        let active = active_heading_index(&content.headings, self.active_outline_offset())
            .and_then(|heading| heading.checked_sub(content.start));

        let content_h = rows.last().map_or(0.0, OutlineRow::bottom);
        let viewport = content_h.min(area_height - content.top - BOTTOM_GAP);
        let max_scroll = (content_h - viewport).max(0.0);
        let scroll = self.follow_active_row(rows, active, rail.width, viewport, content_h);

        let text_color = self.theme.text;
        let muted_color = self.theme.text_muted;
        let mut list = div()
            .id("editor-contents-outline-list")
            .flex()
            .flex_col()
            .size_full()
            .pl(px(BAR_ROOM))
            .overflow_y_scroll()
            .track_scroll(&self.outline_rail.scroll);
        for (idx, row) in rows.iter().enumerate() {
            let is_active = active == Some(idx);
            let target_offset = row.target_offset;
            let row_height = row.height();
            let element = div()
                .id(("editor-outline-heading", idx))
                .debug_selector(move || format!("editor-outline-row-{idx}"))
                .relative()
                .flex_none()
                .w_full()
                .h(px(row_height))
                .mt(px(row.gap_above))
                .pl(px(row.indent))
                .py(px(OUTLINE_ROW_PAD_Y))
                .font_family(self.theme.ui_font_family)
                .font_weight(FontWeight::NORMAL)
                .text_size(px(ROW_FONT_SIZE))
                .line_height(px(OUTLINE_ROW_LINE_H))
                .cursor_pointer()
                .text_color(if is_active { text_color } else { muted_color })
                .hover(move |style| style.text_color(text_color))
                .when(row.is_clipped(), |el| {
                    el.tooltip(a11y_tooltip(row.title.clone(), self.theme.clone()))
                })
                .on_mouse_down(
                    MouseButton::Left,
                    cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        this.jump_to_heading(target_offset, window, cx);
                    }),
                )
                .child(
                    div()
                        .debug_selector(move || format!("editor-outline-title-{idx}"))
                        .w(px(rail.width - row.indent))
                        .child(row.shown.clone()),
                )
                .when(is_active, |el| {
                    el.child(
                        div()
                            .debug_selector(|| "editor-outline-active-heading".to_owned())
                            .absolute()
                            .inset_0()
                            .child(
                                div()
                                    .debug_selector(|| "editor-outline-active-bar".to_owned())
                                    .absolute()
                                    .left(px(-BAR_OFFSET))
                                    .top(px(BAR_INSET_Y))
                                    .w(px(BAR_W))
                                    .h(px(row_height - BAR_INSET_Y * 2.0))
                                    .rounded(px(BAR_W * 0.5))
                                    .bg(text_color),
                            ),
                    )
                });
            list = list.child(element);
        }

        let page = self.theme.bg;
        let fade = |angle: f32| {
            div()
                .absolute()
                .left_0()
                .w_full()
                .h(px(FADE_H))
                .bg(linear_gradient(
                    angle,
                    linear_color_stop(page, 0.0),
                    linear_color_stop(page.opacity(0.0), 1.0),
                ))
        };
        Some(
            div()
                .id("editor-contents-outline")
                .absolute()
                .top(px(content.top))
                .left(px(rail.left - BAR_ROOM))
                .w(px(rail.width + BAR_ROOM))
                .h(px(viewport))
                .on_mouse_down(MouseButton::Left, |_, _, cx| {
                    cx.stop_propagation();
                })
                .when(max_scroll > 0.0, |el| {
                    el.on_scroll_wheel(|_, _, cx| cx.stop_propagation())
                })
                .child(list)
                .when(scroll > 1.0, |el| el.child(fade(180.0).top_0()))
                .when(scroll < max_scroll - 1.0, |el| {
                    el.child(fade(0.0).bottom_0())
                })
                .into_any_element(),
        )
    }

    fn follow_active_row(
        &mut self,
        rows: &[OutlineRow],
        active: Option<usize>,
        width: f32,
        viewport: f32,
        content_h: f32,
    ) -> f32 {
        let state = &mut self.outline_rail;
        let current = -pixels_to_f32(state.scroll.offset().y);
        let followed = active.map(|row| Followed {
            row,
            viewport,
            width,
        });
        let scroll = match active.and_then(|row| rows.get(row)) {
            Some(row) if state.followed != followed => {
                outline_scroll_to_show(current, row.top, row.bottom(), viewport, content_h, FADE_H)
            }
            _ => current.clamp(0.0, (content_h - viewport).max(0.0)),
        };
        state.followed = followed;
        if scroll != current {
            state.scroll.set_offset(point(px(0.0), px(-scroll)));
        }
        scroll
    }
}
