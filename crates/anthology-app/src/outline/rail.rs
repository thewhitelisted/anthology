use std::rc::Rc;

use gpui::prelude::FluentBuilder;
use gpui::{
    AnyElement, App, Bounds, ContentMask, Context, Entity, Font, Hsla, InteractiveElement,
    IntoElement, MouseButton, ParentElement, Pixels, ScrollHandle, ShapedLine, SharedString,
    StatefulInteractiveElement, Styled, TextRun, Window, canvas, div, fill, font,
    linear_color_stop, linear_gradient, point, px,
};

use super::fit::{OutlineInk, OutlinePlace, OutlineSpace};
use super::hold::{heading_at_caret, only_changed_at};
use super::rows::{
    MeasureTitle, OUTLINE_ROW_LINE_H, OUTLINE_ROW_PAD_Y, OutlineRow, build_rows,
    listed_outline_heading, outline_scroll_to_show,
};
use super::{OutlineHeading, active_heading_index};
use crate::a11y::a11y_tooltip;
use crate::editor_state::EditStamp;
use crate::editor_view::{EditorView, heading_hang_offset, run_baseline_offset};
use crate::shaper::pixels_to_f32;
use crate::theme::SYSTEM_UI_MEDIUM;
use anthology_layout::RunStyle;

const ROW_FONT_SIZE: f32 = 11.5;
const EDGE_FADE_H: f32 = 28.0;
const MARKER_CLEARANCE: f32 = 6.0;
const MARKER_FADE_W: f32 = 24.0;

type ContentKey = (Option<EditStamp>, f32);
type CaretKey = (Option<EditStamp>, usize);

struct RailContent {
    headings: Vec<OutlineHeading>,
    rows: Vec<OutlineRow>,
    fonts: RowFonts,
    ink: OutlineInk,
}

#[derive(Clone)]
struct Settled {
    space: OutlineSpace,
    place: OutlinePlace,
    caret_heading: Option<usize>,
    content: Rc<RailContent>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Followed {
    row: usize,
    viewport: f32,
    width: f32,
}

#[derive(Default)]
pub(crate) struct OutlineRailState {
    pub(super) space_below_banner: Option<f32>,
    content: Option<(ContentKey, Rc<RailContent>)>,
    settled: Option<Settled>,
    caret_heading: Option<(CaretKey, Option<usize>)>,
    scroll: ScrollHandle,
    followed: Option<Followed>,
}

struct RowFonts {
    rest: Font,
    current: Font,
}

impl RowFonts {
    fn new(family: &'static str) -> Self {
        Self {
            rest: font(family),
            current: Font {
                weight: SYSTEM_UI_MEDIUM,
                ..font(family)
            },
        }
    }

    fn of_row(&self, is_current: bool) -> &Font {
        if is_current {
            &self.current
        } else {
            &self.rest
        }
    }
}

fn title_run(font: &Font, color: Hsla, len: usize) -> TextRun {
    TextRun {
        len,
        font: font.clone(),
        color,
        background_color: None,
        underline: None,
        strikethrough: None,
    }
}

struct RowText<'a> {
    window: &'a Window,
    font: &'a Font,
}

struct LineInk {
    left: f32,
    right: f32,
    top: f32,
    bottom: f32,
}

impl RowText<'_> {
    fn shape(&self, text: &str) -> ShapedLine {
        self.window.text_system().shape_line(
            SharedString::from(text.to_owned()),
            px(ROW_FONT_SIZE),
            &[title_run(self.font, gpui::black(), text.len())],
            None,
        )
    }

    fn ink(&self, text: &str) -> LineInk {
        let shaped = self.shape(text);
        let width = pixels_to_f32(shaped.width);
        let baseline = run_baseline_offset(&shaped, OUTLINE_ROW_LINE_H);
        let system = self.window.text_system();
        let font_id = system.resolve_font(self.font);
        let glyph = |ch: char| {
            system
                .typographic_bounds(font_id, px(ROW_FONT_SIZE), ch)
                .ok()
                .map(|bounds| bounds.map(pixels_to_f32))
        };
        let left = text.chars().next().and_then(glyph);
        let right = text
            .char_indices()
            .next_back()
            .and_then(|(at, ch)| Some(pixels_to_f32(shaped.x_for_index(at)) + glyph(ch)?.right()));
        let visible = || {
            text.chars()
                .filter(|ch| !ch.is_whitespace())
                .filter_map(glyph)
        };
        LineInk {
            left: left.map_or(0.0, |bounds| bounds.origin.x),
            right: right.unwrap_or(width),
            top: baseline
                - visible()
                    .map(|bounds| bounds.origin.y + bounds.size.height)
                    .reduce(f32::max)
                    .unwrap_or(baseline),
            bottom: baseline
                - visible()
                    .map(|bounds| bounds.origin.y)
                    .reduce(f32::min)
                    .unwrap_or(0.0),
        }
    }
}

impl MeasureTitle for RowText<'_> {
    fn width(&self, text: &str) -> f32 {
        pixels_to_f32(self.shape(text).width)
    }

    fn first_break(&self, text: &str, room: f32) -> Option<usize> {
        let lines = self
            .window
            .text_system()
            .shape_text(
                SharedString::from(text.to_owned()),
                px(ROW_FONT_SIZE),
                &[title_run(self.font, gpui::black(), text.len())],
                Some(px(room)),
                None,
            )
            .ok()?;
        let line = lines.first()?;
        let boundary = line.wrap_boundaries().first()?;
        let run = line.runs().get(boundary.run_ix)?;
        Some(run.glyphs.get(boundary.glyph_ix)?.index)
    }
}

fn list_ink(rows: &[OutlineRow], rest: &RowText, current: &RowText) -> OutlineInk {
    let lines = || rows.iter().flat_map(|row| &row.lines);
    let right = |text: &RowText| {
        lines()
            .map(|line| text.ink(line).right)
            .fold(0.0_f32, f32::max)
    };
    let first = rows.first().and_then(|row| row.lines.first());
    let last = rows.last();
    OutlineInk {
        left: lines()
            .map(|line| rest.ink(line).left)
            .reduce(f32::min)
            .unwrap_or(0.0),
        right_rest: right(rest),
        right_current: right(current),
        top: OUTLINE_ROW_PAD_Y + first.map_or(0.0, |line| rest.ink(line).top),
        bottom: last.map_or(0.0, |row| {
            let last_line_top = row.bottom() - OUTLINE_ROW_PAD_Y - OUTLINE_ROW_LINE_H;
            last_line_top + row.lines.last().map_or(0.0, |line| rest.ink(line).bottom)
        }),
    }
}

fn paint_title(
    editor: &Entity<EditorView>,
    lines: &[SharedString],
    font: &Font,
    bounds: Bounds<Pixels>,
    window: &mut Window,
    cx: &mut App,
) {
    let view = editor.read(cx);
    let page = view.theme.bg;
    let limit = view.outline_text_limit(bounds);
    let mask = limit.map(|limit| ContentMask {
        bounds: Bounds::from_corners(
            point(bounds.left() - px(4.0), bounds.top() - px(4.0)),
            point(
                limit.max(bounds.left() - px(4.0)),
                bounds.bottom() + px(4.0),
            ),
        ),
    });
    let color = window.text_style().color;
    window.with_content_mask(mask, |window| {
        let mut origin = bounds.origin;
        for line in lines {
            let shaped = window.text_system().shape_line(
                line.clone(),
                px(ROW_FONT_SIZE),
                &[title_run(font, color, line.len())],
                None,
            );
            let _ = shaped.paint(origin, px(OUTLINE_ROW_LINE_H), window, cx);
            origin.y += px(OUTLINE_ROW_LINE_H);
        }
        if let Some(limit) = limit {
            let fade = Bounds::from_corners(
                point(limit - px(MARKER_FADE_W), bounds.top() - px(4.0)),
                point(limit, bounds.bottom() + px(4.0)),
            );
            window.paint_quad(fill(
                fade,
                linear_gradient(
                    90.0,
                    linear_color_stop(page.opacity(0.0), 0.0),
                    linear_color_stop(page, 1.0),
                ),
            ));
        }
    });
}

fn edge_fade(editor: Entity<EditorView>, angle: f32) -> gpui::Canvas<()> {
    canvas(
        |_, _, _| (),
        move |bounds, (), window, cx| {
            let view = editor.read(cx);
            let page = view.theme.bg;
            let right = view.outline_text_limit(bounds).unwrap_or(bounds.right());
            if right > bounds.left() {
                window.paint_quad(fill(
                    Bounds::from_corners(bounds.origin, point(right, bounds.bottom())),
                    linear_gradient(
                        angle,
                        linear_color_stop(page, 0.0),
                        linear_color_stop(page.opacity(0.0), 1.0),
                    ),
                ));
            }
        },
    )
    .absolute()
    .left_0()
    .w_full()
    .h(px(EDGE_FADE_H))
}

impl EditorView {
    pub fn outline_scroll(&self) -> f32 {
        -pixels_to_f32(self.outline_rail.scroll.offset().y)
    }

    pub fn outline_rows(&self) -> &[OutlineRow] {
        self.outline_rail
            .content
            .as_ref()
            .map_or(&[], |(_, content)| &content.rows)
    }

    pub fn outline_text_limit(&self, text: Bounds<Pixels>) -> Option<Pixels> {
        let layout = self.last_layout.as_ref()?;
        let canvas = self.last_bounds()?;
        let note_top = canvas.top() - px(self.note.text().scroll_y());
        let reach =
            px(MARKER_CLEARANCE) + self.theme.font_size_for_style(RunStyle::SyntaxRevealed) * 0.5;
        let middle = |y: f32, height: f32| note_top + px(y + height * 0.5);
        let lines = layout.lines();
        let first = lines.partition_point(|line| middle(line.y, line.height) + reach <= text.top());
        lines[first..]
            .iter()
            .take_while(|line| note_top + px(line.y) < text.bottom() + reach)
            .filter(|line| middle(line.y, line.height) - reach < text.bottom())
            .map(heading_hang_offset)
            .filter(|hang| *hang > 0.0)
            .map(|hang| canvas.left() + px(self.content_left_offset() - hang - MARKER_CLEARANCE))
            .reduce(Pixels::min)
            .filter(|limit| *limit < text.right())
    }

    pub(crate) fn render_outline_area_tracker(&self, cx: &mut Context<Self>) -> AnyElement {
        self.bounds_tracker(cx, |view, bounds, cx| {
            let height = view
                .last_root_bounds
                .map(|root| pixels_to_f32(root.bottom() - bounds.top()));
            if view.outline_rail.space_below_banner != height {
                view.outline_rail.space_below_banner = height;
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

    fn outline_content(&mut self, room: f32, window: &Window) -> Rc<RailContent> {
        let key = (self.note.text().edit_stamp(), room);
        if let Some((cached, content)) = &self.outline_rail.content
            && *cached == key
        {
            return content.clone();
        }
        let fonts = RowFonts::new(self.theme.ui_font_family);
        let text = |is_current| RowText {
            window,
            font: fonts.of_row(is_current),
        };
        let current = text(true);
        let headings = self.outline_headings();
        let rows = build_rows(&headings, room, &current);
        let content = Rc::new(RailContent {
            ink: list_ink(&rows, &text(false), &current),
            headings,
            rows,
            fonts,
        });
        self.outline_rail.content = Some((key, content.clone()));
        content
    }

    fn caret_heading(&mut self) -> Option<usize> {
        let note = self.note.text();
        let key = (note.edit_stamp(), note.cursor_offset());
        if let Some((cached, heading)) = self.outline_rail.caret_heading
            && cached == key
        {
            return heading;
        }
        let heading = heading_at_caret(note.document(), &note.text(), key.1);
        drop(note);
        self.outline_rail.caret_heading = Some((key, heading));
        heading
    }

    fn place_outline(&mut self, space: OutlineSpace, content: &Rc<RailContent>) -> OutlinePlace {
        let caret_heading = self.caret_heading();
        let held = self.outline_rail.settled.as_ref().filter(|settled| {
            settled.space == space
                && caret_heading.is_some_and(|at| {
                    settled.caret_heading.is_none_or(|before| before == at)
                        && (Rc::ptr_eq(&settled.content, content)
                            || only_changed_at(&settled.content.headings, &content.headings, at))
                })
        });
        let place = match held {
            Some(settled) => space.hold(settled.place, &content.ink),
            None => space.place(&content.ink),
        };
        self.outline_rail.settled = Some(Settled {
            space,
            place,
            caret_heading,
            content: content.clone(),
        });
        place
    }

    pub(crate) fn render_contents_outline(
        &mut self,
        window: &Window,
        cx: &mut Context<Self>,
    ) -> Option<AnyElement> {
        if !self.outline_enabled {
            return None;
        }
        let space = self.outline_space()?;
        let room = space.text_width()?;
        let content = self.outline_content(room, window);
        let rows = &content.rows;
        if rows.is_empty() {
            return None;
        }
        let place = self.place_outline(space, &content);
        let current = active_heading_index(&content.headings, self.active_outline_offset())
            .and_then(|at| listed_outline_heading(&content.headings, at))
            .and_then(|at| rows.iter().position(|row| row.heading == at));

        let list_height = rows.last().map_or(0.0, OutlineRow::bottom);
        let (top, viewport) = space.viewport(place.top, list_height);
        let width = content.ink.right_current.ceil();
        let max_scroll = (list_height - viewport).max(0.0);
        let scroll = self.follow_current_row(rows, current, room, viewport, list_height);

        let text_color = self.theme.text;
        let muted_color = self.theme.text_muted;
        let mut list = div()
            .id("editor-contents-outline-list")
            .flex()
            .flex_col()
            .size_full()
            .overflow_y_scroll()
            .track_scroll(&self.outline_rail.scroll);
        for (idx, row) in rows.iter().enumerate() {
            let is_current = current == Some(idx);
            let target_offset = row.target_offset;
            let editor = cx.entity();
            let lines = row.lines.clone();
            let row_font = content.fonts.of_row(is_current).clone();
            let title = div()
                .debug_selector(move || format!("editor-outline-title-{idx}"))
                .w_full()
                .h(px(row.text_height()))
                .child(
                    canvas(
                        |_, _, _| (),
                        move |bounds, (), window, cx| {
                            paint_title(&editor, &lines, &row_font, bounds, window, cx);
                        },
                    )
                    .size_full(),
                );
            let element = div()
                .id(("editor-outline-heading", idx))
                .debug_selector(move || format!("editor-outline-row-{idx}"))
                .flex_none()
                .w_full()
                .h(px(row.height()))
                .cursor_pointer()
                .text_color(if is_current { text_color } else { muted_color })
                .hover(move |style| style.text_color(text_color))
                .when(row.is_clipped, |el| {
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
                        .when(is_current, |el| {
                            el.debug_selector(|| "editor-outline-active-heading".to_owned())
                        })
                        .size_full()
                        .py(px(OUTLINE_ROW_PAD_Y))
                        .child(title),
                );
            list = list.child(element);
        }

        Some(
            div()
                .id("editor-contents-outline")
                .debug_selector(|| "editor-contents-outline".to_owned())
                .absolute()
                .top(px(top))
                .left(px(place.left))
                .w(px(width))
                .h(px(viewport))
                .on_mouse_down(MouseButton::Left, |_, _, cx| {
                    cx.stop_propagation();
                })
                .when(max_scroll > 0.0, |el| {
                    el.on_scroll_wheel(|_, _, cx| cx.stop_propagation())
                })
                .child(list)
                .when(scroll > 1.0, |el| {
                    el.child(edge_fade(cx.entity(), 180.0).top_0())
                })
                .when(scroll < max_scroll - 1.0, |el| {
                    el.child(edge_fade(cx.entity(), 0.0).bottom_0())
                })
                .into_any_element(),
        )
    }

    fn follow_current_row(
        &mut self,
        rows: &[OutlineRow],
        current: Option<usize>,
        width: f32,
        viewport: f32,
        content_h: f32,
    ) -> f32 {
        let state = &mut self.outline_rail;
        let offset = -pixels_to_f32(state.scroll.offset().y);
        let followed = current.map(|row| Followed {
            row,
            viewport,
            width,
        });
        let scroll = match current.and_then(|row| rows.get(row)) {
            Some(row) if state.followed != followed => outline_scroll_to_show(
                offset,
                row.top,
                row.bottom(),
                viewport,
                content_h,
                EDGE_FADE_H,
            ),
            _ => offset.clamp(0.0, (content_h - viewport).max(0.0)),
        };
        state.followed = followed;
        if scroll != offset {
            state.scroll.set_offset(point(px(0.0), px(-scroll)));
        }
        scroll
    }
}

#[cfg(test)]
mod tests {
    use gpui::FontWeight;

    use super::*;

    #[test]
    fn rows_differ_only_in_weight_and_every_run_keeps_its_row_font() {
        let fonts = RowFonts::new(".SystemUIFont");
        assert_eq!(fonts.of_row(false).weight, FontWeight::NORMAL);
        assert_eq!(fonts.of_row(true).weight, SYSTEM_UI_MEDIUM);
        assert_eq!(fonts.of_row(true).family, fonts.of_row(false).family);
        for is_current in [false, true] {
            let font = fonts.of_row(is_current);
            let measured = title_run(font, gpui::black(), 5);
            let painted = title_run(font, gpui::white(), 5);
            assert_eq!(measured.font, *font);
            assert_eq!(painted.font, *font);
        }
    }
}
