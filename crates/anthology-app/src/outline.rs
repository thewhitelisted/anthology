use std::time::Instant;

use anthology_layout::Layout;
use anthology_parse::{BlockKind, Document};
use gpui::prelude::FluentBuilder;
use gpui::{
    Bounds, Context, FontWeight, InteractiveElement, ParentElement, Pixels,
    StatefulInteractiveElement, Styled, Window, div, px,
};

use crate::editor_view::{CODE_BLOCK_PAD_X, EditorView, HEADING_HANG_MAX};
use crate::shaper::pixels_to_f32;
use crate::ui_chrome::render_settings_row;
use crate::workspace_view::{ToggleOutline, WorkspaceView};

mod rail;
mod rows;
mod titles;

pub(crate) use rail::OutlineRailState;
pub use rows::{OutlineRow, listed_outline_start, outline_scroll_to_show};

pub const OUTLINE_RAIL_W: f32 = 200.0;
pub const OUTLINE_RAIL_MIN_W: f32 = 104.0;
pub const OUTLINE_MIN_INSET: f32 = 14.0;
pub const OUTLINE_MARKER_GAP: f32 = 4.0;
pub const OUTLINE_MIN_PANE_H: f32 = 160.0;
pub const OUTLINE_MIN_HEADINGS: usize = 2;
pub const OUTLINE_INDENT_STEP: f32 = 10.0;
pub const OUTLINE_MAX_INDENT_LEVELS: u8 = 2;
pub const OUTLINE_SCROLL_TOP_OFFSET: f32 = 12.0;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutlineHeading {
    pub level: u8,
    pub title: String,
    pub byte_offset: usize,
    pub content_offset: usize,
}

pub fn extract_document_headings(document: &Document, text: &str) -> Vec<OutlineHeading> {
    let mut headings = Vec::new();
    if document.len == 0 || text.is_empty() {
        return headings;
    }
    document.visit_blocks_in_range(0..document.len, |block_ref| {
        let base = block_ref.offset();
        let relative = block_ref.relative();
        for idx in relative.preorder() {
            let node = &relative[idx];
            if let BlockKind::Heading { level, content } = &node.kind {
                let title = titles::heading_title(text, base, content, &node.inlines);
                if title.is_empty() {
                    continue;
                }
                let byte_offset = base.saturating_add(node.span.start).min(text.len());
                let content_offset = base.saturating_add(content.span.start).min(text.len());
                headings.push(OutlineHeading {
                    level: *level,
                    title,
                    byte_offset,
                    content_offset,
                });
            }
        }
    });
    headings
}

pub fn active_heading_index(headings: &[OutlineHeading], active_offset: usize) -> Option<usize> {
    headings
        .partition_point(|heading| heading.byte_offset <= active_offset)
        .checked_sub(1)
}

pub fn heading_indent_px(level: u8, min_level: u8) -> f32 {
    f32::from(
        level
            .saturating_sub(min_level)
            .min(OUTLINE_MAX_INDENT_LEVELS),
    ) * OUTLINE_INDENT_STEP
}

pub fn available_left_margin(pane_width: f32, text_column_width: f32) -> f32 {
    if !pane_width.is_finite() || !text_column_width.is_finite() {
        return 0.0;
    }
    ((pane_width - text_column_width) * 0.5).max(0.0)
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OutlineRail {
    pub left: f32,
    pub width: f32,
}

pub fn outline_rail(left_margin: f32) -> Option<OutlineRail> {
    if !left_margin.is_finite() {
        return None;
    }
    let right_limit = left_margin + CODE_BLOCK_PAD_X - HEADING_HANG_MAX - OUTLINE_MARKER_GAP;
    let width = (right_limit - OUTLINE_MIN_INSET)
        .min(OUTLINE_RAIL_W)
        .floor();
    (width >= OUTLINE_RAIL_MIN_W).then_some(OutlineRail {
        left: right_limit - width,
        width,
    })
}

impl EditorView {
    pub fn outline_enabled(&self) -> bool {
        self.outline_enabled
    }

    pub fn root_bounds(&self) -> Option<Bounds<Pixels>> {
        self.last_root_bounds
    }

    pub fn set_outline_enabled(&mut self, enabled: bool, cx: &mut Context<Self>) {
        if self.outline_enabled != enabled {
            self.outline_enabled = enabled;
            cx.notify();
        }
    }

    pub fn outline_headings(&self) -> Vec<OutlineHeading> {
        let note = self.note.text();
        let text = note.text();
        extract_document_headings(note.document(), &text)
    }

    fn outline_left_margin(&self) -> f32 {
        let Some(root_bounds) = self.last_root_bounds else {
            return 0.0;
        };
        let pane_width = pixels_to_f32(root_bounds.size.width);
        let text_column_width = self.theme.max_measure + CODE_BLOCK_PAD_X * 2.0;
        (available_left_margin(pane_width, text_column_width) - self.gutter_width()).max(0.0)
    }

    pub fn is_outline_visible(&self) -> bool {
        if !self.outline_enabled {
            return false;
        }
        {
            let state = self.note.text();
            if state.download_state().is_some() || state.is_non_utf8() {
                return false;
            }
        }
        if outline_rail(self.outline_left_margin()).is_none() {
            return false;
        }
        if self
            .outline_rail
            .area_height
            .is_none_or(|height| height < OUTLINE_MIN_PANE_H)
        {
            return false;
        }
        let headings = self.outline_headings();
        headings.len() - listed_outline_start(&headings) >= OUTLINE_MIN_HEADINGS
    }

    fn active_outline_offset(&self) -> usize {
        let caret = self.note.text().cursor_offset();
        if self.outline_jump_pending {
            return caret;
        }
        let Some(layout) = self.last_layout.as_ref() else {
            return caret;
        };
        let scroll_y = self.note.text().scroll_y();
        let viewport_h = layout.viewport_height();
        let caret_line = layout.visual_line_layout_at(caret);
        if caret_line.y + caret_line.height >= scroll_y && caret_line.y <= scroll_y + viewport_h {
            return caret;
        }
        let lines = layout.lines();
        let idx = lines
            .partition_point(|line| line.y + line.height < scroll_y + OUTLINE_SCROLL_TOP_OFFSET);
        lines
            .get(idx)
            .or_else(|| lines.last())
            .map_or(caret, |line| line.range.start)
    }

    pub fn active_outline_heading_index(&self) -> Option<usize> {
        let headings = self.outline_headings();
        active_heading_index(&headings, self.active_outline_offset())
    }

    pub fn jump_to_heading(
        &mut self,
        byte_offset: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let text = self.note.state().text();
        let mut target = byte_offset.min(text.len());
        while target > 0 && !text.is_char_boundary(target) {
            target -= 1;
        }
        self.dismiss_overlays_and_jump_to_offset(target, cx);
        self.blink.input(Instant::now());
        window.focus(&self.focus_handle);
        self.outline_jump_pending = true;
    }

    pub(crate) fn finish_outline_jump(&mut self, layout: &mut Layout) {
        if !std::mem::take(&mut self.outline_jump_pending) {
            return;
        }
        let mut state = self.note.state();
        let line = layout.visual_line_layout_at(state.selection().head);
        let max_scroll = (layout.total_height() - layout.viewport_height()).max(0.0);
        let target_scroll = (line.y - OUTLINE_SCROLL_TOP_OFFSET).clamp(0.0, max_scroll);
        state.set_scroll_y(target_scroll);
        state.apply_scroll(layout);
    }

    pub(crate) fn render_root_bounds_tracker(&self, cx: &mut Context<Self>) -> gpui::AnyElement {
        self.bounds_tracker(cx, |view, bounds, cx| {
            let prev_width = view.last_root_bounds.map(|b| b.size.width);
            view.last_root_bounds = Some(bounds);
            if prev_width != Some(bounds.size.width) && view.outline_enabled {
                cx.notify();
            }
        })
    }
}

impl WorkspaceView {
    pub fn show_outline(&self) -> bool {
        self.settings().show_outline
    }

    pub fn toggle_outline(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let mut next = self.settings().clone();
        next.show_outline = !next.show_outline;
        self.apply_settings(next, true, window, cx);
    }

    pub(crate) fn on_toggle_outline(
        &mut self,
        _: &ToggleOutline,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_outline(window, cx);
    }

    pub(crate) fn render_outline_settings_row(&self, cx: &mut Context<Self>) -> gpui::Div {
        let theme = self.theme();
        let hover_bg = theme.hover;
        let current_outline = self.settings().show_outline;
        let outline_toggle = div()
            .id("settings-outline-toggle")
            .px(px(12.0))
            .h(px(26.0))
            .flex()
            .items_center()
            .rounded(px(6.0))
            .border_1()
            .cursor_pointer()
            .text_size(px(12.0))
            .font_weight(FontWeight::MEDIUM)
            .when(current_outline, |el| {
                el.bg(theme.accent)
                    .border_color(theme.accent)
                    .text_color(theme.accent_ink)
            })
            .when(!current_outline, |el| {
                el.bg(theme.surface_2)
                    .border_color(theme.border_strong)
                    .text_color(theme.text_secondary)
                    .hover(move |s| s.bg(hover_bg))
            })
            .child(if current_outline { "Enabled" } else { "Off" })
            .on_click(cx.listener(|this, _, window, cx| {
                cx.stop_propagation();
                this.toggle_outline(window, cx);
            }));
        render_settings_row("Document Outline", outline_toggle, theme)
    }
}

#[cfg(test)]
mod tests {
    use anthology_parse::parse;

    use super::*;

    #[test]
    fn extracts_atx_h1_through_h6_and_strips_hashes() {
        let text = concat!(
            "# First\n",
            "## Second ##\n",
            "### Third ###   \n",
            "#### Fourth\n",
            "##### Fifth ####\n",
            "###### Sixth\n",
            "## C# Language\n",
        );
        let doc = parse(text);
        let headings = extract_document_headings(&doc, text);
        let levels_and_titles: Vec<(u8, &str)> = headings
            .iter()
            .map(|h| (h.level, h.title.as_str()))
            .collect();
        assert_eq!(
            levels_and_titles,
            vec![
                (1, "First"),
                (2, "Second"),
                (3, "Third"),
                (4, "Fourth"),
                (5, "Fifth"),
                (6, "Sixth"),
                (2, "C# Language"),
            ]
        );
        assert_eq!(headings[0].byte_offset, 0);
        assert_eq!(headings[0].content_offset, 2);
        assert_eq!(
            &text[headings[1].byte_offset..headings[1].byte_offset + 9],
            "## Second"
        );
        assert_eq!(
            &text[headings[1].content_offset..headings[1].content_offset + 6],
            "Second"
        );
    }

    #[test]
    fn extracts_setext_headings_including_multiline() {
        let text = concat!(
            "Top Title\n",
            "=========\n\n",
            "Sub\nHeading\n",
            "-----------\n",
        );
        let doc = parse(text);
        let headings = extract_document_headings(&doc, text);
        assert_eq!(headings.len(), 2);
        assert_eq!(headings[0].level, 1);
        assert_eq!(headings[0].title, "Top Title");
        assert_eq!(headings[0].byte_offset, 0);
        assert_eq!(headings[1].level, 2);
        assert_eq!(headings[1].title, "Sub Heading");
    }

    #[test]
    fn skips_empty_headings_and_code_block_hashes() {
        let text = concat!(
            "#\n",
            "##   \n",
            "### ###\n",
            "# Visible One\n",
            "```md\n",
            "# Not a heading\n",
            "```\n",
            "## Visible Two\n",
        );
        let doc = parse(text);
        let headings = extract_document_headings(&doc, text);
        let titles: Vec<&str> = headings.iter().map(|h| h.title.as_str()).collect();
        assert_eq!(titles, vec!["Visible One", "Visible Two"]);
    }

    #[test]
    fn resolves_active_heading_for_caret_and_scroll_offsets() {
        let text = "Intro paragraph\n\n# Alpha\nBody A\n\n## Beta\nBody B\n\n### Gamma\nBody C\n";
        let doc = parse(text);
        let headings = extract_document_headings(&doc, text);
        assert_eq!(headings.len(), 3);
        assert_eq!(active_heading_index(&headings, 0), None);
        assert_eq!(
            active_heading_index(&headings, headings[0].byte_offset - 1),
            None
        );
        assert_eq!(
            active_heading_index(&headings, headings[0].byte_offset),
            Some(0)
        );
        assert_eq!(
            active_heading_index(&headings, headings[0].content_offset),
            Some(0)
        );
        assert_eq!(
            active_heading_index(&headings, headings[1].byte_offset - 1),
            Some(0)
        );
        assert_eq!(
            active_heading_index(&headings, headings[1].byte_offset),
            Some(1)
        );
        assert_eq!(
            active_heading_index(&headings, headings[2].byte_offset),
            Some(2)
        );
        assert_eq!(active_heading_index(&headings, text.len()), Some(2));
        assert_eq!(active_heading_index(&[], 0), None);
    }

    #[test]
    fn left_margin_and_indent_geometry() {
        assert_eq!(available_left_margin(1200.0, 748.0), 226.0);
        assert_eq!(available_left_margin(600.0, 748.0), 0.0);
        let rail = |margin| outline_rail(margin).map(|rail| (rail.left, rail.width));
        assert_eq!(rail(179.9), None);
        assert_eq!(rail(180.0), Some((14.0, 104.0)));
        assert_eq!(rail(196.0), Some((14.0, 120.0)));
        assert_eq!(rail(196.5), Some((14.5, 120.0)));
        assert_eq!(rail(276.0), Some((14.0, 200.0)));
        assert_eq!(rail(400.0), Some((138.0, 200.0)));
        assert_eq!(rail(f32::NAN), None);
        assert_eq!(rail(f32::INFINITY), None);
        assert_eq!(heading_indent_px(2, 2), 0.0);
        assert_eq!(heading_indent_px(3, 2), 10.0);
        assert_eq!(heading_indent_px(4, 2), 20.0);
        assert_eq!(heading_indent_px(6, 1), 20.0);
    }

    #[test]
    fn rail_stays_clear_of_the_widest_hanging_marker_at_every_margin() {
        let mut shown = 0;
        for tenth in 0..8000_u16 {
            let margin = f32::from(tenth) * 0.1;
            let Some(rail) = outline_rail(margin) else {
                assert_eq!(shown, 0, "the rail hides again at margin {margin}");
                continue;
            };
            shown += 1;
            let marker_left = margin + CODE_BLOCK_PAD_X - HEADING_HANG_MAX;
            assert!(
                rail.left + rail.width <= marker_left - OUTLINE_MARKER_GAP + 0.01,
                "margin {margin}: {rail:?} reaches the marker at {marker_left}"
            );
            assert!(rail.left >= OUTLINE_MIN_INSET - 0.01);
            assert!((OUTLINE_RAIL_MIN_W..=OUTLINE_RAIL_W).contains(&rail.width));
        }
        assert!(shown > 0);
    }
}
