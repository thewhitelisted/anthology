use anthology_parse::{BlockKind, Document};

pub const OUTLINE_RAIL_W: f32 = 168.0;
pub const OUTLINE_MIN_LEFT_MARGIN: f32 = 196.0;
pub const OUTLINE_MIN_HEADINGS: usize = 2;
pub const OUTLINE_INDENT_STEP: f32 = 10.0;
pub const OUTLINE_MAX_INDENT_LEVELS: u8 = 4;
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
                let mut parts = Vec::with_capacity(content.lines.len());
                for line in &content.lines {
                    let start = base.saturating_add(line.start);
                    let end = base.saturating_add(line.end);
                    if let Some(slice) = text.get(start..end) {
                        let trimmed = slice.trim();
                        if !trimmed.is_empty() {
                            parts.push(trimmed);
                        }
                    }
                }
                let title = parts.join(" ");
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

pub fn outline_left_inset(left_margin: f32) -> Option<f32> {
    if !left_margin.is_finite() || left_margin < OUTLINE_MIN_LEFT_MARGIN {
        return None;
    }
    let max_inset = (left_margin - OUTLINE_RAIL_W - 12.0).max(0.0);
    Some(
        ((left_margin - OUTLINE_RAIL_W) * 0.5)
            .clamp(16.0, 44.0)
            .min(max_inset),
    )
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
        assert_eq!(outline_left_inset(195.9), None);
        assert_eq!(outline_left_inset(196.0), Some(16.0));
        assert_eq!(outline_left_inset(240.0), Some(36.0));
        assert_eq!(outline_left_inset(400.0), Some(44.0));
        assert_eq!(heading_indent_px(2, 2), 0.0);
        assert_eq!(heading_indent_px(3, 2), 10.0);
        assert_eq!(heading_indent_px(6, 1), 40.0);
    }
}
