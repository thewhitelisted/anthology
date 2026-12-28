use std::ops::Range;

use anthology_parse::{Document, Inline};
use anthology_text::{Content, PositionError};

pub fn emphasis_delimiters_in_range(document: &Document, range: Range<usize>) -> Vec<Range<usize>> {
    let mut delimiters = Vec::new();
    document.visit_blocks_in_range(range, |block| {
        let offset = block.offset();
        for node in block.relative().nodes() {
            for inline in &node.inlines {
                if let Inline::Emphasis { span, content, .. }
                | Inline::Strong { span, content, .. } = inline
                {
                    delimiters.push((offset + span.start)..(offset + content.start));
                    delimiters.push((offset + content.end)..(offset + span.end));
                }
            }
        }
    });
    delimiters
}

pub fn emphasis_delimiters(document: &Document) -> Vec<Range<usize>> {
    emphasis_delimiters_in_range(document, 0..document.len)
}

pub fn emphasis_word_at(
    content: &Content,
    document: &Document,
    at: usize,
) -> Result<Range<usize>, PositionError> {
    let range = match content
        .line_column(at)
        .and_then(|(line, _)| content.line_range(line))
    {
        Ok(line_range) => line_range,
        Err(_) => 0..document.len,
    };
    content.word_at_with_delimiters(at, &emphasis_delimiters_in_range(document, range))
}
