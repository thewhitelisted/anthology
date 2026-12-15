use std::ops::Range;

use anthology_parse::{Document, Inline};
use anthology_text::{Content, PositionError};

pub fn emphasis_delimiters(document: &Document) -> Vec<Range<usize>> {
    let mut delimiters = Vec::new();
    for block in document.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Emphasis { span, content, .. }
                | Inline::Strong { span, content, .. } = inline
                {
                    delimiters.push(span.start..content.start);
                    delimiters.push(content.end..span.end);
                }
            }
        }
    }
    delimiters
}

pub fn emphasis_word_at(
    content: &Content,
    document: &Document,
    at: usize,
) -> Result<Range<usize>, PositionError> {
    content.word_at_with_delimiters(at, &emphasis_delimiters(document))
}
