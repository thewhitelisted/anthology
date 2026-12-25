use ropey::Rope;
use unicode_segmentation::{GraphemeCursor, GraphemeIncomplete};

pub const UNICODE_VERSION: (u64, u64, u64) = unicode_segmentation::UNICODE_VERSION;

fn chunk_ending_at(rope: &Rope, end: usize) -> (&str, usize) {
    let (chunk, chunk_start, _, _) = rope.chunk_at_byte(end - 1);
    (chunk, chunk_start)
}

fn incomplete(request: GraphemeIncomplete) -> ! {
    unreachable!(
        "every offset handed to the grapheme cursor is a char boundary inside the rope, and every chunk is the rope chunk it asked for, so it cannot report {request:?}"
    )
}

pub(crate) fn is_boundary(rope: &Rope, offset: usize) -> bool {
    let len = rope.len_bytes();
    if offset == 0 || offset == len {
        return true;
    }
    let (chunk, chunk_start, _, _) = rope.chunk_at_byte(offset);
    let mut cursor = GraphemeCursor::new(offset, len, true);
    loop {
        match cursor.is_boundary(chunk, chunk_start) {
            Ok(boundary) => return boundary,
            Err(GraphemeIncomplete::PreContext(end)) => {
                let (context, context_start) = chunk_ending_at(rope, end);
                cursor.provide_context(context, context_start);
            }
            Err(request) => incomplete(request),
        }
    }
}

pub(crate) fn next_boundary(rope: &Rope, offset: usize) -> Option<usize> {
    let len = rope.len_bytes();
    if offset == len {
        return None;
    }
    let (mut chunk, mut chunk_start, _, _) = rope.chunk_at_byte(offset);
    let mut cursor = GraphemeCursor::new(offset, len, true);
    loop {
        match cursor.next_boundary(chunk, chunk_start) {
            Ok(boundary) => return boundary,
            Err(GraphemeIncomplete::NextChunk) => {
                chunk_start += chunk.len();
                chunk = rope.chunk_at_byte(chunk_start).0;
            }
            Err(GraphemeIncomplete::PreContext(end)) => {
                let (context, context_start) = chunk_ending_at(rope, end);
                cursor.provide_context(context, context_start);
            }
            Err(request) => incomplete(request),
        }
    }
}

pub(crate) fn prev_boundary(rope: &Rope, offset: usize) -> Option<usize> {
    if offset == 0 {
        return None;
    }
    let (mut chunk, mut chunk_start, _, _) = rope.chunk_at_byte(offset);
    let mut cursor = GraphemeCursor::new(offset, rope.len_bytes(), true);
    loop {
        match cursor.prev_boundary(chunk, chunk_start) {
            Ok(boundary) => return boundary,
            Err(GraphemeIncomplete::PrevChunk) => {
                (chunk, chunk_start) = chunk_ending_at(rope, chunk_start);
            }
            Err(GraphemeIncomplete::PreContext(end)) => {
                let (context, context_start) = chunk_ending_at(rope, end);
                cursor.provide_context(context, context_start);
            }
            Err(request) => incomplete(request),
        }
    }
}
