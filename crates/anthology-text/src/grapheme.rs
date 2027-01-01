use ropey::Rope;
use unicode_segmentation::{GraphemeCursor, GraphemeIncomplete, UnicodeSegmentation};

pub const UNICODE_VERSION: (u64, u64, u64) = unicode_segmentation::UNICODE_VERSION;

pub fn graphemes(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.grapheme_indices(true)
}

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
    let bytes = chunk.as_bytes();
    let rel = offset - chunk_start;
    let curr = bytes[rel];
    if curr < 0x80 {
        let prev = if rel > 0 {
            bytes[rel - 1]
        } else {
            rope.byte(offset - 1)
        };
        if prev < 0x80 {
            return !(prev == b'\r' && curr == b'\n');
        }
    }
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
    let bytes = chunk.as_bytes();
    let rel = offset - chunk_start;
    let curr = bytes[rel];
    if curr < 0x80 {
        if offset + 1 == len {
            return Some(len);
        }
        let next = if rel + 1 < bytes.len() {
            bytes[rel + 1]
        } else {
            rope.byte(offset + 1)
        };
        if next < 0x80 {
            return Some(if curr == b'\r' && next == b'\n' {
                offset + 2
            } else {
                offset + 1
            });
        }
    }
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
    let (chunk, chunk_start, _, _) = rope.chunk_at_byte(offset - 1);
    let bytes = chunk.as_bytes();
    let rel = offset - 1 - chunk_start;
    let prev = bytes[rel];
    if prev < 0x80 {
        if offset == 1 {
            return Some(0);
        }
        let prev2 = if rel > 0 {
            bytes[rel - 1]
        } else {
            rope.byte(offset - 2)
        };
        if prev2 < 0x80 {
            return Some(if prev2 == b'\r' && prev == b'\n' {
                offset - 2
            } else {
                offset - 1
            });
        }
    }
    let (mut chunk, mut chunk_start) = if offset == rope.len_bytes() {
        (chunk, chunk_start)
    } else {
        let (c, s, _, _) = rope.chunk_at_byte(offset);
        (c, s)
    };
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
