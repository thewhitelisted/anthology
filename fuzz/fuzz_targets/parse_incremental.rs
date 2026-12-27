#![no_main]

use anthology_parse::{Document, Edit, Inline, Span, parse, reparse};
use libfuzzer_sys::fuzz_target;

fn snap_char_boundary(text: &str, byte_idx: usize) -> usize {
    let mut pos = byte_idx.min(text.len());
    while pos > 0 && !text.is_char_boundary(pos) {
        pos -= 1;
    }
    pos
}

fn check_span(text: &str, span: Span) {
    assert!(span.start <= span.end);
    assert!(span.end <= text.len());
    assert!(text.is_char_boundary(span.start));
    assert!(text.is_char_boundary(span.end));
}

fn check_inline(text: &str, inline: &Inline) {
    match inline {
        Inline::Link {
            span,
            label,
            target,
            title,
            ..
        } => {
            check_span(text, *span);
            check_span(text, *label);
            check_span(text, *target);
            if let Some(t) = title {
                check_span(text, *t);
            }
        }
        Inline::Autolink { span, target } => {
            check_span(text, *span);
            check_span(text, *target);
        }
        Inline::EmailAutolink { span, address } => {
            check_span(text, *span);
            check_span(text, *address);
        }
        Inline::Tag { span, name, .. } => {
            check_span(text, *span);
            check_span(text, *name);
        }
        Inline::TaskToken { span, name, arg } => {
            check_span(text, *span);
            check_span(text, *name);
            check_span(text, *arg);
        }
        Inline::Priority { span, .. } | Inline::Html { span } => {
            check_span(text, *span);
        }
        Inline::Code { span, content } | Inline::Math { span, content, .. } => {
            check_span(text, *span);
            check_span(text, content.span);
        }
        Inline::Emphasis { span, content, .. } | Inline::Strong { span, content, .. } => {
            check_span(text, *span);
            check_span(text, *content);
        }
    }
}

fn check_document_invariants(text: &str, doc: &Document) {
    assert_eq!(doc.len, text.len());
    let mut prev_end = 0usize;
    for block in doc.blocks() {
        let span = block.span();
        check_span(text, span);
        assert!(span.start >= prev_end);
        prev_end = span.end;
        for idx in block.preorder() {
            let node = &block[idx];
            check_span(text, node.span);
            for inline in &node.inlines {
                check_inline(text, inline);
            }
        }
    }
}

fn fuzz_parse_incremental(data: &[u8]) {
    if data.len() < 4 {
        return;
    }
    let init_len = usize::from(data[0]).min(data.len().saturating_sub(1));
    let mut text = String::from_utf8_lossy(&data[1..1 + init_len]).into_owned();
    let mut doc = parse(&text);
    check_document_invariants(&text, &doc);

    let mut cursor = 1 + init_len;
    let mut steps = 0usize;
    while cursor + 3 <= data.len() && steps < 16 {
        let raw_a = usize::from(data[cursor]);
        let raw_b = usize::from(data[cursor + 1]);
        let ins_len = usize::from(data[cursor + 2]) % 32;
        cursor += 3;
        let take = ins_len.min(data.len().saturating_sub(cursor));
        let inserted = String::from_utf8_lossy(&data[cursor..cursor + take]).into_owned();
        cursor += take;

        let len = text.len();
        let a = if len == 0 {
            0
        } else {
            snap_char_boundary(&text, raw_a % (len + 1))
        };
        let b = if len == 0 {
            0
        } else {
            snap_char_boundary(&text, raw_b % (len + 1))
        };
        let (start, old_end) = if a <= b { (a, b) } else { (b, a) };

        let mut next = String::with_capacity(len - (old_end - start) + inserted.len());
        next.push_str(&text[..start]);
        next.push_str(&inserted);
        next.push_str(&text[old_end..]);

        let edit = Edit {
            start,
            old_end,
            new_end: start + inserted.len(),
        };
        let reparsed = reparse(&doc, &next, edit).expect("consistent edit");
        let fresh = parse(&next);
        assert_eq!(reparsed.document, fresh);
        check_span(&next, reparsed.region);
        check_document_invariants(&next, &reparsed.document);

        text = next;
        doc = reparsed.document;
        steps += 1;
    }
}

fuzz_target!(|data: &[u8]| {
    fuzz_parse_incremental(data);
});
