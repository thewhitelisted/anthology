use anthology_parse::{Document, Edit, Inline, Span, parse, reparse};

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

fn run_fuzz_input(data: &[u8]) {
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

fn encode_case(initial: &str, edits: &[(u8, u8, &str)]) -> Vec<u8> {
    let init_bytes = initial.as_bytes();
    assert!(init_bytes.len() <= 255);
    let mut out = Vec::new();
    out.push(init_bytes.len() as u8);
    out.extend_from_slice(init_bytes);
    for &(a, b, ins) in edits {
        let ins_bytes = ins.as_bytes();
        assert!(ins_bytes.len() < 32);
        out.push(a);
        out.push(b);
        out.push(ins_bytes.len() as u8);
        out.extend_from_slice(ins_bytes);
    }
    out
}

#[test]
fn parse_incremental_seed_corpus_holds_invariants() {
    let cases = [
        encode_case("", &[(0, 0, "# Title\n"), (8, 8, "$$x$$"), (0, 2, "---\n")]),
        encode_case(
            "---\ntags: [a]\n---\n# H\n- [ ] Task @due(2026-12-01)\n",
            &[(0, 4, ""), (4, 4, "---\n"), (20, 22, "$$\n")],
        ),
        encode_case(
            "$$\na + b\n$$\n\n> quote\n> - [ ] nested $x$\n",
            &[(0, 3, ""), (10, 12, "```\n"), (0, 0, "```rust\n")],
        ),
        encode_case(
            "Line 1\r\nLine 2 $5 and $6 \\$7\r\n[link](<a > b.md>)\r\n",
            &[(6, 8, "\n"), (14, 15, "`"), (20, 20, "`")],
        ),
        encode_case(
            "Café **bold** _italic_ `code` #tag/sub\n",
            &[(0, 5, "日本語"), (10, 14, "*"), (2, 2, "\n---\n")],
        ),
        b"\x05---\n\n\x00\x00\x04---\n\x01\x03\x02$$\xff\xfe\x03abc".to_vec(),
    ];

    for case in &cases {
        run_fuzz_input(case);
    }
}
