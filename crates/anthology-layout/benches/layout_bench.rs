use anthology_layout::{
    BlockHeightCache, CursorState, Layout, LayoutConfig, MonospaceShaper, TokenClass,
};
use anthology_parse::{Edit, parse, reparse};
use anthology_text::{Loaded, TextBuffer};
use criterion::{Criterion, black_box, criterion_group, criterion_main};

fn classify_token(raw: &str) -> TokenClass {
    if raw.starts_with("@due(") || raw.starts_with("@sched(") || raw.starts_with("@every(") {
        TokenClass::Pill
    } else if raw.starts_with('@') {
        TokenClass::Invalid
    } else {
        TokenClass::Plain
    }
}

fn multi_hundred_block_markdown(sections: usize) -> String {
    let mut text = String::from("---\ntags: [layout, bench]\naliases: [Layout Bench]\n---\n\n");
    for i in 0..sections {
        text.push_str(&format!("# Heading {i}\n\n"));
        text.push_str(&format!(
            "Paragraph {i} with **bold**, *italic*, `code_{i}`, $x_{i}^2 + y_{i}^2$, and [note {i}](notes/n{i}.md) that wraps across visual lines at standard editor column width.\n\n"
        ));
        text.push_str(&format!(
            "- [ ] Task {i} @due(2026-12-{:02}) !high #work\n- [x] Done {i}\n\n",
            (i % 28) + 1
        ));
        if i % 4 == 0 {
            text.push_str(&format!("$$\n\\sum_{{k=1}}^{{{i}}} k^2\n$$\n\n"));
        } else if i % 4 == 1 {
            text.push_str(&format!("```rust\nfn b{i}() -> usize {{ {i} }}\n```\n\n"));
        } else {
            text.push_str(&format!("> Blockquote {i} with inline $a + b$.\n\n"));
        }
    }
    text
}

fn load_buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => panic!("generated markdown must be valid UTF-8"),
    }
}

fn bench_layout(c: &mut Criterion) {
    let base_text = multi_hundred_block_markdown(80);
    let base_buf = load_buffer(&base_text);
    let base_doc = parse(&base_text);
    assert!(base_doc.block_count() >= 300);

    let mid = base_text.len() / 2;
    let needle = "Paragraph ";
    let rel = base_text[mid..].find(needle).expect("needle");
    let at = mid + rel + needle.len();
    let mut edited_text = String::with_capacity(base_text.len() + 1);
    edited_text.push_str(&base_text[..at]);
    edited_text.push('x');
    edited_text.push_str(&base_text[at..]);
    let edit = Edit {
        start: at,
        old_end: at,
        new_end: at + 1,
    };
    let edited_buf = load_buffer(&edited_text);
    let edited_doc = reparse(&base_doc, &edited_text, edit)
        .expect("reparse")
        .document;

    let shaper = MonospaceShaper::default();
    let config = LayoutConfig {
        max_width: Some(640.0),
        viewport_height: 800.0,
    };
    let cursor_base = CursorState::bar(at);
    let cursor_edited = CursorState::bar(at + 1);

    let mut cache = BlockHeightCache::new();
    let warm = cache.sync(
        &base_buf,
        &base_doc,
        cursor_base,
        &shaper,
        config,
        classify_token,
    );
    assert!(warm.misses >= 300);

    let check_inc = cache.sync(
        &edited_buf,
        &edited_doc,
        cursor_edited,
        &shaper,
        config,
        classify_token,
    );
    assert!(check_inc.hits >= 250);
    assert!(check_inc.misses <= 2);

    let mut group = c.benchmark_group("anthology_layout");
    group.bench_function("layout_build_full_300_blocks", |b| {
        b.iter(|| {
            Layout::build(
                black_box(&base_buf),
                black_box(&base_doc),
                black_box(cursor_base),
                &shaper,
                config,
                classify_token,
            )
        });
    });

    let mut toggle = false;
    group.bench_function("height_cache_incremental_single_block_edit", |b| {
        b.iter(|| {
            toggle = !toggle;
            if toggle {
                cache.sync(
                    black_box(&base_buf),
                    black_box(&base_doc),
                    black_box(cursor_base),
                    &shaper,
                    config,
                    classify_token,
                )
            } else {
                cache.sync(
                    black_box(&edited_buf),
                    black_box(&edited_doc),
                    black_box(cursor_edited),
                    &shaper,
                    config,
                    classify_token,
                )
            }
        });
    });
    group.finish();
}

criterion_group!(benches, bench_layout);
criterion_main!(benches);
