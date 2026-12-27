use anthology_layout::{
    BlockHeightCache, CursorState, Layout, LayoutConfig, MonospaceShaper, TokenClass,
};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};

fn plain(_: &str) -> TokenClass {
    TokenClass::Plain
}

fn buffer(s: &str) -> TextBuffer {
    match TextBuffer::load(s.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn assert_cache_matches_layout(cache: &BlockHeightCache, layout: &Layout) {
    assert_eq!(cache.total_visual_lines(), layout.line_count());
    assert!((cache.total_height() - layout.total_height()).abs() < 1e-4);

    let mut idx = 0usize;
    for entry in cache.entries() {
        assert_eq!(entry.visual_lines.start, idx);
        let mut y = entry.y_start;
        for (&height, &range) in entry.line_heights.iter().zip(&entry.line_ranges) {
            let expected = &layout.lines()[idx];
            assert_eq!(range, expected.range, "visual line {idx} range");
            assert!(
                (height - expected.height).abs() < 1e-4,
                "visual line {idx} height"
            );
            assert!((y - expected.y).abs() < 1e-4, "visual line {idx} y");
            y += height;
            idx += 1;
        }
        assert_eq!(entry.visual_lines.end, idx);
    }
    assert_eq!(idx, layout.line_count());
}

#[test]
fn height_cache_matches_full_layout_across_variable_height_blocks() {
    let text = concat!(
        "---\n",
        "tags: [math, notes]\n",
        "---\n\n",
        "# Title Heading\n\n",
        "A paragraph with inline $x^2 + y^2 = z^2$ math and enough words to wrap across multiple visual lines cleanly.\n\n",
        "$$\n",
        "\\int_0^1 x^2 dx = \\frac{1}{3}\n",
        "$$\n\n",
        "> A quoted paragraph that also wraps when the viewport is narrow.\n\n",
        "## Second Section\n\n",
        "- [ ] first task\n",
        "- [x] done task\n",
    );
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let config = LayoutConfig {
        max_width: Some(160.0),
        viewport_height: 200.0,
    };
    let cursor = CursorState::bar(text.len());

    let layout = Layout::build(&buf, &doc, cursor, &shaper, config, plain);
    let mut cache = BlockHeightCache::new();
    let first = cache.sync(&buf, &doc, cursor, &shaper, config, plain);
    assert_eq!(first.hits, 0);
    assert_eq!(first.misses, cache.block_count());
    assert_cache_matches_layout(&cache, &layout);

    for line in layout.lines() {
        let mid_y = line.y + line.height * 0.5;
        let (vl_idx, vl_range, vl_y, vl_h) = cache.visual_line_at_y(mid_y).expect("line at y");
        assert_eq!(vl_range, line.range);
        assert!((vl_y - line.y).abs() < 1e-4);
        assert!((vl_h - line.height).abs() < 1e-4);
        assert_eq!(layout.lines()[vl_idx].range, line.range);
        if !line.range.is_empty() {
            let cached_y = cache.y_of_offset(line.range.start).expect("y of offset");
            assert!((cached_y - line.y).abs() < 1e-4);
        }
    }

    let visible = cache.visible_blocks(0.0, 120.0);
    assert!(!visible.is_empty());
    assert!(visible.first().unwrap().y_start <= 0.0);
    assert!(visible.last().unwrap().y_start < 120.0);
}

#[test]
fn height_cache_hits_on_unchanged_and_invalidates_only_edited_or_revealed_blocks() {
    let mut blocks = Vec::new();
    for i in 0..20 {
        blocks.push(format!("Paragraph {i} with some text to measure."));
    }
    let text = blocks.join("\n\n");
    let buf = buffer(&text);
    let doc = parse(&text);
    let shaper = MonospaceShaper::default();
    let config = LayoutConfig {
        max_width: Some(240.0),
        viewport_height: 300.0,
    };

    let mut cache = BlockHeightCache::new();
    let initial = cache.sync(&buf, &doc, CursorState::bar(0), &shaper, config, plain);
    assert_eq!(initial.hits, 0);
    assert!(initial.misses >= 20);

    let same = cache.sync(&buf, &doc, CursorState::bar(0), &shaper, config, plain);
    assert_eq!(same.misses, 0);
    assert_eq!(same.hits, cache.block_count());

    let p10_off = text.find("Paragraph 10").expect("p10");
    let moved = cache.sync(
        &buf,
        &doc,
        CursorState::bar(p10_off),
        &shaper,
        config,
        plain,
    );
    assert_eq!(moved.misses, 2);
    assert_eq!(moved.hits, cache.block_count() - 2);

    blocks[10] =
        "Paragraph 10 was edited to be much longer so it wraps onto a second visual line easily."
            .to_owned();
    let edited_text = blocks.join("\n\n");
    let edited_buf = buffer(&edited_text);
    let edited_doc = parse(&edited_text);
    let edited_cursor = CursorState::bar(edited_text.find("Paragraph 10").expect("p10 edited"));
    let after_edit = cache.sync(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        config,
        plain,
    );
    assert_eq!(after_edit.misses, 1);
    assert_eq!(after_edit.hits, cache.block_count() - 1);

    let full = Layout::build(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        config,
        plain,
    );
    assert_cache_matches_layout(&cache, &full);

    let resized_config = LayoutConfig {
        max_width: Some(120.0),
        viewport_height: 300.0,
    };
    let after_resize = cache.sync(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        resized_config,
        plain,
    );
    assert_eq!(after_resize.hits, 0);
    assert_eq!(after_resize.misses, cache.block_count());
    let full_resized = Layout::build(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        resized_config,
        plain,
    );
    assert_cache_matches_layout(&cache, &full_resized);

    let p5_off = edited_text.find("Paragraph 5").expect("p5");
    cache.invalidate_range(p5_off..p5_off + 5);
    let after_targeted = cache.sync(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        resized_config,
        plain,
    );
    assert_eq!(after_targeted.misses, 1);
    assert_eq!(after_targeted.hits, cache.block_count() - 1);

    cache.invalidate_all();
    let after_clear = cache.sync(
        &edited_buf,
        &edited_doc,
        edited_cursor,
        &shaper,
        resized_config,
        plain,
    );
    assert_eq!(after_clear.hits, 0);
    assert_eq!(after_clear.misses, cache.block_count());
}
