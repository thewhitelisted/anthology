use std::fs;
use std::path::Path;

use anthology_app::agenda_view::AgendaState;
use anthology_app::backlinks::VaultBacklinksIndex;
use anthology_app::editor_state::EditorState;
use anthology_app::editor_view::{
    EditorView, count_words, utf8_offset_to_utf16, utf16_offset_to_utf8,
};
use anthology_app::file_tree::natural_cmp;
use anthology_app::math_cache::MathRenderCache;
use anthology_app::note_views::NoteView;
use anthology_app::pill::token_class;
use anthology_app::vault::DiskVault;
use anthology_app::workspace_view::{ToggleBacklinks, WorkspaceView};
use anthology_layout::{BlockHeightCache, Layout, LayoutConfig, MonospaceShaper};
use gpui::{Hsla, TestAppContext};
use jiff::civil::date;

#[test]
fn block_height_cache_sync_layout_matches_full_build_and_reuses_unchanged_blocks() {
    let mut text = String::new();
    for i in 0..40 {
        text.push_str(&format!(
            "# Heading {i}\n\nParagraph {i} with *emphasis* and `code`.\n\n"
        ));
    }
    let mut state = EditorState::from_text(text);
    let shaper = MonospaceShaper::default();
    let config = LayoutConfig {
        max_width: Some(480.0),
        viewport_height: 600.0,
    };
    let mut cache = BlockHeightCache::new();

    let initial_cached = state
        .build_layout_cached(&mut cache, &shaper, config)
        .expect("cached layout");
    let initial_full = state.build_layout(&shaper, config).expect("full layout");
    assert_eq!(initial_cached.lines(), initial_full.lines());
    assert_eq!(initial_cached.total_height(), initial_full.total_height());
    assert!(cache.last_stats().misses > 0);

    state.set_caret(25);
    let moved_cached = state
        .build_layout_cached(&mut cache, &shaper, config)
        .expect("moved cached layout");
    let moved_full = state
        .build_layout(&shaper, config)
        .expect("moved full layout");
    assert_eq!(moved_cached.lines(), moved_full.lines());
    assert!(cache.last_stats().hits > cache.last_stats().misses);
    assert!(cache.last_stats().misses <= 2);

    state.insert_text("xyz");
    let edited_cached = state
        .build_layout_cached(&mut cache, &shaper, config)
        .expect("edited cached layout");
    let edited_full = state
        .build_layout(&shaper, config)
        .expect("edited full layout");
    assert_eq!(edited_cached.lines(), edited_full.lines());
    assert!(cache.last_stats().hits > 70);
    assert!(cache.last_stats().misses <= 2);

    let _ = Layout::build(
        state.content().expect("content"),
        state.document(),
        state.cursor(),
        &shaper,
        config,
        token_class,
    );
}

#[test]
fn math_cache_evicts_lru_half_instead_of_clearing_all_entries() {
    let cache = MathRenderCache::new();
    let color = Hsla::black();
    for i in 0..512 {
        let tex = format!("x_{i} + 1");
        let _ = cache.render(&tex, false, 16.0, color);
    }
    assert_eq!(cache.stats().entries, 512);

    let hot_tex = "x_511 + 1";
    let _ = cache.render(hot_tex, false, 16.0, color);
    let hits_before = cache.stats().hits;

    let _ = cache.render("x_new + 2", false, 16.0, color);
    let stats_after_evict = cache.stats();
    assert!(stats_after_evict.entries >= 200);
    assert!(stats_after_evict.entries < 512);

    let _ = cache.render(hot_tex, false, 16.0, color);
    assert_eq!(cache.stats().hits, hits_before + 1);
}

#[test]
fn content_utf16_and_word_count_match_string_reference_without_cloning() {
    let sample = "Hello 🌍 café\n\tsecond  line 🚀✨ end\n";
    let mut state = EditorState::from_text(sample);
    let content = state.content().expect("content");

    for utf8_off in 0..=sample.len() + 2 {
        assert_eq!(
            content.utf8_to_utf16(utf8_off),
            utf8_offset_to_utf16(sample, utf8_off)
        );
    }
    let total_u16 = sample.encode_utf16().count();
    for utf16_off in 0..=total_u16 + 2 {
        assert_eq!(
            content.utf16_to_utf8(utf16_off),
            utf16_offset_to_utf8(sample, utf16_off)
        );
    }
    assert_eq!(state.word_count(), count_words(sample));
    assert_eq!(state.word_count(), count_words(sample));

    state.set_caret(sample.len());
    state.insert_text(" extra");
    assert_eq!(state.word_count(), count_words(&state.text()));
}

#[test]
fn agenda_preparsed_cache_and_open_note_count_track_mutations() {
    let today = date(2026, 12, 28);
    let mut agenda = AgendaState::empty(today);
    agenda.refresh_file_from_text(
        Path::new("a.md"),
        "- [ ] Ship #perf @due(2026-12-28)\n- [x] Done task #old\n",
    );
    agenda.refresh_file_from_text(
        Path::new("b.md"),
        "- [ ] Review PR #work @due(2026-12-29)\n",
    );
    assert_eq!(agenda.open_task_note_count(), 2);
    assert_eq!(agenda.visible_count(), 4);

    let today_items = agenda.section_items(anthology_vault::agenda::SectionKind::Today);
    assert_eq!(today_items.len(), 1);
    assert_eq!(today_items[0].title, "Ship");
    assert_eq!(today_items[0].inline_tags, vec!["#perf"]);

    agenda.remove_file(Path::new("b.md"));
    assert_eq!(agenda.open_task_note_count(), 1);
}

#[test]
fn backlinks_inverted_index_tracks_upsert_and_remove() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("target.md"), "# Target\n").expect("write target");
    fs::write(dir.path().join("a.md"), "See [Target](target.md).\n").expect("write a");
    fs::write(dir.path().join("b.md"), "No links here.\n").expect("write b");

    let vault = DiskVault::open(dir.path()).expect("open vault");
    let mut index = VaultBacklinksIndex::build_for_vault(&vault);
    assert_eq!(index.backlinks_for(Path::new("target.md")).len(), 1);

    index.upsert_file_text(Path::new("b.md"), "Now links to [Target](target.md).\n");
    assert_eq!(index.backlinks_for(Path::new("target.md")).len(), 2);

    index.upsert_file_text(Path::new("a.md"), "Removed link.\n");
    let remaining = index.backlinks_for(Path::new("target.md"));
    assert_eq!(remaining.len(), 1);
    assert_eq!(remaining[0].source_display, "b.md");

    index.remove_file(Path::new("b.md"));
    assert!(index.backlinks_for(Path::new("target.md")).is_empty());
}

#[test]
fn natural_cmp_orders_mixed_case_and_numbers_without_allocating() {
    let mut items = vec!["note10.md", "Note2.md", "note1.md", "note02.md", "alpha.md"];
    items.sort_by(|a, b| natural_cmp(a, b));
    assert_eq!(
        items,
        vec!["alpha.md", "note1.md", "Note2.md", "note02.md", "note10.md"]
    );
}

#[gpui::test]
fn editor_view_caches_shaped_lines_across_scroll_and_repaint(cx: &mut TestAppContext) {
    let mut body = String::new();
    for i in 0..80 {
        body.push_str(&format!(
            "Line {i}: quick brown fox jumps over the lazy dog.\n"
        ));
    }
    let state = EditorState::from_text(body);
    let (editor, cx) = cx.add_window_view(|_, cx| EditorView::new(NoteView::open(state), cx));
    cx.run_until_parked();

    let stats_initial = editor.read_with(cx, |ed, _| ed.shaped_line_cache().stats());
    assert!(stats_initial.misses > 0);

    editor.update(cx, |_, cx| cx.notify());
    cx.run_until_parked();

    let stats_after_repaint = editor.read_with(cx, |ed, _| ed.shaped_line_cache().stats());
    assert_eq!(stats_after_repaint.misses, stats_initial.misses);
    assert!(stats_after_repaint.hits > stats_initial.hits);
}

#[gpui::test]
fn workspace_builds_backlinks_lazily_when_panel_opens(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("target.md"), "# Target\n").expect("write target");
    fs::write(dir.path().join("source.md"), "Link [Target](target.md).\n").expect("write source");

    let vault = DiskVault::open(dir.path()).expect("open vault");
    let target_state = EditorState::open_file(&dir.path().join("target.md")).expect("open target");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        WorkspaceView::new(Some(Box::new(vault)), Some(target_state), None, window, cx)
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| ws.focus_current(window, cx));
    cx.run_until_parked();

    assert!(!workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.backlinks_state().entries().is_empty()));

    cx.dispatch_action(ToggleBacklinks);
    cx.run_until_parked();

    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.backlinks_state().entries().len()),
        1
    );
}
