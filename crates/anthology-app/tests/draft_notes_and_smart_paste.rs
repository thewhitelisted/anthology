use std::fs;
use std::path::Path;
use std::time::Duration;

use anthology_app::vault::DiskVault;
use anthology_app::workspace_view::UNSAVED_CLOSE_VIM;
use anthology_app::{
    ActiveModal, CloseActiveTab, EditorState, EditorView, LinkDestination, NewNote, NoteView, Save,
    WorkspaceView, bind_editor_keys, bind_workspace_keys, derive_draft_stem, find_any_link_at,
    resolve_draft_save_path, smart_paste_text,
};
use anthology_parse::{Inline, parse};
use gpui::{
    ClipboardItem, Entity, Focusable, TestAppContext, VisualContext, VisualTestContext, px, size,
};

fn open_vault_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
    initial_note: Option<&str>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|app| {
        bind_editor_keys(app);
        bind_workspace_keys(app);
    });
    let vault = DiskVault::open(root).expect("open local vault");
    let root_buf = root.to_path_buf();
    let initial = initial_note.map(|rel| root_buf.join(rel));
    let (workspace, cx) = cx.add_window_view(move |window, cx| {
        let initial_state = initial
            .as_deref()
            .map(|path| EditorState::open_file(path).expect("open initial note"));
        let view = WorkspaceView::new(Some(Box::new(vault)), initial_state, None, window, cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn open_editor<'a>(
    cx: &'a mut TestAppContext,
    initial: &str,
) -> (Entity<EditorView>, &'a mut VisualTestContext) {
    cx.update(|app| {
        bind_editor_keys(app);
    });
    let initial = initial.to_owned();
    let (editor, cx) = cx.add_window_view(move |window, cx| {
        let view = EditorView::new(NoteView::open(EditorState::from_text(initial)), cx);
        window.focus(&view.focus_handle(cx));
        view
    });
    cx.run_until_parked();
    (editor, cx)
}

fn md_files_in(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    if let Ok(entries) = fs::read_dir(dir) {
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".md") {
                out.push(name);
            }
        }
    }
    out.sort();
    out
}

#[test]
fn derive_draft_stem_handles_headings_first_lines_sanitization_and_length_cap() {
    assert_eq!(derive_draft_stem(""), "Untitled");
    assert_eq!(derive_draft_stem("   \n\t\n  "), "Untitled");
    assert_eq!(derive_draft_stem("# Project Ideas\nBody"), "Project Ideas");
    assert_eq!(
        derive_draft_stem("intro line\n\n## Deep Dive ##\nMore"),
        "Deep Dive"
    );
    assert_eq!(
        derive_draft_stem("Buy groceries tomorrow\nMilk and eggs"),
        "Buy groceries tomorrow"
    );
    assert_eq!(
        derive_draft_stem("---\ntags: [a]\n---\n# Quarterly Plan\nNotes"),
        "Quarterly Plan"
    );
    assert_eq!(
        derive_draft_stem("---\ntags: [a]\n---\nFirst body line"),
        "First body line"
    );
    assert_eq!(
        derive_draft_stem("# A/B:C\\D*E?F\"G<H>I|J   K"),
        "ABCDEFGHIJ K"
    );
    assert_eq!(derive_draft_stem("# ///:::***..."), "Untitled");
    assert_eq!(derive_draft_stem("# Notes.md"), "Notes");

    assert_eq!(
        derive_draft_stem("```sh\n# install\n```\n## Setup"),
        "Setup"
    );
    assert_eq!(derive_draft_stem("```sh\n# install\n```\nHello"), "Hello");
    assert_eq!(derive_draft_stem("- a\n  ~~~\n  # nested\n  ~~~\n"), "- a");
    assert_eq!(derive_draft_stem("```sh\n# install\n"), "Untitled");
    assert_eq!(derive_draft_stem("# ???\nReal title"), "Real title");
    let stacked = format!("# e{}\nPlain", "\u{301}".repeat(80));
    assert_eq!(derive_draft_stem(&stacked), "Plain");

    let long_heading = format!("# {}", "a".repeat(90));
    let stem = derive_draft_stem(&long_heading);
    assert_eq!(stem.chars().count(), 60);
}

#[test]
fn resolve_draft_save_path_deduplicates_existing_files() {
    let dir = tempfile::tempdir().expect("tempdir");
    assert_eq!(
        resolve_draft_save_path(dir.path(), ""),
        dir.path().join("Untitled.md")
    );
    fs::write(dir.path().join("Untitled.md"), "").expect("write untitled");
    assert_eq!(
        resolve_draft_save_path(dir.path(), ""),
        dir.path().join("Untitled 2.md")
    );
    fs::write(dir.path().join("Project Ideas.md"), "# Project Ideas\n").expect("write ideas");
    assert_eq!(
        resolve_draft_save_path(dir.path(), "# Project Ideas\nBody"),
        dir.path().join("Project Ideas 2.md")
    );
}

#[gpui::test]
fn cmd_n_then_cmd_w_empty_draft_writes_zero_files_and_shows_no_modal(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    assert!(md_files_in(dir.path()).is_empty());

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert!(md_files_in(dir.path()).is_empty());
}

#[gpui::test]
fn cmd_n_then_cmd_s_empty_draft_saves_untitled_and_dedupes(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (_workspace, cx) = open_vault_workspace(cx, dir.path(), None);

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    assert!(md_files_in(dir.path()).is_empty());

    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert_eq!(md_files_in(dir.path()), vec!["Untitled.md"]);

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert_eq!(
        md_files_in(dir.path()),
        vec!["Untitled 2.md", "Untitled.md"]
    );
}

#[gpui::test]
fn cmd_n_type_heading_and_cmd_s_smart_names_and_enables_autosave(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    workspace.update(cx, |ws, cx| {
        ws.set_autosave_delay(Duration::from_millis(50), cx);
    });

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("draft editor");

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("# Project Ideas\nBody");
        ed.schedule_autosave_if_needed(cx);
        cx.notify();
    });
    cx.executor().advance_clock(Duration::from_millis(200));
    cx.run_until_parked();
    assert!(
        md_files_in(dir.path()).is_empty(),
        "autosave must not materialize unnamed drafts"
    );

    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert_eq!(md_files_in(dir.path()), vec!["Project Ideas.md"]);
    assert_eq!(
        fs::read_to_string(dir.path().join("Project Ideas.md")).expect("read saved"),
        "# Project Ideas\nBody"
    );
    editor.read_with(cx, |ed, _| {
        assert!(!ed.note().text().is_draft());
        assert_eq!(
            ed.note()
                .text()
                .file_path()
                .and_then(Path::file_name)
                .and_then(|n| n.to_str()),
            Some("Project Ideas.md")
        );
    });

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("\nMore");
        ed.schedule_autosave_if_needed(cx);
        cx.notify();
    });
    cx.executor().advance_clock(Duration::from_millis(200));
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(dir.path().join("Project Ideas.md")).expect("read autosaved"),
        "# Project Ideas\nBody\nMore"
    );
}

#[gpui::test]
fn cmd_w_on_non_empty_draft_opens_confirm_sheet_with_smart_name(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("draft editor");
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().insert_text("# Quick Note\nSome content");
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.active_modal(), Some(ActiveModal::ConfirmCloseTab));
        let confirm = ws.confirm_close_state().expect("confirm close state");
        assert!(confirm.is_draft);
        assert_eq!(confirm.title, "Quick Note.md");
    });

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    assert!(md_files_in(dir.path()).is_empty());

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_discard(window, cx));
    });
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert!(md_files_in(dir.path()).is_empty());

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    let editor2 = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("draft editor 2");
    editor2.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().insert_text("# Quick Note\nSaved via confirm");
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert_eq!(md_files_in(dir.path()), vec!["Quick Note.md"]);
    assert_eq!(
        fs::read_to_string(dir.path().join("Quick Note.md")).expect("read quick note"),
        "# Quick Note\nSaved via confirm"
    );
}

#[gpui::test]
fn vim_mode_draft_supports_write_guard_and_force_quit(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    cx.simulate_window_resize(cx.window_handle(), size(px(900.0), px(600.0)));
    cx.run_until_parked();

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("draft editor");
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(true, cx);
        ed.state().insert_text("# Vim Draft\nBody");
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.note().text().status_message().to_owned()),
        UNSAVED_CLOSE_VIM
    );
    assert!(md_files_in(dir.path()).is_empty());

    editor.update(cx, |ed, cx| {
        let cmd = anthology_vim::CommandName::new("file.force_close").expect("cmd");
        ed.execute_command(&cmd, cx);
    });
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert!(md_files_in(dir.path()).is_empty());

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    let editor2 = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("draft editor 2");
    editor2.update(cx, |ed, cx| {
        ed.set_vim_enabled(true, cx);
        ed.state().insert_text("# Vim Saved\nPersisted");
        cx.notify();
    });
    cx.run_until_parked();

    editor2.update(cx, |ed, cx| {
        let cmd = anthology_vim::CommandName::new("file.save").expect("cmd");
        ed.execute_command(&cmd, cx);
    });
    cx.run_until_parked();
    assert_eq!(md_files_in(dir.path()), vec!["Vim Saved.md"]);
    assert_eq!(
        fs::read_to_string(dir.path().join("Vim Saved.md")).expect("read vim saved"),
        "# Vim Saved\nPersisted"
    );
}

#[test]
fn smart_paste_text_wraps_urls_in_prose_and_preserves_raw_in_code_and_links() {
    let url = "https://example.com/docs?q=1";

    let prose = "See ";
    let doc = parse(prose);
    assert_eq!(
        smart_paste_text(prose, &doc, 4..4, url),
        "<https://example.com/docs?q=1>"
    );

    let with_sel = "See docs here";
    let doc = parse(with_sel);
    assert_eq!(
        smart_paste_text(with_sel, &doc, 4..8, url),
        "[docs](https://example.com/docs?q=1)"
    );

    let fenced = "```rust\n\n```\n";
    let doc = parse(fenced);
    assert_eq!(smart_paste_text(fenced, &doc, 8..8, url), url);
    assert_eq!(
        smart_paste_text(fenced, &doc, fenced.len()..fenced.len(), url),
        "<https://example.com/docs?q=1>"
    );

    let unclosed_fenced = "```\n";
    let doc = parse(unclosed_fenced);
    assert_eq!(
        smart_paste_text(
            unclosed_fenced,
            &doc,
            unclosed_fenced.len()..unclosed_fenced.len(),
            url
        ),
        url
    );

    let indented = "    let x = ";
    let doc = parse(indented);
    assert_eq!(
        smart_paste_text(indented, &doc, indented.len()..indented.len(), url),
        url
    );

    let inline_code = "use `foo` here";
    let doc = parse(inline_code);
    assert_eq!(smart_paste_text(inline_code, &doc, 6..6, url), url);

    let frontmatter = "---\nurl: \n---\n";
    let doc = parse(frontmatter);
    assert_eq!(smart_paste_text(frontmatter, &doc, 9..9, url), url);
    assert_eq!(
        smart_paste_text(frontmatter, &doc, frontmatter.len()..frontmatter.len(), url),
        "<https://example.com/docs?q=1>"
    );

    let link_dest = "[label]()";
    let doc = parse(link_dest);
    assert_eq!(smart_paste_text(link_dest, &doc, 8..8, url), url);

    let open_link_dest = "[label](";
    let doc = parse(open_link_dest);
    assert_eq!(smart_paste_text(open_link_dest, &doc, 8..8, url), url);

    let angle = "<>";
    let doc = parse(angle);
    assert_eq!(smart_paste_text(angle, &doc, 1..1, url), url);

    let not_a_url = "https://a.com https://b.com";
    let doc = parse(prose);
    assert_eq!(smart_paste_text(prose, &doc, 4..4, not_a_url), not_a_url);
}

#[gpui::test]
fn gpui_smart_url_paste_creates_clickable_autolink_in_prose(cx: &mut TestAppContext) {
    let (editor, cx) = open_editor(cx, "Check ");
    editor.update(cx, |view, _| {
        view.state().set_caret(6);
    });
    cx.write_to_clipboard(ClipboardItem::new_string("https://example.com".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();

    editor.read_with(cx, |view, _| {
        let note_text = view.note().text();
        let text = note_text.text();
        assert_eq!(text, "Check <https://example.com>");
        let doc = note_text.document();
        let has_autolink = doc.blocks().iter().any(|block| {
            block.nodes().iter().any(|node| {
                node.inlines
                    .iter()
                    .any(|inline| matches!(inline, Inline::Autolink { .. }))
            })
        });
        assert!(has_autolink, "pasted URL must parse as Inline::Autolink");
        let resolved = find_any_link_at(&text, doc, 10).expect("autolink clickable");
        assert_eq!(
            resolved.destination,
            LinkDestination::External("https://example.com".to_owned())
        );
    });
}

#[gpui::test]
fn gpui_smart_url_paste_stays_raw_inside_fenced_code_block(cx: &mut TestAppContext) {
    let (code_editor, cx) = open_editor(cx, "```\n\n```");
    code_editor.update(cx, |view, _| {
        view.state().set_caret(4);
    });
    cx.write_to_clipboard(ClipboardItem::new_string("https://example.com".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();

    code_editor.read_with(cx, |view, _| {
        assert_eq!(view.note().text().text(), "```\nhttps://example.com\n```");
    });
}
