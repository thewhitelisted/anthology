use std::fs;
use std::path::Path;

use anthology_app::vault::DiskVault;
use anthology_app::{
    ActiveModal, CloseActiveTab, EditorState, EditorView, OpenFileFinder, OpenLinkPicker,
    ToggleAgenda, WorkspaceView, bind_editor_keys, bind_workspace_keys,
};
use anthology_vim::Mode;
use gpui::{Entity, TestAppContext, VisualTestContext};
use tempfile::{TempDir, tempdir};

struct Page<'a> {
    dir: TempDir,
    workspace: Entity<WorkspaceView>,
    editor: Entity<EditorView>,
    cx: &'a mut VisualTestContext,
}

impl<'a> Page<'a> {
    fn open(cx: &'a mut TestAppContext, text: &str, others: &[&str]) -> Self {
        let dir = tempdir().expect("tempdir");
        for rel in others.iter().chain(&["work/plan.md"]) {
            let path = dir.path().join(rel);
            fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            fs::write(path, "").expect("seed note");
        }
        fs::write(dir.path().join("work/plan.md"), text).expect("seed plan");
        cx.update(|app| {
            bind_editor_keys(app);
            bind_workspace_keys(app);
        });
        let vault = DiskVault::open(dir.path()).expect("open vault");
        let note = EditorState::open_file(&dir.path().join("work/plan.md")).expect("open plan");
        let (workspace, cx) = cx.add_window_view(move |window, cx| {
            let view = WorkspaceView::new(Some(Box::new(vault)), Some(note), None, window, cx);
            view.focus_current(window, cx);
            view
        });
        cx.run_until_parked();
        let editor = focused(&workspace, cx);
        editor.update(cx, |ed, cx| ed.set_vim_enabled(false, cx));
        Self {
            dir,
            workspace,
            editor,
            cx,
        }
    }

    fn open_draft(cx: &'a mut TestAppContext, folder: &str, text: &str) -> Self {
        let mut page = Self::open(cx, "", &["work/area/old.md"]);
        page.workspace.update_in(page.cx, |ws, window, cx| {
            ws.new_note_in_folder(Path::new(folder), window, cx)
                .expect("new draft");
        });
        page.cx.run_until_parked();
        page.editor = focused(&page.workspace, page.cx);
        page.editor.update(page.cx, |ed, cx| {
            ed.set_vim_enabled(false, cx);
            ed.state().insert_text(text);
            cx.notify();
        });
        page.cx.run_until_parked();
        page
    }

    fn text(&mut self) -> String {
        self.editor
            .read_with(self.cx, |ed, _| ed.note().text().text())
    }

    fn select(&mut self, part: &str) {
        let start = self.text().find(part).expect("part");
        self.editor.update(self.cx, |ed, cx| {
            ed.state().set_selection(start, start + part.len());
            cx.notify();
        });
        self.cx.run_until_parked();
    }

    fn select_and_open(&mut self, part: &str) {
        self.select(part);
        self.cx.dispatch_action(OpenLinkPicker);
        self.cx.run_until_parked();
    }

    fn keys(&mut self, keys: &str) {
        self.cx.simulate_keystrokes(keys);
        self.cx.run_until_parked();
    }

    fn create_from_finder(&mut self, title: &str) {
        self.cx.dispatch_action(OpenFileFinder);
        self.cx.run_until_parked();
        for letter in title.chars() {
            self.keys(&letter.to_string());
        }
        self.keys("up enter");
    }

    fn query(&mut self) -> Option<String> {
        self.workspace
            .read_with(self.cx, |ws, _| ws.modal_query().map(str::to_owned))
    }

    fn rows(&mut self) -> usize {
        self.workspace
            .read_with(self.cx, |ws, _| ws.modal_result_count())
    }

    fn is_open(&mut self) -> bool {
        self.workspace.read_with(self.cx, |ws, _| ws.active_modal())
            == Some(ActiveModal::LinkPicker)
    }

    fn vim(&mut self) {
        self.editor.update(self.cx, |ed, cx| {
            ed.set_vim_enabled(true, cx);
            ed.state().set_caret(0);
        });
        self.cx.run_until_parked();
    }

    fn mode(&mut self) -> Mode {
        self.editor.read_with(self.cx, |ed, _| ed.vim().mode())
    }

    fn notes(&self) -> Vec<String> {
        fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
            for entry in fs::read_dir(dir).expect("read dir") {
                let path = entry.expect("entry").path();
                let rel = path.strip_prefix(root).expect("inside").to_string_lossy();
                if rel.starts_with('.') {
                    continue;
                }
                if path.is_dir() {
                    walk(root, &path, out);
                } else {
                    out.push(rel.into_owned());
                }
            }
        }
        let mut out = Vec::new();
        walk(self.dir.path(), self.dir.path(), &mut out);
        out.sort();
        out
    }
}

fn focused(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor")
}

#[gpui::test]
fn return_names_the_new_note_by_the_selected_text(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "Ask the budget team.\n", &[]);
    page.select_and_open("budget team");
    assert_eq!(page.query().as_deref(), Some("budget team"));

    page.keys("enter");
    assert_eq!(page.text(), "Ask the [budget team](<budget team.md>).\n");
    assert_eq!(page.notes(), ["work/budget team.md", "work/plan.md"]);
    assert_eq!(
        fs::read_to_string(page.dir.path().join("work/budget team.md")).expect("created"),
        "# budget team\n\n"
    );

    page.keys("cmd-z");
    assert_eq!(page.text(), "Ask the budget team.\n");
}

#[gpui::test]
fn typing_replaces_the_selected_text_and_keeps_it_as_the_label(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "Ask the budget team.\n", &[]);
    page.select_and_open("budget team");
    page.keys("x y");
    assert_eq!(page.query().as_deref(), Some("xy"));
    page.keys("enter");
    assert_eq!(page.text(), "Ask the [budget team](<xy.md>).\n");
}

#[gpui::test]
fn one_backspace_clears_the_selected_text(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "Ask the budget team.\n", &[]);
    page.select_and_open("budget team");
    page.keys("backspace");
    assert_eq!(page.query().as_deref(), Some(""));
    assert!(page.is_open());
}

#[gpui::test]
fn a_matching_note_comes_before_the_create_row(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "Ask the budget team.\n", &["people/budget team two.md"]);
    page.select_and_open("budget team");
    assert_eq!(page.rows(), 2);
    page.keys("enter");
    assert_eq!(
        page.text(),
        "Ask the [budget team](<../people/budget team two.md>).\n"
    );
    assert_eq!(page.notes(), ["people/budget team two.md", "work/plan.md"]);
}

#[gpui::test]
fn a_taken_file_name_gets_a_number(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "See Q4: review now.\n", &["work/Q4 review.md"]);
    page.select_and_open("Q4: review");
    page.keys("up enter");
    assert_eq!(
        page.notes(),
        ["work/Q4 review 2.md", "work/Q4 review.md", "work/plan.md"]
    );
    assert_eq!(page.text(), "See [Q4: review](<Q4 review 2.md>) now.\n");
}

#[gpui::test]
fn slashes_and_dots_in_the_selection_never_choose_a_folder(cx: &mut TestAppContext) {
    for (selected, file) in [
        ("../Q4/review", "work/Q4review.md"),
        ("/tmp/x", "work/tmpx.md"),
        ("people/Sam", "work/peopleSam.md"),
        ("a\\b", "work/a\\b.md"),
    ] {
        let mut page = Page::open(cx, &format!("See {selected} now.\n"), &["people/old.md"]);
        page.select_and_open(selected);
        assert_eq!(page.query().as_deref(), Some(selected));
        page.keys("enter");
        let mut expected = vec!["people/old.md", "work/plan.md", file];
        expected.sort_unstable();
        assert_eq!(page.notes(), expected, "{selected:?}");
    }
}

#[gpui::test]
fn a_selected_address_becomes_a_link_to_itself(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "See https://example.com/a now.\n", &[]);
    page.select_and_open("https://example.com/a");
    page.keys("enter");
    assert_eq!(
        page.text(),
        "See [https://example.com/a](https://example.com/a) now.\n"
    );
    assert_eq!(page.notes(), ["work/plan.md"]);
}

#[gpui::test]
fn markdown_marks_stay_in_the_label_and_out_of_the_name(cx: &mut TestAppContext) {
    for (selected, name) in [
        ("**bold**", "bold"),
        ("***both***", "both"),
        ("the **big** _idea_", "the big idea"),
        ("`code`", "code"),
        ("2 * 3 * 4", "2 * 3 * 4"),
        ("snake_case_name", "snake_case_name"),
    ] {
        let mut page = Page::open(cx, &format!("See {selected} now.\n"), &[]);
        page.select_and_open(selected);
        assert_eq!(page.query().as_deref(), Some(name));
        page.keys("enter");
        assert_eq!(page.text(), format!("See [{selected}](<{name}.md>) now.\n"));
    }
}

#[gpui::test]
fn outer_spaces_stay_in_the_label_and_out_of_the_query(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "See budget\tteam now.\n", &[]);
    page.select_and_open(" budget\tteam ");
    assert_eq!(page.query().as_deref(), Some("budget team"));
    page.keys("enter");
    assert_eq!(page.text(), "See[ budget\tteam ](<budget team.md>)now.\n");
}

#[gpui::test]
fn selected_spaces_offer_the_notes_and_no_new_one(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "a   b\n", &["people/Sam.md"]);
    page.select_and_open("   ");
    assert_eq!(page.query().as_deref(), Some(""));
    assert_eq!(page.rows(), 2);
}

#[gpui::test]
fn a_long_selection_gives_a_short_enough_file_name(cx: &mut TestAppContext) {
    let long = "é".repeat(400);
    let mut page = Page::open(cx, &format!("{long}\n"), &[]);
    page.select_and_open(&long);
    page.keys("enter");
    let stem = "é".repeat(126);
    assert_eq!(page.text(), format!("[{long}](<{stem}.md>)\n"));
    assert!(page.dir.path().join(format!("work/{stem}.md")).is_file());
}

#[gpui::test]
fn search_signs_in_the_selection_are_plain_text(cx: &mut TestAppContext) {
    for selected in ["!urgent", "^people", "md$"] {
        let mut page = Page::open(cx, &format!("See {selected} now.\n"), &["people/Sam.md"]);
        page.select_and_open(selected);
        assert_eq!(page.rows(), 1, "{selected:?}");
        page.keys("enter");
        assert_eq!(page.notes().len(), 3, "{selected:?}");
    }
}

#[gpui::test]
fn a_selection_over_two_lines_opens_nothing(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "one\ntwo\n", &[]);
    page.select_and_open("one\ntwo");
    assert!(!page.is_open());
    assert_eq!(page.text(), "one\ntwo\n");
}

#[gpui::test]
fn a_whole_selected_line_is_linked_without_its_line_break(cx: &mut TestAppContext) {
    for (line, linked) in [
        ("budget", "[budget](<budget.md>)"),
        ("- budget", "- [budget](<budget.md>)"),
        ("- [ ] budget", "- [ ] [budget](<budget.md>)"),
        ("## budget", "## [budget](<budget.md>)"),
        ("> budget", "> [budget](<budget.md>)"),
    ] {
        let mut page = Page::open(cx, &format!("{line}\n\nend\n"), &[]);
        page.select_and_open(&format!("{line}\n"));
        assert_eq!(page.query().as_deref(), Some("budget"), "{line:?}");
        page.keys("enter");
        assert_eq!(page.text(), format!("{linked}\n\nend\n"));
    }
}

#[gpui::test]
fn a_selection_inside_a_link_edits_that_link(cx: &mut TestAppContext) {
    for selected in ["team", "[budget team](old.md)", "old.md"] {
        let mut page = Page::open(cx, "Ask [budget team](old.md) now.\n", &[]);
        page.select_and_open(selected);
        assert_eq!(page.query().as_deref(), Some("old.md"), "{selected:?}");
        page.keys("n e w enter");
        assert_eq!(page.text(), "Ask [budget team](<new.md>) now.\n");
    }
}

#[gpui::test]
fn a_selected_link_right_after_another_is_the_one_edited(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "[a](a.md)[b](b.md)\n", &[]);
    page.select_and_open("[b](b.md)");
    assert_eq!(page.query().as_deref(), Some("b.md"));
}

#[gpui::test]
fn editing_a_link_keeps_its_label_as_written(cx: &mut TestAppContext) {
    for typed in ["n e w enter", "w w w . a enter"] {
        let mut page = Page::open(cx, "Ask [a \\[b\\] \\*c](old.md) now.\n", &[]);
        page.select_and_open("b");
        page.keys(typed);
        let text = page.text();
        assert!(text.starts_with("Ask [a \\[b\\] \\*c]("), "{text:?}");
        assert!(!text.contains("old.md"), "{text:?}");
    }
}

#[gpui::test]
fn a_selection_across_the_edge_of_a_link_opens_nothing(cx: &mut TestAppContext) {
    for selected in [
        "Ask [budget",
        "Ask [budget team](old.md) now",
        "see ![pic](a.png)",
    ] {
        let text = "Ask [budget team](old.md) now, see ![pic](a.png)\n";
        let mut page = Page::open(cx, text, &[]);
        page.select_and_open(selected);
        assert!(!page.is_open(), "{selected:?}");
        assert_eq!(page.text(), text);
    }
}

#[gpui::test]
fn escape_leaves_the_text_and_the_selection(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "Ask the budget team.\n", &[]);
    page.select_and_open("budget team");
    page.keys("x escape");
    assert!(!page.is_open());
    assert_eq!(page.text(), "Ask the budget team.\n");
    let range = page
        .editor
        .update(page.cx, |ed, _| ed.state().selected_range());
    assert_eq!(range, 8..19);
    assert_eq!(page.notes(), ["work/plan.md"]);
}

#[gpui::test]
fn vim_visual_links_what_is_highlighted_and_returns_to_normal(cx: &mut TestAppContext) {
    for (keys, linked) in [
        ("v e", "[budget](<budget.md>) team\nend\n"),
        ("v", "[b](<b.md>)udget team\nend\n"),
        ("v $", "[budget team](<budget team.md>)\nend\n"),
        ("shift-v", "[budget team](<budget team.md>)\nend\n"),
        ("ctrl-v e", "[budget](<budget.md>) team\nend\n"),
    ] {
        let mut page = Page::open(cx, "budget team\nend\n", &[]);
        page.vim();
        page.keys(keys);
        page.keys("g l");
        assert!(page.is_open(), "{keys:?}");
        page.keys("up enter");
        assert_eq!(page.text(), linked, "{keys:?}");
        assert_eq!(page.mode(), Mode::Normal, "{keys:?}");
        page.keys("u");
        assert_eq!(page.text(), "budget team\nend\n", "{keys:?}");
    }
}

#[gpui::test]
fn a_vim_line_at_the_end_of_the_note_keeps_its_list_marker(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "- budget", &[]);
    page.vim();
    page.keys("shift-v g l enter");
    assert_eq!(page.text(), "- [budget](<budget.md>)");
}

#[gpui::test]
fn vim_visual_over_two_lines_opens_nothing(cx: &mut TestAppContext) {
    for keys in ["v j", "shift-v j", "ctrl-v j"] {
        let mut page = Page::open(cx, "budget team\nend\n", &[]);
        page.vim();
        page.keys(keys);
        page.keys("g l");
        assert!(!page.is_open(), "{keys:?}");
    }
}

#[gpui::test]
fn escape_from_vim_visual_keeps_the_highlight(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "budget team\n", &[]);
    page.vim();
    page.keys("v e g l escape");
    assert!(!page.is_open());
    assert!(matches!(page.mode(), Mode::Visual(_)));
    page.keys("d");
    assert_eq!(page.text(), " team\n");
}

#[gpui::test]
fn a_draft_creates_linked_notes_in_its_own_folder(cx: &mut TestAppContext) {
    for (folder, created) in [("work/area", "work/area/budget.md"), ("", "budget.md")] {
        let mut page = Page::open_draft(cx, folder, "Ask budget");
        page.select_and_open("budget");
        page.keys("enter");
        assert_eq!(page.text(), "Ask [budget](<budget.md>)");
        assert!(page.notes().contains(&created.to_owned()), "{folder:?}");
        assert_eq!(page.notes().len(), 3, "{folder:?}");
    }
}

#[gpui::test]
fn double_brackets_create_in_the_folder_of_the_note(cx: &mut TestAppContext) {
    for (folder, created) in [
        (None, "work/budget.md"),
        (Some("work/area"), "work/area/budget.md"),
        (Some(""), "budget.md"),
    ] {
        let mut page = match folder {
            None => Page::open(cx, "", &["work/area/old.md"]),
            Some(folder) => Page::open_draft(cx, folder, ""),
        };
        page.cx.simulate_input("[[budget");
        page.cx.run_until_parked();
        page.keys("enter");
        assert_eq!(page.text(), "[budget](<budget.md>)", "{folder:?}");
        assert!(page.notes().contains(&created.to_owned()), "{folder:?}");
    }
}

#[gpui::test]
fn the_finder_creates_in_the_folder_of_the_note(cx: &mut TestAppContext) {
    for (folder, created) in [
        (None, "work/budget.md"),
        (Some("work/area"), "work/area/budget.md"),
        (Some(""), "budget.md"),
    ] {
        let mut page = match folder {
            None => Page::open(cx, "", &["work/area/old.md"]),
            Some(folder) => Page::open_draft(cx, folder, ""),
        };
        page.create_from_finder("budget");
        assert!(page.notes().contains(&created.to_owned()), "{folder:?}");
        assert_eq!(page.notes().len(), 3, "{folder:?}");
        let opened = focused(&page.workspace, page.cx).read_with(page.cx, |ed, _| {
            ed.note().text().file_path().map(Path::to_path_buf)
        });
        assert!(
            opened.expect("opened note").ends_with(created),
            "{folder:?}"
        );
    }
}

#[gpui::test]
fn the_finder_creates_in_the_vault_root_without_a_note(cx: &mut TestAppContext) {
    for over_agenda in [false, true] {
        let mut page = Page::open(cx, "", &[]);
        if over_agenda {
            page.cx.dispatch_action(ToggleAgenda);
        } else {
            page.cx.dispatch_action(CloseActiveTab);
        }
        page.cx.run_until_parked();
        let (agenda, tabs) = page
            .workspace
            .read_with(page.cx, |ws, _| (ws.is_agenda_open(), ws.tab_count()));
        assert_eq!((agenda, tabs), (over_agenda, usize::from(over_agenda)));
        page.create_from_finder("budget");
        assert_eq!(page.notes(), ["budget.md", "work/plan.md"]);
    }
}

#[gpui::test]
fn a_slash_typed_in_the_finder_is_dropped_from_the_name(cx: &mut TestAppContext) {
    let mut page = Page::open(cx, "", &["people/old.md"]);
    page.create_from_finder("people/budget");
    assert_eq!(
        page.notes(),
        ["people/old.md", "work/peoplebudget.md", "work/plan.md"]
    );
}
