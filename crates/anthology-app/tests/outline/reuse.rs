use anthology_app::{EditorTheme, OutlineRow, SYSTEM_UI_MEDIUM};
use gpui::FontWeight;

use super::*;

const NOTE: &str = concat!(
    "# Title\n\nOpening words.\n\n",
    "## Writing back safely while another editor is open\n\nFirst.\n\n",
    "## Search\n\nSecond.\n\n",
    "## Open questions\n\nThird.\n",
);

fn rows(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> Vec<OutlineRow> {
    cx.run_until_parked();
    painted("editor-contents-outline", cx);
    editor.read_with(cx, |v, _| v.outline_rows().to_vec())
}

fn is_reused(before: &OutlineRow, after: &OutlineRow) -> bool {
    before.lines.len() == after.lines.len()
        && before
            .lines
            .iter()
            .zip(&after.lines)
            .all(|(before, after)| std::ptr::eq(before.as_str(), after.as_str()))
}

fn reused(before: &[OutlineRow], after: &[OutlineRow]) -> Vec<bool> {
    assert_eq!(before.len(), after.len());
    before
        .iter()
        .zip(after)
        .map(|(before, after)| is_reused(before, after))
        .collect()
}

fn type_at(editor: &Entity<EditorView>, needle: &str, typed: &str, cx: &mut VisualTestContext) {
    editor.update(cx, |v, cx| {
        let at = v.state().text().find(needle).expect("needle");
        v.state().set_caret(at);
        cx.notify();
    });
    cx.run_until_parked();
    cx.simulate_input(typed);
}

fn set_theme(
    editor: &Entity<EditorView>,
    change: impl FnOnce(EditorTheme) -> EditorTheme,
    cx: &mut VisualTestContext,
) {
    editor.update(cx, |v, cx| {
        let theme = change(v.theme().clone());
        v.set_theme(theme, cx);
    });
}

#[gpui::test]
fn a_body_edit_measures_nothing_and_still_moves_the_click_targets(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(NOTE);
    let (editor, cx) = open_long_guide(cx, dir.path());
    let before = rows(&editor, cx);
    let place = painted("editor-contents-outline", cx);
    for needle in ["Opening", "Second"] {
        type_at(&editor, needle, "word ", cx);
    }
    let after = rows(&editor, cx);
    assert_eq!(reused(&before, &after), [true; 3]);
    let moved: Vec<usize> = before
        .iter()
        .zip(&after)
        .map(|(before, after)| after.target_offset - before.target_offset)
        .collect();
    assert_eq!(moved, [5, 5, 10]);
    assert_eq!(painted("editor-contents-outline", cx), place);

    let target = outline_row_point(&editor, 3, cx);
    cx.simulate_click(target, Modifiers::none());
    cx.run_until_parked();
    editor.read_with(cx, |v, _| {
        let text = v.note().text();
        assert!(text.text()[text.cursor_offset()..].starts_with("Open questions"));
    });
}

#[gpui::test]
fn a_heading_edit_measures_only_that_heading(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(NOTE);
    let (editor, cx) = open_long_guide(cx, dir.path());
    let before = rows(&editor, cx);
    type_at(&editor, "Search", "Re", cx);
    let after = rows(&editor, cx);
    assert_eq!(reused(&before, &after), [true, false, true]);
    assert_eq!(after[1].title.as_ref(), "ReSearch");
    assert_eq!(after[1].lines, ["ReSearch"]);

    type_at(&editor, "Third.", "## Search\n\n", cx);
    let more = rows(&editor, cx);
    assert_eq!(more.len(), 4);
    assert_eq!(reused(&after, &more[..3]), [true; 3]);
    assert_eq!(more[3].lines, ["Search"]);
}

#[gpui::test]
fn only_a_change_of_room_or_font_measures_the_titles_again(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(NOTE);
    let (editor, cx) = open_long_guide(cx, dir.path());
    let roomy = rows(&editor, cx);
    cx.simulate_resize(size(px(1600.0), px(700.0)));
    assert_eq!(reused(&roomy, &rows(&editor, cx)), [true; 3]);
    set_theme(&editor, |theme| theme.with_body_font_size(28.0), cx);
    assert_eq!(reused(&roomy, &rows(&editor, cx)), [true; 3]);
    for theme in [EditorTheme::dark(), EditorTheme::light()] {
        set_theme(
            &editor,
            |now| EditorTheme {
                max_measure: now.max_measure,
                ..theme
            },
            cx,
        );
        assert_eq!(reused(&roomy, &rows(&editor, cx)), [true; 3]);
    }

    cx.simulate_resize(size(px(1064.0), px(700.0)));
    let narrow = rows(&editor, cx);
    assert_eq!(reused(&roomy, &narrow), [false; 3]);
    assert_ne!(narrow[0].lines, roomy[0].lines);

    set_theme(
        &editor,
        |mut theme| {
            theme.ui_font_family = "Helvetica";
            theme
        },
        cx,
    );
    assert_eq!(reused(&narrow, &rows(&editor, cx)), [false; 3]);
}

#[gpui::test]
fn only_the_current_row_is_painted_in_the_medium_face(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(NOTE);
    let (editor, cx) = open_long_guide(cx, dir.path());
    for (needle, current) in [
        ("Opening", None),
        ("First", Some(0)),
        ("Third", Some(2)),
        ("Second", Some(1)),
    ] {
        editor.update(cx, |v, cx| {
            v.state().set_caret(NOTE.find(needle).expect("needle"));
            cx.notify();
        });
        for (row, listed) in rows(&editor, cx).iter().enumerate() {
            let text = painted(format!("editor-outline-title-{row}").leak(), cx);
            let paint = editor.read_with(cx, |v, _| v.outline_title_paint(row, text));
            let paint = paint.expect("the row is painted");
            let weight = if current == Some(row) {
                SYSTEM_UI_MEDIUM
            } else {
                FontWeight::NORMAL
            };
            assert_eq!(paint.font.weight, weight, "{needle} row {row}");
            assert_eq!(paint.lines, listed.lines);
            assert_eq!(paint.clip, None);
        }
    }
}
