use anthology_app::{Closing, TabState, Workspace};

fn layout(workspace: &Workspace<&'static str>) -> Vec<(Vec<&'static str>, Option<usize>)> {
    workspace
        .panes()
        .iter()
        .map(|pane| (pane.tabs().to_vec(), pane.active_index()))
        .collect()
}

fn opened(tabs: &[&'static str]) -> Workspace<&'static str> {
    let mut workspace = Workspace::new();
    for tab in tabs {
        workspace.open_tab(*tab);
    }
    workspace
}

#[test]
fn a_new_workspace_is_one_empty_focused_pane() {
    let workspace: Workspace<&str> = Workspace::new();
    assert_eq!(layout(&workspace), vec![(vec![], None)]);
    assert_eq!(workspace.focused_pane(), 0);
    assert_eq!(workspace.focused_tab(), None);
}

#[test]
fn opening_puts_the_tab_after_the_active_one_and_activates_it() {
    let mut workspace = opened(&["a", "b"]);
    assert_eq!(layout(&workspace), vec![(vec!["a", "b"], Some(1))]);
    workspace.activate_tab(0, 0);
    workspace.open_tab("c");
    assert_eq!(layout(&workspace), vec![(vec!["a", "c", "b"], Some(1))]);
    assert_eq!(workspace.focused_tab(), Some(&"c"));
}

#[test]
fn split_right_duplicates_the_focused_tab_into_a_new_pane_to_its_right() {
    let mut workspace = opened(&["a", "b"]);
    assert!(workspace.split_right(|tab| if *tab == "b" { "b2" } else { "?" }));
    assert_eq!(
        layout(&workspace),
        vec![(vec!["a", "b"], Some(1)), (vec!["b2"], Some(0))]
    );
    assert_eq!(workspace.focused_pane(), 1);
    workspace.focus_pane(0);
    workspace.activate_tab(0, 0);
    assert!(workspace.split_right(|_| "a2"));
    assert_eq!(
        layout(&workspace),
        vec![
            (vec!["a", "b"], Some(0)),
            (vec!["a2"], Some(0)),
            (vec!["b2"], Some(0))
        ]
    );
    assert_eq!(workspace.focused_pane(), 1);
}

#[test]
fn split_right_of_an_empty_pane_does_nothing() {
    let mut workspace: Workspace<&str> = Workspace::new();
    let mut called = false;
    assert!(!workspace.split_right(|_| {
        called = true;
        "x"
    }));
    assert!(!called);
    assert_eq!(layout(&workspace), vec![(vec![], None)]);
}

#[test]
fn closing_the_active_tab_activates_its_right_neighbour_else_its_left() {
    let mut workspace = opened(&["a", "b", "c"]);
    workspace.activate_tab(0, 1);
    assert_eq!(workspace.close_tab(0, 1), Some("b"));
    assert_eq!(layout(&workspace), vec![(vec!["a", "c"], Some(1))]);
    assert_eq!(workspace.close_tab(0, 1), Some("c"));
    assert_eq!(layout(&workspace), vec![(vec!["a"], Some(0))]);
}

#[test]
fn closing_another_tab_keeps_the_active_tab_active() {
    let mut workspace = opened(&["a", "b", "c"]);
    workspace.activate_tab(0, 1);
    assert_eq!(workspace.close_tab(0, 0), Some("a"));
    assert_eq!(workspace.focused_tab(), Some(&"b"));
    assert_eq!(workspace.close_tab(0, 1), Some("c"));
    assert_eq!(layout(&workspace), vec![(vec!["b"], Some(0))]);
}

#[test]
fn closing_the_last_tab_of_the_only_pane_leaves_it_empty() {
    let mut workspace = opened(&["a"]);
    assert_eq!(workspace.close_tab(0, 0), Some("a"));
    assert_eq!(layout(&workspace), vec![(vec![], None)]);
    assert_eq!(workspace.focused_pane(), 0);
}

#[test]
fn closing_the_last_tab_of_a_pane_closes_the_pane_and_moves_focus() {
    let mut workspace = opened(&["a"]);
    workspace.split_right(|_| "b");
    workspace.split_right(|_| "c");
    assert_eq!(workspace.focused_pane(), 2);
    assert_eq!(workspace.close_tab(2, 0), Some("c"));
    assert_eq!(workspace.focused_pane(), 1);
    assert_eq!(workspace.focused_tab(), Some(&"b"));

    workspace.split_right(|_| "c");
    workspace.focus_pane(1);
    assert_eq!(workspace.close_tab(1, 0), Some("b"));
    assert_eq!(
        layout(&workspace),
        vec![(vec!["a"], Some(0)), (vec!["c"], Some(0))]
    );
    assert_eq!(workspace.focused_tab(), Some(&"c"));

    workspace.focus_pane(1);
    assert_eq!(workspace.close_tab(0, 0), Some("a"));
    assert_eq!(layout(&workspace), vec![(vec!["c"], Some(0))]);
    assert_eq!(workspace.focused_pane(), 0);
}

#[test]
fn closing_a_pane_left_of_focus_keeps_the_same_pane_focused() {
    let mut workspace = opened(&["a"]);
    workspace.split_right(|_| "b");
    workspace.split_right(|_| "c");
    workspace.focus_pane(2);
    workspace.close_tab(0, 0);
    assert_eq!(workspace.focused_tab(), Some(&"c"));
}

#[test]
fn out_of_range_requests_are_refused_and_change_nothing() {
    let mut workspace = opened(&["a"]);
    let before = workspace.clone();
    assert!(!workspace.focus_pane(1));
    assert!(!workspace.activate_tab(0, 1));
    assert!(!workspace.activate_tab(1, 0));
    assert_eq!(workspace.close_tab(0, 1), None);
    assert_eq!(workspace.close_tab(1, 0), None);
    assert_eq!(workspace, before);
}

#[test]
fn activating_a_tab_focuses_its_pane() {
    let mut workspace = opened(&["a"]);
    workspace.split_right(|_| "b");
    assert!(workspace.activate_tab(0, 0));
    assert_eq!(workspace.focused_pane(), 0);
}

#[test]
fn position_of_finds_the_first_matching_tab() {
    let mut workspace = opened(&["a", "b"]);
    workspace.split_right(|_| "c");
    assert_eq!(workspace.position_of(|tab| *tab == "b"), Some((0, 1)));
    assert_eq!(workspace.position_of(|tab| *tab == "c"), Some((1, 0)));
    assert_eq!(workspace.position_of(|tab| *tab == "z"), None);
}

fn note_of<'a>(tab: &&'a str) -> &'a str {
    tab.split(':').next().unwrap_or(tab)
}

fn closing(
    workspace: &Workspace<&'static str>,
    pane: usize,
    index: usize,
    unsaved: &[&str],
) -> Option<Closing> {
    conflicted_closing(workspace, pane, index, unsaved, &[])
}

fn state_of(unsaved: &[&str], conflicted: &[&str], tab: &&str) -> TabState {
    if conflicted.contains(&note_of(tab)) {
        TabState::Conflicted
    } else if unsaved.contains(&note_of(tab)) {
        TabState::Unsaved
    } else {
        TabState::Clean
    }
}

fn conflicted_closing(
    workspace: &Workspace<&'static str>,
    pane: usize,
    index: usize,
    unsaved: &[&str],
    conflicted: &[&str],
) -> Option<Closing> {
    workspace.closing_tab(
        pane,
        index,
        |tab| state_of(unsaved, conflicted, tab),
        |a, b| note_of(a) == note_of(b),
    )
}

#[test]
fn closing_the_last_open_tab_of_an_unsaved_note_is_refused() {
    let workspace = opened(&["a:1", "b:1"]);
    assert_eq!(
        closing(&workspace, 0, 0, &["a"]),
        Some(Closing::KeepUnsaved { pane: 0, index: 0 })
    );
    assert_eq!(
        closing(&workspace, 0, 1, &["a", "b"]),
        Some(Closing::KeepUnsaved { pane: 0, index: 1 })
    );
}

#[test]
fn closing_an_unsaved_tab_is_allowed_when_the_same_pane_holds_the_note_again() {
    let workspace = opened(&["a:1", "b:1", "a:2"]);
    assert_eq!(
        closing(&workspace, 0, 0, &["a"]),
        Some(Closing::Tab { pane: 0, index: 0 })
    );
    assert_eq!(
        closing(&workspace, 0, 2, &["a"]),
        Some(Closing::Tab { pane: 0, index: 2 })
    );
}

#[test]
fn closing_an_unsaved_tab_is_allowed_when_another_pane_holds_the_note() {
    let mut workspace = opened(&["b:1", "a:1"]);
    workspace.split_right(|_| "a:2");
    assert_eq!(
        closing(&workspace, 0, 1, &["a"]),
        Some(Closing::Tab { pane: 0, index: 1 })
    );
    assert_eq!(
        closing(&workspace, 1, 0, &["a"]),
        Some(Closing::Tab { pane: 1, index: 0 })
    );
    assert_eq!(
        closing(&workspace, 0, 0, &["a", "b"]),
        Some(Closing::KeepUnsaved { pane: 0, index: 0 })
    );
}

#[test]
fn closing_a_clean_tab_is_always_allowed() {
    let mut workspace = opened(&["a:1"]);
    assert_eq!(
        closing(&workspace, 0, 0, &["b"]),
        Some(Closing::Tab { pane: 0, index: 0 })
    );
    workspace.split_right(|_| "a:2");
    assert_eq!(
        closing(&workspace, 1, 0, &[]),
        Some(Closing::Tab { pane: 1, index: 0 })
    );
}

#[test]
fn closing_a_tab_that_does_not_exist_is_no_decision() {
    let workspace = opened(&["a:1"]);
    assert_eq!(closing(&workspace, 0, 1, &["a"]), None);
    assert_eq!(closing(&workspace, 1, 0, &["a"]), None);
}

#[test]
fn closing_the_focused_tab_decides_for_the_active_tab_of_the_focused_pane() {
    let mut workspace = opened(&["a:1", "b:1"]);
    workspace.split_right(|_| "b:2");
    workspace.activate_tab(0, 0);
    let unsaved = |tab: &&str| state_of(&["a", "b"], &[], tab);
    let same = |a: &&str, b: &&str| note_of(a) == note_of(b);
    assert_eq!(
        workspace.closing_focused(unsaved, same),
        Closing::KeepUnsaved { pane: 0, index: 0 }
    );
    workspace.activate_tab(1, 0);
    assert_eq!(
        workspace.closing_focused(unsaved, same),
        Closing::Tab { pane: 1, index: 0 }
    );
}

#[test]
fn closing_the_focused_tab_of_an_empty_window_closes_the_window() {
    let workspace: Workspace<&str> = Workspace::new();
    assert_eq!(
        workspace.closing_focused(|_| TabState::Unsaved, |_, _| true),
        Closing::Window
    );
    let mut emptied = opened(&["a:1"]);
    emptied.close_tab(0, 0);
    assert_eq!(
        emptied.closing_focused(|_| TabState::Unsaved, |_, _| true),
        Closing::Window
    );
}

#[test]
fn closing_a_conflicted_tab_is_refused_even_when_another_tab_holds_the_note() {
    let mut workspace = opened(&["a:1", "b:1", "a:2"]);
    workspace.split_right(|_| "a:3");
    assert_eq!(
        conflicted_closing(&workspace, 0, 0, &["a"], &["a"]),
        Some(Closing::KeepConflicted { pane: 0, index: 0 })
    );
    assert_eq!(
        conflicted_closing(&workspace, 1, 0, &[], &["a"]),
        Some(Closing::KeepConflicted { pane: 1, index: 0 })
    );
    assert_eq!(
        conflicted_closing(&workspace, 0, 1, &["b"], &["a"]),
        Some(Closing::KeepUnsaved { pane: 0, index: 1 })
    );
}

#[test]
fn closing_the_focused_conflicted_tab_is_refused_like_any_other_close() {
    let mut workspace = opened(&["a:1", "a:2"]);
    workspace.split_right(|_| "a:3");
    let conflicted = |tab: &&str| state_of(&[], &["a"], tab);
    let same = |a: &&str, b: &&str| note_of(a) == note_of(b);
    assert_eq!(
        workspace.closing_focused(conflicted, same),
        Closing::KeepConflicted { pane: 1, index: 0 }
    );
    assert_eq!(
        workspace.closing_focused(conflicted, same),
        workspace
            .closing_tab(1, 0, conflicted, same)
            .expect("tab exists")
    );
}

fn window_closing(
    workspace: &Workspace<&'static str>,
    unsaved: &[&str],
    conflicted: &[&str],
) -> Closing {
    workspace.closing_window(|tab| state_of(unsaved, conflicted, tab))
}

#[test]
fn closing_a_window_of_clean_tabs_closes_it() {
    let mut workspace = opened(&["a:1", "b:1"]);
    workspace.split_right(|_| "b:2");
    assert_eq!(window_closing(&workspace, &["z"], &["y"]), Closing::Window);
}

#[test]
fn closing_a_window_with_one_unsaved_tab_is_refused_on_that_tab() {
    let mut workspace = opened(&["a:1", "b:1"]);
    workspace.split_right(|_| "c:1");
    assert_eq!(
        window_closing(&workspace, &["a"], &[]),
        Closing::KeepUnsaved { pane: 0, index: 0 }
    );
}

#[test]
fn closing_a_window_is_refused_even_when_another_tab_holds_the_unsaved_note() {
    let mut workspace = opened(&["a:1", "a:2"]);
    workspace.split_right(|_| "a:3");
    assert_eq!(
        closing(&workspace, 1, 0, &["a"]),
        Some(Closing::Tab { pane: 1, index: 0 })
    );
    assert_eq!(
        window_closing(&workspace, &["a"], &[]),
        Closing::KeepUnsaved { pane: 1, index: 0 }
    );
}

#[test]
fn closing_a_window_with_a_conflicted_tab_is_refused_on_that_tab() {
    let mut workspace = opened(&["a:1", "b:1"]);
    workspace.split_right(|_| "c:1");
    assert_eq!(
        window_closing(&workspace, &[], &["b"]),
        Closing::KeepConflicted { pane: 0, index: 1 }
    );
}

#[test]
fn closing_a_window_refuses_on_the_first_dirty_tab_in_focus_order() {
    let mut workspace = opened(&["a:1", "b:1", "c:1"]);
    workspace.split_right(|_| "d:1");
    workspace.split_right(|_| "e:1");
    workspace.activate_tab(1, 0);
    assert_eq!(
        window_closing(&workspace, &["a", "e"], &[]),
        Closing::KeepUnsaved { pane: 0, index: 0 }
    );
    assert_eq!(
        window_closing(&workspace, &["c", "d", "e"], &["b"]),
        Closing::KeepUnsaved { pane: 1, index: 0 }
    );
    assert_eq!(
        window_closing(&workspace, &["c", "e"], &["b"]),
        Closing::KeepConflicted { pane: 0, index: 1 }
    );
    assert_eq!(
        window_closing(&workspace, &["c"], &[]),
        Closing::KeepUnsaved { pane: 0, index: 2 }
    );
    workspace.activate_tab(2, 0);
    assert_eq!(
        window_closing(&workspace, &["a", "d", "e"], &[]),
        Closing::KeepUnsaved { pane: 2, index: 0 }
    );
    assert_eq!(
        window_closing(&workspace, &["c", "d"], &[]),
        Closing::KeepUnsaved { pane: 0, index: 2 }
    );
}

#[test]
fn closing_an_empty_window_closes_it() {
    let workspace: Workspace<&str> = Workspace::new();
    assert_eq!(
        workspace.closing_window(|_| TabState::Unsaved),
        Closing::Window
    );
    let mut emptied = opened(&["a:1"]);
    emptied.close_tab(0, 0);
    assert_eq!(
        emptied.closing_window(|_| TabState::Conflicted),
        Closing::Window
    );
}
