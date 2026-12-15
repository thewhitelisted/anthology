use anthology_app::Workspace;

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
