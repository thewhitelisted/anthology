use anthology_vault::links::{
    Change, Dest, Edit, FilePath, FileSet, FilesOnDisk, IndexState, LinkSpan, Note, Outcome,
    Renamed, Skip, Stray, Volume, backlinks, folder_moves, link_key, link_spans, locate,
    notes_affected_by_rename, notes_affected_by_undo, plan, rewrite_dest, rewrite_vault,
    target_for, target_naming, undo_moves, undo_texts,
};
use anthology_vault::watcher::Kind;

use super::session::{
    INSENSITIVE, SENSITIVE, Undo, UndoneVault, World, file, files, mv, note, on_disk,
    renamed_notes, undo,
};

fn edited(path: &str, text: &str) -> Note {
    Note {
        index: IndexState::Outdated,
        ..note(path, text)
    }
}

fn unlisted(path: &str, text: &str) -> Note {
    Note {
        index: IndexState::NotIndexed,
        ..note(path, text)
    }
}

fn evicted(path: &str, last_known: &str) -> Note {
    Note {
        online_only: true,
        ..note(path, last_known)
    }
}

fn resolve(volume: Volume, present: &[&str], src: &str, raw: &str) -> Option<String> {
    FileSet::new(volume, files(present))
        .resolve(&file(src), raw.as_bytes())
        .map(|path| path.to_string())
}

fn renames(before: &[&str], moves: &[(&str, &str)]) -> World {
    let moves = moves.iter().map(|(old, new)| mv(old, new)).collect();
    World::renames(INSENSITIVE, &files(before), moves, Vec::new())
}

fn folder(before: &[&str], old: &str, new: &str) -> World {
    World::folder(INSENSITIVE, &files(before), old, new)
}

fn planned(world: &World, note: &Note) -> Outcome {
    plan(&link_spans, &world.change(), note)
}

fn rewritten(world: &World, path: &str, text: &str) -> String {
    match planned(world, &note(path, text)) {
        Outcome::Rewritten(text) => text,
        other => panic!("{path} is {other:?}"),
    }
}

fn there_and_back(world: &World, path: &str, text: &str) -> String {
    let rename = |change: &Change, note: &Note| {
        let renamed = rewrite_vault(&link_spans, change, std::slice::from_ref(note));
        assert_eq!(renamed.skipped, []);
        renamed_notes(change, &renamed, std::slice::from_ref(note)).remove(0)
    };
    let there = rename(&world.change(), &note(path, text));
    let back = rename(&world.reversed().change(), &there);
    assert_eq!(back.path, file(path));
    back.text
}

fn stray(note: &str, target: &str, without_rename: Option<&str>) -> Stray {
    Stray {
        note: file(note),
        target: target.as_bytes().to_vec(),
        without_rename: without_rename.map(file),
    }
}

fn renamed(world: &World, notes: &[Note]) -> Renamed {
    rewrite_vault(&link_spans, &world.change(), notes)
}

fn undo_seeing(
    world: &World,
    notes: &[Note],
    on_disk: &[FilePath],
    visible: &[FilePath],
    visible_next: &[FilePath],
    later: Option<Vec<Note>>,
) -> Option<UndoneVault> {
    let change = world.change();
    let renamed = rewrite_vault(&link_spans, &change, notes);
    let notes = later.unwrap_or_else(|| renamed_notes(&change, &renamed, notes));
    let from = Undo {
        files: on_disk,
        visible,
        visible_next,
        notes: &notes,
    };
    undo(&link_spans, &change, &renamed, &from)
}

fn undo_after(
    world: &World,
    notes: &[Note],
    on_disk: &[&str],
    later: Option<Vec<Note>>,
) -> Option<UndoneVault> {
    let on_disk = files(on_disk);
    let change = world.change();
    let next: Vec<FilePath> = on_disk.iter().map(|path| change.undo_path(path)).collect();
    undo_seeing(world, notes, &on_disk, &on_disk, &next, later)
}

fn undone(
    on_disk: &[&str],
    notes: Vec<Note>,
    skipped: &[(&str, Skip)],
    broken: &[&str],
) -> Option<UndoneVault> {
    Some(UndoneVault {
        files: files(on_disk),
        notes,
        skipped: skipped
            .iter()
            .map(|(path, why)| (file(path), *why))
            .collect(),
        broken: files(broken),
    })
}

#[test]
fn a_parent_folder_and_a_fragment() {
    assert_eq!(
        resolve(
            INSENSITIVE,
            &["Projects/My Note.md", "Daily/Today.md"],
            "Daily/Today.md",
            "../Projects/My Note.md#Plan"
        )
        .as_deref(),
        Some("Projects/My Note.md")
    );
}

#[test]
fn percent_escapes_are_decoded_and_invalid_ones_stay_literal() {
    for (present, raw, found) in [
        ("My Note.md", "my%20note.md", true),
        ("\u{e9}.md", "%C3%A9.md", true),
        ("\u{e9}.md", "%c3%a9.md", true),
        ("100% done.md", "100% done.md", true),
        ("a\\b.md", "a\\b.md", true),
        ("a%2.md", "a%2.md", true),
        ("a%2", "a%2", true),
        ("a%G0", "a%G0", true),
        ("p/a.md", "p%2Fa.md", false),
        ("p/a.md", "p%2fa.md", false),
    ] {
        assert_eq!(
            resolve(INSENSITIVE, &[present], "n.md", raw).as_deref(),
            found.then_some(present),
            "{raw}"
        );
    }
}

#[test]
fn case_counts_only_on_a_case_sensitive_volume() {
    assert_eq!(
        resolve(INSENSITIVE, &["B.md"], "a.md", "b.md").as_deref(),
        Some("B.md")
    );
    assert_eq!(resolve(SENSITIVE, &["B.md"], "a.md", "b.md"), None);
    assert_eq!(
        resolve(SENSITIVE, &["\u{e9}.md"], "a.md", "e\u{301}.md").as_deref(),
        Some("\u{e9}.md")
    );
}

#[test]
fn the_exact_spelling_wins_then_the_smallest_path() {
    let both = ["strasse.md", "stra\u{df}e.md"];
    let found = |present: &[&str], raw| resolve(INSENSITIVE, present, "a.md", raw);
    assert_eq!(
        found(&both, "stra\u{df}e.md").as_deref(),
        Some("stra\u{df}e.md")
    );
    assert_eq!(found(&both, "STRASSE.md").as_deref(), Some("strasse.md"));
    assert_eq!(
        found(&["stra\u{df}e.md", "strasse.md"], "STRASSE.md").as_deref(),
        Some("strasse.md")
    );
    assert_eq!(
        found(&["strasse.md"], "stra\u{df}e.md").as_deref(),
        Some("strasse.md")
    );
    assert_eq!(
        found(&["P b/x.md", "P/x.md", "p b/x.md", "p/x.md"], "%50/X.md").as_deref(),
        Some("P/x.md")
    );
    let mut sorted = files(&["p b/x.md", "p/x.md", "p", "p-/x.md"]);
    sorted.sort();
    assert_eq!(sorted, files(&["p", "p/x.md", "p b/x.md", "p-/x.md"]));
}

#[test]
fn targets_that_never_name_a_file() {
    let present = [
        "a.md",
        "p/a.md",
        "www.a.md",
        "mailto:x",
        "C:/a.md",
        "h+t-t.p:a",
    ];
    for raw in [
        "",
        "#a.md",
        "\\#a.md",
        "/a.md",
        "\\/a.md",
        "http://a.md",
        "mailto:x",
        "C:/a.md",
        "h+t-t.p:a",
        "www.a.md",
        "WwW.a.md",
        "p/",
        "p/#a.md",
        ".",
        "..",
        "p/..",
        "p/%2E",
        "p/.%2e",
        "..%2Fa.md",
    ] {
        for src in ["n.md", "p/n.md"] {
            assert_eq!(locate(&file(src), raw.as_bytes()), None, "{raw}");
            assert_eq!(resolve(INSENSITIVE, &present, src, raw), None, "{raw}");
        }
    }
    for (raw, name) in [
        ("www", "www"),
        ("1a:b", "1a:b"),
        ("a b:c", "a b:c"),
        ("./C:/a.md", "C:/a.md"),
        ("./www.a.md", "www.a.md"),
        ("a%3Ab", "a:b"),
        ("p/../\\a\\.md", "\\a.md"),
        ("p//./a.md", "p/a.md"),
    ] {
        let place = locate(&file("n.md"), raw.as_bytes()).expect("these name files");
        assert_eq!(
            (place.levels_above_vault(), str::from_utf8(place.path())),
            (0, Ok(name))
        );
    }
}

#[test]
fn places_above_the_vault_are_named_but_hold_no_files() {
    for (src, raw, above, path) in [
        ("n.md", "../a.md", 1, "a.md"),
        ("p/n.md", "../../../x/a.md", 2, "x/a.md"),
        ("p/n.md", "../../x/../a.md", 1, "a.md"),
        ("p/n.md", "../../x/../../a.md", 2, "a.md"),
        ("p/q/n.md", "../a.md", 0, "p/a.md"),
    ] {
        let place = locate(&file(src), raw.as_bytes()).expect("these name files");
        assert_eq!(
            (place.levels_above_vault(), str::from_utf8(place.path())),
            (above, Ok(path)),
            "{raw}"
        );
        assert_eq!(resolve(INSENSITIVE, &["a.md", "x/a.md"], src, raw), None);
    }
}

#[test]
fn written_targets() {
    for (src, dst, target) in [
        (
            "Daily/Today.md",
            "Projects/My Note.md",
            "../Projects/My Note.md",
        ),
        ("a.md", "x>y.md", "x%3Ey.md"),
        ("a.md", "C# notes.md", "C%23 notes.md"),
        ("a.md", "Plan: 50%.md", "Plan%3A 50%25.md"),
        ("a.md", "$`<\\\u{7f}\u{1}.md", "%24%60%3C%5C%7F%01.md"),
        ("a.md", "\u{e9} (1)!&.md", "\u{e9} (1)!&.md"),
        ("a.md", "www.site.md", "./www.site.md"),
        ("a.md", "WWW.site/b.md", "./WWW.site/b.md"),
        ("a.md", "wwwx.md", "wwwx.md"),
        ("d/a.md", "www.site.md", "../www.site.md"),
        ("www.f/a.md", "www.f/www.b.md", "./www.b.md"),
        ("p/q/a.md", "p/q/b.md", "b.md"),
        ("p/q/a.md", "p/r/b.md", "../r/b.md"),
        ("p/q/a.md", "p/q", "../q"),
        ("p/q/a.md", "pq/q/b.md", "../../pq/q/b.md"),
        ("p/p/a.md", "p/b.md", "../b.md"),
        ("p/a.md", "P/b.md", "../P/b.md"),
    ] {
        assert_eq!(target_for(&file(src), &file(dst)), target);
    }
    let outside = locate(&file("a.md"), b"../Photos/x.png").expect("a place outside the vault");
    assert_eq!(
        target_naming(&file("d/a.md"), &outside),
        "../../Photos/x.png"
    );
    let same_name = locate(&file("a.md"), b"../d/x.png").expect("a place outside the vault");
    assert_eq!(target_naming(&file("d/a.md"), &same_name), "../../d/x.png");
}

#[test]
fn only_destinations_are_rewritten() {
    assert_eq!(
        rewritten(
            &renames(&["a.md", "n.md"], &[("a.md", "dir/b c.md")]),
            "n.md",
            "see [a.md](<a.md#h> \"a.md\"), [x](a.md), [y](<b.md>) a.md"
        ),
        "see [a.md](<dir/b c.md#h> \"a.md\"), [x](<dir/b c.md>), [y](<b.md>) a.md"
    );
}

#[test]
fn a_link_in_another_form_is_edited_only_when_it_stops_working() {
    let world = renames(&["a.md", "p/n.md"], &[("a.md", "A.md")]);
    let text = "[a](../a.md) [a](<../a%2Emd>) [a](<.././a.md#h>)";
    assert_eq!(planned(&world, &note("p/n.md", text)), Outcome::Unchanged);
    assert_eq!(
        rewritten(&world, "p/n.md", &format!("{text} [a](<../a.md>)")),
        format!("{text} [a](<../A.md>)")
    );
}

#[test]
fn two_files_swap() {
    let world = renames(
        &["a.md", "b.md", "n.md"],
        &[("a.md", "b.md"), ("b.md", "a.md")],
    );
    assert_eq!(
        rewritten(&world, "n.md", "[a](<a.md>) [b](<b.md>)"),
        "[a](<b.md>) [b](<a.md>)"
    );
    assert_eq!(
        rewritten(&world, "a.md", "[me](<a.md>) [b](<b.md>)"),
        "[me](<b.md>) [b](<a.md>)"
    );
}

#[test]
fn a_folder_is_renamed() {
    let present = ["Old/a.md", "Old/sub/b.md", "Older/c.md", "n.md"];
    let (moves, folders) = folder_moves(&files(&present), &file("Old"), &file("New"));
    assert_eq!(
        moves,
        [
            mv("Old/a.md", "New/a.md"),
            mv("Old/sub/b.md", "New/sub/b.md")
        ]
    );
    assert_eq!(folders, [mv("Old", "New"), mv("Old/sub", "New/sub")]);
    let world = folder(&present, "Old", "New");
    assert_eq!(
        rewritten(
            &world,
            "Old/a.md",
            "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<../Old/sub/b.md>)"
        ),
        "[b](<sub/b.md>) [c](<../Older/c.md>) [up](<sub/b.md>)"
    );
    assert_eq!(
        rewritten(&world, "n.md", "[a](<Old/a.md>) [c](<Older/c.md>)"),
        "[a](<New/a.md>) [c](<Older/c.md>)"
    );
}

#[test]
fn a_dangling_link_in_a_moved_note_keeps_its_place() {
    let world = renames(&["p/a.md", "q/x.md"], &[("p/a.md", "q/a.md")]);
    assert_eq!(
        rewritten(&world, "p/a.md", "[x](<x.md>)"),
        "[x](<../p/x.md>)"
    );
    let world = renames(&["p/a.md", "x.md"], &[("p/a.md", "p/q/a.md")]);
    assert_eq!(
        rewritten(&world, "p/a.md", "[x](<../../x.md>)"),
        "[x](<../../../x.md>)"
    );
    let same_folder = renames(&["p/a.md"], &[("p/a.md", "p/b.md")]);
    assert_eq!(
        planned(&same_folder, &note("p/a.md", "[x](x.md) [y](../X.md)")),
        Outcome::Unchanged
    );
}

#[test]
fn a_dangling_link_moves_with_its_folder() {
    let world = folder(&["p/a.md", "r/n.md"], "p", "q");
    assert_eq!(
        rewritten(
            &world,
            "p/a.md",
            "[x](<x.md>) [y](<../P/sub/y.md>) [n](<../r/z.md>)"
        ),
        "[x](<x.md>) [y](<sub/y.md>) [n](<../r/z.md>)"
    );
    let world = folder(&["p/a.md", "n.md"], "p", "q");
    assert_eq!(
        planned(&world, &note("n.md", "[x](<p/x.md>)")),
        Outcome::Unchanged
    );
    assert_eq!(
        planned(&world, &note("p/a.md", "[x](<../../p/x.md>)")),
        Outcome::Unchanged
    );
}

#[test]
fn a_new_file_at_the_old_path_does_not_take_over_the_links() {
    let mut world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    world.after.push(file("a.md"));
    let change = world.change();
    assert_eq!(
        rewritten(&world, "n.md", "[a](<a.md>) [a](a.md)"),
        "[a](<b.md>) [a](<b.md>)"
    );
    let affected = notes_affected_by_rename(&change);
    assert_eq!(
        *affected.link_keys(),
        ["a.md", "b.md"].map(str::to_owned).into()
    );
    let include = |path, index, keys: &[&str]| affected.include(&file(path), index, keys);
    assert!(include("n.md", IndexState::Current, &["x.md", "a.md"]));
    assert!(include("a.md", IndexState::Current, &[]));
    assert!(include("m.md", IndexState::Outdated, &[]));
    assert!(!include("m.md", IndexState::Current, &["x.md"]));
    assert!(!include("m.md", IndexState::NotIndexed, &[]));
}

#[test]
fn a_respelled_folder_leaves_a_working_place_alone() {
    let text = "[x](<../p/x.md>)";
    let world = |volume| World::folder(volume, &files(&["p/a.md"]), "p", "P");
    assert_eq!(
        planned(&world(INSENSITIVE), &note("p/a.md", text)),
        Outcome::Unchanged
    );
    assert_eq!(rewritten(&world(SENSITIVE), "p/a.md", text), "[x](<x.md>)");
}

#[test]
fn the_deepest_renamed_folder_carries_a_dangling_link() {
    let mut world = renames(
        &["p/s/a.md", "p/b.md"],
        &[("p/s/a.md", "t/a.md"), ("p/b.md", "q/b.md")],
    );
    world.folders = vec![mv("p", "q"), mv("p/s", "t")];
    assert_eq!(
        rewritten(&world, "p/s/a.md", "[x](<x.md>) [y](<../y.md>)"),
        "[x](<x.md>) [y](<../q/y.md>)"
    );
}

#[test]
fn a_web_address_is_not_a_path() {
    assert_eq!(
        rewritten(
            &renames(&["p/a.md"], &[("p/a.md", "a.md")]),
            "p/a.md",
            "[x](www.example.com) [y](WWW.example.com/a#b) [t](TODO)"
        ),
        "[x](www.example.com) [y](WWW.example.com/a#b) [t](<p/TODO>)"
    );
}

#[test]
fn a_file_named_like_a_web_address_is_reached_through_a_path() {
    let world = renames(&["a.md", "n.md", "d/m.md"], &[("a.md", "www.site.md")]);
    assert_eq!(
        rewritten(&world, "n.md", "[a](<a.md>)"),
        "[a](<./www.site.md>)"
    );
    assert_eq!(
        rewritten(&world, "d/m.md", "[a](<../a.md>)"),
        "[a](<../www.site.md>)"
    );
}

#[test]
fn folder_links_are_never_edited() {
    let world = folder(&["p/a.md", "n.md"], "p", "q");
    let kept = "[f](<../p/>) [g](<../p/#h>) [d](<.>) [u](<..>) [e](\\#x) [s](<..%2Fn.md>)";
    assert_eq!(
        rewritten(&world, "p/a.md", &format!("{kept} [p](<../p>)")),
        format!("{kept} [p](<../q>)")
    );
}

#[test]
fn notes_outside_the_index_are_left_alone() {
    let mut world = renames(
        &["a.md", "p/n.md"],
        &[("a.md", "b.md"), ("p/n.md", ".trash/n.md")],
    );
    let unlisted_notes = [unlisted("unlisted.md", "[a](<a.md>) [b](<b.md>)")];
    assert_eq!(renamed(&world, &unlisted_notes), Renamed::default());
    world.after = files(&["b.md"]);
    let hidden = [note("p/n.md", "[a](<../a.md>)")];
    assert_eq!(renamed(&world, &hidden), Renamed::default());
}

#[test]
fn attachments_are_followed() {
    let world = renames(
        &["d/n.md", "img/a.png", "b.pdf"],
        &[("img/a.png", "img/z.png"), ("d/n.md", "n.md")],
    );
    assert_eq!(
        rewritten(&world, "d/n.md", "![a](<../img/a.png>) [b](<../b.pdf>)"),
        "![a](<img/z.png>) [b](<b.pdf>)"
    );
}

#[test]
fn an_image_inside_a_link_is_rewritten_with_it() {
    let text = "[![alt](<img.png>)](<note.md>)";
    let span = |start, end| LinkSpan {
        start,
        end,
        angle: true,
    };
    let mut spans = link_spans(text);
    spans.sort();
    assert_eq!(spans, [span(9, 16), span(21, 28)]);
    let world = renames(
        &["img.png", "note.md", "n.md"],
        &[("img.png", "pic one.png"), ("note.md", "m.md")],
    );
    let new = "[![alt](<pic one.png>)](<m.md>)";
    assert_eq!(rewritten(&world, "n.md", text), new);
    let outer_first = |text: &str| {
        let mut spans = link_spans(text);
        spans.sort();
        spans.reverse();
        spans
    };
    assert_eq!(
        plan(&outer_first, &world.change(), &note("n.md", text)),
        Outcome::Rewritten(new.to_owned())
    );
}

#[test]
fn a_note_whose_links_would_change_is_skipped() {
    assert_eq!(
        planned(
            &renames(&["a.md", "n.md"], &[("a.md", "b.md")]),
            &note("n.md", "note <!IMPORTANT see [a](a.md) now")
        ),
        Outcome::Skipped(Skip::LinksWouldChange)
    );
}

#[test]
fn a_dead_link_with_bytes_that_are_not_utf8_does_not_hold_up_its_note() {
    let world = renames(&["p/n.md", "p/a.md", "b.md"], &[("p/n.md", "q/n.md")]);
    let text = "[pdf](<caf%E9.pdf>) [x](%FF.md#caf\u{e9}) [a](<a.md>) [b](<../b.md>) \
                [m](<caf%C3%A9/%c3%A9%c3.md>) [out](<../../%ED%A0%80>)";
    let new = "[pdf](<../p/caf%E9.pdf>) [x](<../p/%FF.md#caf\u{e9}>) [a](<../p/a.md>) [b](<../b.md>) \
               [m](<../p/caf\u{e9}/\u{e9}%C3.md>) [out](<../../%ED%A0%80>)";
    let notes = [note("p/n.md", text)];
    let done = renamed(&world, &notes);
    assert_eq!(done.skipped, []);
    assert_eq!(done.edits.len(), 1);
    assert_eq!(done.edits[0].wrote, new);
    let links = |path: &str, text: &str| {
        let mut spans = link_spans(text);
        spans.sort();
        let place = |span: &LinkSpan| locate(&file(path), &text.as_bytes()[span.start..span.end]);
        spans.iter().map(place).collect::<Vec<_>>()
    };
    assert_eq!(links("q/n.md", new), links("p/n.md", text));
    assert_eq!(links("q/n.md", new).len(), 6);
    assert_eq!(
        rewritten(&world.reversed(), "q/n.md", new),
        "[pdf](<caf%E9.pdf>) [x](<%FF.md#caf\u{e9}>) [a](<a.md>) [b](<../b.md>) \
         [m](<caf\u{e9}/\u{e9}%C3.md>) [out](<../../%ED%A0%80>)"
    );
    assert_eq!(
        there_and_back(&world, "p/n.md", "[pdf](<caf%E9.pdf>) [x](<%FF.md>)"),
        "[pdf](<caf%E9.pdf>) [x](<%FF.md>)"
    );
}

#[test]
fn a_dead_link_with_bytes_that_are_not_utf8_never_follows_a_file_named_with_u_fffd() {
    let before = ["n.md", "caf\u{fffd}.pdf"];
    let world = renames(&before, &[("caf\u{fffd}.pdf", "old/menu.pdf")]);
    let dead = note("n.md", "[p](<caf%E9.pdf>)");
    assert_eq!(planned(&world, &dead), Outcome::Unchanged);
    assert_eq!(renamed(&world, &[dead]), Renamed::default());
    for volume in [INSENSITIVE, SENSITIVE] {
        for raw in ["caf%E9.pdf", "caf%e9.pdf", "./caf%FF.pdf#h"] {
            assert_eq!(resolve(volume, &before, "n.md", raw), None, "{raw}");
            let key = link_key(volume, &file("n.md"), raw.as_bytes());
            assert_eq!(key, None, "{raw}");
        }
    }
    assert_eq!(
        rewritten(&world, "n.md", "[p](<caf\u{fffd}.pdf>)"),
        "[p](<old/menu.pdf>)"
    );
}

#[test]
fn a_dead_link_with_bytes_that_are_not_utf8_never_follows_a_folder_named_with_u_fffd() {
    let mut world = folder(&["n.md", "p\u{fffd}/a.md"], "p\u{fffd}", "q");
    world.moves.push(mv("n.md", "r/n.md"));
    let world = World::renames(world.volume, &world.before, world.moves, world.folders);
    assert_eq!(
        rewritten(&world, "n.md", "[x](<p%FF/x.md>) [x](<p\u{fffd}/x.md>)"),
        "[x](<../p%FF/x.md>) [x](<../q/x.md>)"
    );
}

#[test]
fn bytes_that_are_not_utf8_are_written_percent_encoded() {
    for (named, written) in [
        ("caf%E9.pdf", "caf%E9.pdf"),
        ("%FF.md", "%FF.md"),
        ("%ff.md", "%FF.md"),
        ("caf%C3%A9.pdf", "caf\u{e9}.pdf"),
        ("%C3%A9%C3", "\u{e9}%C3"),
        ("%A9%C3%A9", "%A9\u{e9}"),
        ("%C3%C3%A9", "%C3\u{e9}"),
        ("%C3%25%A9", "%C3%25%A9"),
        ("%C3/%A9", "%C3/%A9"),
        ("%E2%82", "%E2%82"),
        ("%E2%82%AC", "\u{20ac}"),
        ("%E2%82a", "%E2%82a"),
        ("%F0%9F%98%80", "\u{1f600}"),
        ("%F0%9F%98", "%F0%9F%98"),
        ("%C0%AF", "%C0%AF"),
        ("%E0%80%AF", "%E0%80%AF"),
        ("%E0%A0%80", "\u{800}"),
        ("%F0%80%80%AF", "%F0%80%80%AF"),
        ("%F0%90%80%80", "\u{10000}"),
        ("%ED%9F%BF", "\u{d7ff}"),
        ("%ED%A0%80", "%ED%A0%80"),
        ("%ED%A0%BD%ED%B8%80", "%ED%A0%BD%ED%B8%80"),
        ("%EE%80%80", "\u{e000}"),
        ("%F4%8F%BF%BF", "\u{10ffff}"),
        ("%F4%90%80%80", "%F4%90%80%80"),
        ("%F5%80%80%80", "%F5%80%80%80"),
    ] {
        let place = locate(&file("n.md"), named.as_bytes()).expect("these name files");
        let target = target_naming(&file("n.md"), &place);
        assert_eq!(target, written, "{named}");
        let read = locate(&file("n.md"), target.as_bytes());
        assert_eq!(read, Some(place), "{named}");
    }
}

#[test]
fn a_span_that_cuts_a_character_is_never_used() {
    let change = renames(&["p/n.md"], &[("p/n.md", "q/n.md")]).change();
    let planned = |text: &str, start, new: &str| {
        let angle = LinkSpan {
            start: new.len() - "../p/%A9a.md>".len(),
            end: new.len() - 1,
            angle: true,
        };
        let bare = LinkSpan {
            start,
            end: text.len(),
            angle: false,
        };
        let scan = |seen: &str| vec![if seen == text { bare } else { angle }];
        plan(&scan, &change, &note("p/n.md", text))
    };
    let new = "x<../p/%A9a.md>";
    assert_eq!(
        planned("x%A9a.md", 1, new),
        Outcome::Rewritten(new.to_owned())
    );
    assert_eq!(
        planned("\u{e9}a.md", 1, new),
        Outcome::Skipped(Skip::LinksWouldChange)
    );
}

#[test]
fn spans_that_do_not_fit_the_text_are_never_used() {
    let world = renames(
        &["a.md", "<a.md", "n.md"],
        &[("a.md", "b.md"), ("<a.md", "b.md")],
    );
    let span = |start, end, angle| LinkSpan { start, end, angle };
    let planned = |text: &str, spans: &[LinkSpan], new_spans: &[LinkSpan]| {
        let scan = |seen: &str| if seen == text { spans } else { new_spans }.to_vec();
        plan(&scan, &world.change(), &note("n.md", text))
    };
    assert_eq!(
        planned("<a.md>", &[span(1, 5, true)], &[span(1, 5, true)]),
        Outcome::Rewritten("<b.md>".to_owned())
    );
    for (text, spans, new_spans) in [
        (
            "a.md",
            vec![span(0, 4, false), span(0, 4, false)],
            vec![span(1, 5, true), span(7, 11, true)],
        ),
        ("(a.md>", vec![span(1, 5, true)], vec![span(1, 5, true)]),
        ("<a.md)", vec![span(1, 5, true)], vec![span(1, 5, true)]),
        ("<a.md", vec![span(1, 5, true)], vec![span(1, 5, true)]),
        ("a.md>", vec![span(0, 4, true)], vec![span(1, 5, true)]),
        ("a.md", vec![span(0, 9, false)], vec![span(1, 5, true)]),
        ("<a.md", vec![span(0, 5, false)], vec![span(1, 5, true)]),
        ("a.md#\n", vec![span(0, 6, false)], vec![span(1, 7, true)]),
        ("<a.md#>>", vec![span(1, 7, true)], vec![span(1, 8, true)]),
        ("<a.md#<>", vec![span(1, 7, true)], vec![span(1, 8, true)]),
        ("<a.md#\n>", vec![span(1, 7, true)], vec![span(1, 7, true)]),
        ("<a.md>", vec![span(1, 5, true)], vec![span(1, 4, true)]),
        ("<a.md>", vec![span(1, 5, true)], Vec::new()),
    ] {
        assert_eq!(
            planned(text, &spans, &new_spans),
            Outcome::Skipped(Skip::LinksWouldChange),
            "{text:?} {spans:?}"
        );
    }
}

#[test]
fn a_note_changed_since_it_was_indexed_is_skipped() {
    let world = renames(
        &["p/q/a.md", "p/x.md", "p/q/x.md"],
        &[("p/q/a.md", "p/a.md")],
    );
    assert_eq!(
        planned(&world, &edited("p/q/a.md", "[x](<../x.md>)")),
        Outcome::Skipped(Skip::ContentChanged)
    );
    assert_eq!(
        planned(&world, &edited("p/q/a.md", "no links")),
        Outcome::Unchanged
    );
}

#[test]
fn online_only_notes_are_skipped_and_reported() {
    let world = renames(
        &["a.md", "n.md", "m.md", "k.md", "i.md"],
        &[("a.md", "b.md")],
    );
    let notes = [
        evicted("n.md", "[a](<a.md>)"),
        evicted("m.md", "[k](<k.md>)"),
        evicted("k.md", ""),
        Note {
            index: IndexState::NotIndexed,
            ..evicted("i.md", "[a](<a.md>)")
        },
        Note {
            index: IndexState::Outdated,
            ..evicted("a.md", "[a](<a.md>)")
        },
    ];
    assert_eq!(
        renamed(&world, &notes),
        Renamed {
            skipped: vec![
                (file("n.md"), Skip::OnlineOnly),
                (file("b.md"), Skip::OnlineOnly)
            ],
            ..Renamed::default()
        }
    );
    let world = renames(&["p/a.md", "p/x.md", "q/x.md"], &[("p/a.md", "q/a.md")]);
    assert_eq!(
        renamed(&world, &[evicted("p/a.md", "[x](<x.md>)")]),
        Renamed {
            skipped: vec![(file("q/a.md"), Skip::OnlineOnly)],
            strays: vec![stray("q/a.md", "x.md", Some("p/x.md"))],
            ..Renamed::default()
        }
    );
    assert_eq!(
        renamed(&world, &[evicted("p/a.md", "")]),
        Renamed::default()
    );
    let world = folder(&["p/a.md", "n.md"], "p", "P");
    assert_eq!(
        renamed(&world, &[evicted("n.md", "[a](<p/a.md>)")]).skipped,
        [(file("n.md"), Skip::OnlineOnly)]
    );
}

#[test]
fn a_link_to_a_replaced_file_keeps_its_place() {
    let world = World {
        volume: INSENSITIVE,
        before: files(&["p/a.md", "b.md", "p/n.md"]),
        after: files(&["p/a.md", "n.md"]),
        moves: vec![mv("b.md", "p/a.md"), mv("p/n.md", "n.md")],
        folders: Vec::new(),
    };
    assert_eq!(world.change().follow(&file("p/a.md")), None);
    assert_eq!(rewritten(&world, "p/n.md", "[a](<a.md>)"), "[a](<p/a.md>)");
}

#[test]
fn renames_that_a_reverse_rename_does_not_restore() {
    for (world, path, text, back) in [
        (
            renames(&["a.md", "n.md"], &[("a.md", "b.md")]),
            "n.md",
            "[b](<b.md>)",
            "[b](<a.md>)",
        ),
        (
            renames(&["dir/a.md", "dir/n.md"], &[("dir/a.md", "dir/b.md")]),
            "dir/n.md",
            "[a](<../dir/a.md>)",
            "[a](<a.md>)",
        ),
        (
            folder(&["z/a.md"], "z", "q"),
            "z/a.md",
            "[x](<../q/x.md>)",
            "[x](<x.md>)",
        ),
        (
            World {
                folders: vec![mv("p", "q")],
                ..renames(
                    &["p/a.md", "z.md"],
                    &[("p/a.md", "q/a.md"), ("z.md", "q/x.md")],
                )
            },
            "p/a.md",
            "[x](<x.md>)",
            "[x](<../z.md>)",
        ),
        (
            World {
                folders: vec![mv("p", "q"), mv("z", "q/sub")],
                ..renames(
                    &["p/a.md", "z/b.md"],
                    &[("p/a.md", "q/a.md"), ("z/b.md", "q/sub/b.md")],
                )
            },
            "p/a.md",
            "[x](<sub/x.md>)",
            "[x](<../z/x.md>)",
        ),
        (
            folder(&["p/x.md", "n.md"], "p", "p/q"),
            "n.md",
            "[x](<p/q/x.md>)",
            "[x](<p/x.md>)",
        ),
        (
            folder(&["a/b/b/r.md", "n.md"], "a/b", "a"),
            "n.md",
            "[r](<a/b/r.md>)",
            "[r](<a/b/b/r.md>)",
        ),
    ] {
        assert_eq!(there_and_back(&world, path, text), back, "{world:?}");
    }
}

#[test]
fn a_swap_in_finder_retargets_a_skipped_note_but_undo_does_not() {
    let world = renames(
        &["a.md", "b.md", "n.md", "m.md"],
        &[("a.md", "b.md"), ("b.md", "a.md")],
    );
    let notes = [
        edited("n.md", "[a](<a.md>)"),
        note("m.md", "[a](a.md) [b](<./b.md>)"),
        note("a.md", "[me](<a.md>)"),
        note("b.md", ""),
    ];
    let done = renamed(&world, &notes);
    assert_eq!(done.skipped, [(file("n.md"), Skip::ContentChanged)]);
    assert_eq!(done.strays, [stray("n.md", "a.md", Some("a.md"))]);
    assert_eq!(
        rewritten(&world.reversed(), "n.md", "[a](<a.md>)"),
        "[a](<b.md>)"
    );
    assert_eq!(
        undo_after(&world, &notes, &["b.md", "a.md", "n.md", "m.md"], None),
        undone(&["a.md", "b.md", "n.md", "m.md"], notes.to_vec(), &[], &[])
    );
}

#[test]
fn undo_restores_a_captured_dangling_link() {
    let world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    let notes = [note("n.md", "[b](<b.md>) [a](a.md)")];
    assert_eq!(
        renamed(&world, &notes),
        Renamed {
            edits: vec![Edit {
                old: file("n.md"),
                new: file("n.md"),
                was: "[b](<b.md>) [a](a.md)".to_owned(),
                wrote: "[b](<b.md>) [a](<b.md>)".to_owned(),
            }],
            skipped: Vec::new(),
            strays: vec![stray("n.md", "b.md", None)],
        }
    );
    assert_eq!(
        undo_after(&world, &notes, &["b.md", "n.md"], None),
        undone(&["a.md", "n.md"], notes.to_vec(), &[], &[])
    );
}

#[test]
fn undo_after_the_note_was_edited_deleted_or_evicted() {
    let world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    let notes = [note("n.md", "[a](<a.md>)")];
    let later = |text| Some(vec![note("n.md", text)]);
    let after = ["b.md", "n.md"];
    let before = ["a.md", "n.md"];
    let changed = [("n.md", Skip::ContentChanged)];
    assert_eq!(
        undo_after(&world, &notes, &after, later("[a](<b.md>) more")),
        undone(
            &before,
            vec![note("n.md", "[a](<b.md>) more")],
            &changed,
            &["n.md"]
        )
    );
    assert_eq!(
        undo_after(&world, &notes, &after, later("rewritten")),
        undone(&before, vec![note("n.md", "rewritten")], &changed, &[])
    );
    assert_eq!(
        undo_after(&world, &notes, &["b.md"], Some(Vec::new())),
        undone(&["a.md"], Vec::new(), &[("n.md", Skip::NoteMissing)], &[])
    );
    let gone_online = evicted("n.md", "[a](<b.md>)");
    assert_eq!(
        undo_after(&world, &notes, &after, Some(vec![gone_online.clone()])),
        undone(
            &before,
            vec![gone_online],
            &[("n.md", Skip::OnlineOnly)],
            &["n.md"]
        )
    );
}

#[test]
fn undo_reports_notes_created_or_extended_since() {
    let world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    let created = note("new.md", "[b](<b.md>)");
    assert_eq!(
        undo_after(
            &world,
            &[note("n.md", "[a](<a.md>)")],
            &["b.md", "n.md", "new.md"],
            Some(vec![note("n.md", "[a](<b.md>)"), created.clone()])
        ),
        undone(
            &["a.md", "n.md", "new.md"],
            vec![note("n.md", "[a](<a.md>)"), created],
            &[],
            &["new.md"]
        )
    );
    let world = renames(&["p/n.md", "p/x.md", "q/x.md"], &[("p/n.md", "q/n.md")]);
    assert_eq!(
        undo_after(
            &world,
            &[note("p/n.md", "hello")],
            &["q/n.md", "p/x.md", "q/x.md"],
            Some(vec![note("q/n.md", "hello [x](<x.md>)")])
        ),
        undone(
            &["p/n.md", "p/x.md", "q/x.md"],
            vec![note("p/n.md", "hello [x](<x.md>)")],
            &[],
            &["p/n.md"]
        )
    );
    let world = folder(&["p/a.md", "t/n.md", "n.md"], "p", "t/q");
    assert_eq!(
        undo_after(
            &world,
            &[],
            &["t/q/a.md", "t/n.md", "n.md", "t/q/new.md"],
            Some(vec![note("t/q/new.md", "[n](<../n.md>)")])
        ),
        undone(
            &["p/a.md", "t/n.md", "n.md", "p/new.md"],
            vec![note("p/new.md", "[n](<../n.md>)")],
            &[],
            &["p/new.md"]
        )
    );
}

#[test]
fn undo_reports_only_losses_beyond_the_record() {
    let world = renames(&["a.md", "m.md"], &[("a.md", "b.md")]);
    let after_undo = |was: Note, now: Note| {
        let undone = undo_after(&world, &[was], &["b.md", "m.md"], Some(vec![now]));
        undone.expect("nothing is in the way").broken
    };
    let reported = [file("m.md")];
    let link = "[b](<b.md>)";
    assert_eq!(after_undo(note("m.md", ""), note("m.md", link)), reported);
    assert_eq!(after_undo(note("m.md", ""), unlisted("m.md", link)), []);
    assert_eq!(
        after_undo(note("m.md", link), note("m.md", "[b](<b.md>) more")),
        []
    );
    assert_eq!(
        after_undo(note("m.md", link), note("m.md", "[b](<b.md>) [c](<b.md>)")),
        reported
    );
    assert_eq!(
        after_undo(note("m.md", link), note("m.md", "[again](<b.md>)")),
        []
    );
    assert_eq!(after_undo(evicted("m.md", link), note("m.md", link)), []);
    assert_eq!(
        after_undo(evicted("m.md", ""), note("m.md", link)),
        reported
    );
}

#[test]
fn undo_takes_new_files_along_with_their_folder() {
    let world = folder(&["p/a.md", "n.md"], "p", "q");
    let on_disk = ["q/a.md", "n.md", "q/new.md"];
    assert_eq!(
        undo_after(&world, &[], &on_disk, None),
        undone(&["p/a.md", "n.md", "p/new.md"], Vec::new(), &[], &[])
    );
    let dangling = [note("n.md", "[x](<q/new.md>)")];
    assert_eq!(
        undo_after(&world, &dangling, &on_disk, None),
        undone(
            &["p/a.md", "n.md", "p/new.md"],
            dangling.to_vec(),
            &[],
            &["n.md"]
        )
    );
}

#[test]
fn undo_leaves_files_that_were_always_in_the_new_folder() {
    let world = folder(&["p/a.md", "q/b.md"], "p", "q");
    assert_eq!(
        undo_after(&world, &[], &["q/a.md", "q/b.md", "q/new.md"], None),
        undone(&["p/a.md", "q/b.md", "p/new.md"], Vec::new(), &[], &[])
    );
}

#[test]
fn undo_tells_apart_folders_that_fold_alike() {
    let mut world = folder(&["p/a.md"], "p", "q");
    world.after.push(file("Q/b.md"));
    let change = world.change();
    assert_eq!(change.undo_path(&file("Q/new.md")), file("Q/new.md"));
    assert_eq!(change.undo_path(&file("q/new.md")), file("p/new.md"));
}

fn broken_by_undo_that_flips_visibility_in_place(
    present: &[&str],
    visible: &[&str],
    visible_next: &[&str],
    text: &str,
) -> Vec<FilePath> {
    let world = renames(present, &[("switch", "switched")]);
    let change = world.change();
    let notes = [note("n.md", text), note("m.md", "[n](n.md)")];
    let renamed = rewrite_vault(&link_spans, &change, &notes);
    let back = undo_moves(&change, &on_disk(&world.after)).expect("nothing is in the way");
    let seen = FileSet::new(INSENSITIVE, files(visible));
    let next = FileSet::new(INSENSITIVE, files(visible_next));
    let affected = notes_affected_by_undo(&back, &renamed, &seen, &next);
    let chosen: Vec<Note> = notes
        .iter()
        .filter(|note| {
            let keys = link_spans(&note.text).into_iter().filter_map(|span| {
                let raw = &note.text.as_bytes()[span.start..span.end];
                link_key(INSENSITIVE, &note.path, raw)
            });
            affected.include(&note.path, note.index, keys)
        })
        .cloned()
        .collect();
    assert!(!chosen.contains(&notes[1]));
    undo_texts(&link_spans, &back, &renamed, &seen, &next, &chosen).broken
}

#[test]
fn undo_that_hides_an_unmoved_file_reports_links_to_it() {
    assert_eq!(
        broken_by_undo_that_flips_visibility_in_place(
            &["switch", "draft.md", "n.md", "m.md"],
            &["draft.md", "n.md", "m.md"],
            &["n.md", "m.md"],
            "[d](<draft.md>)"
        ),
        files(&["n.md"])
    );
}

#[test]
fn undo_that_reveals_an_unmoved_file_reports_links_it_takes_over() {
    let both = ["switch", "strasse.md", "stra\u{df}e.md", "n.md", "m.md"];
    assert_eq!(
        broken_by_undo_that_flips_visibility_in_place(
            &both,
            &["stra\u{df}e.md", "n.md", "m.md"],
            &["strasse.md", "stra\u{df}e.md", "n.md", "m.md"],
            "[s](STRASSE.md)"
        ),
        files(&["n.md"])
    );
}

#[test]
fn undo_looks_at_files_and_symlinks_but_not_at_folders() {
    let world = renames(&["d/a.md", "d/b.md"], &[("d/a.md", "d/c.md")]);
    let change = world.change();
    let entries = |more: &[(&str, Kind)]| {
        let there = [
            ("d", Kind::Dir),
            ("d/c.md", Kind::File),
            ("d/b.md", Kind::File),
            ("d/c.md", Kind::File),
        ];
        let all = there.iter().chain(more);
        FilesOnDisk::from_all_entries(all.map(|(path, kind)| (file(path), *kind)))
    };
    let back = undo_moves(&change, &entries(&[])).expect("nothing is in the way");
    assert_eq!(back.moves(), [mv("d/c.md", "d/a.md")]);
    for kind in [Kind::File, Kind::Symlink] {
        assert!(undo_moves(&change, &entries(&[("d/A.md", kind)])).is_none());
    }
}

#[test]
fn undo_reports_a_moved_note_under_its_old_path() {
    let world = renames(&["p/n.md", "p/a.md"], &[("p/n.md", "n.md")]);
    let later = note("n.md", "[a](<p/a.md>) more");
    assert_eq!(
        undo_after(
            &world,
            &[note("p/n.md", "[a](<a.md>)")],
            &["n.md", "p/a.md"],
            Some(vec![later.clone()])
        ),
        undone(
            &["p/n.md", "p/a.md"],
            vec![note("p/n.md", &later.text)],
            &[("p/n.md", Skip::ContentChanged)],
            &["p/n.md"]
        )
    );
}

#[test]
fn undo_judges_links_by_the_files_visible_after_it() {
    let drafts = files(&["p/n.md", "p/drafts/d.md"]);
    let mut world = World::folder(INSENSITIVE, &drafts, "p", "q");
    world.before = files(&["p/n.md"]);
    assert_eq!(world.after, files(&["q/n.md", "q/drafts/d.md"]));
    let later = "hi [d](<drafts/d.md>)";
    assert_eq!(
        undo_seeing(
            &world,
            &[note("p/n.md", "hi")],
            &world.after,
            &world.after,
            &world.before,
            Some(vec![note("q/n.md", later)])
        ),
        undone(
            &["p/n.md", "p/drafts/d.md"],
            vec![note("p/n.md", later)],
            &[],
            &["p/n.md"]
        )
    );

    let mut world = renames(
        &["a.md", "b.md", "n.md"],
        &[("a.md", ".archive/a.md"), ("b.md", "a.md")],
    );
    world.after = files(&["a.md", "n.md"]);
    let notes = [note("n.md", "[a](<a.md>)")];
    assert_eq!(
        renamed(&world, &notes).strays,
        [stray("n.md", "a.md", Some("a.md"))]
    );
    assert_eq!(
        undo_seeing(
            &world,
            &notes,
            &files(&[".archive/a.md", "a.md", "n.md"]),
            &world.after,
            &world.before,
            None
        ),
        undone(&["a.md", "b.md", "n.md"], notes.to_vec(), &[], &[])
    );
}

#[test]
fn a_note_that_passes_through_a_hidden_folder_is_untouched() {
    let mut hides = renames(
        &["p/s/n.md", "p/r.md", "r.md"],
        &[("p/s/n.md", ".archive/n.md")],
    );
    hides.after = files(&["p/r.md", "r.md"]);
    let text = "[r](<../r.md>)";
    let on_disk = files(&[".archive/n.md", "p/r.md", "r.md"]);
    assert_eq!(
        undo_seeing(
            &hides,
            &[note("p/s/n.md", text)],
            &on_disk,
            &hides.after,
            &hides.before,
            None
        ),
        undone(
            &["p/s/n.md", "p/r.md", "r.md"],
            vec![note("p/s/n.md", text)],
            &[],
            &[]
        )
    );
    assert_eq!(
        renamed(&hides, &[note("p/s/n.md", text)]),
        Renamed::default()
    );
    let reveals = hides.reversed();
    let hidden = [note(".archive/n.md", text)];
    assert_eq!(
        renamed(&reveals, &hidden),
        Renamed {
            strays: vec![stray("p/s/n.md", "../r.md", Some("r.md"))],
            ..Renamed::default()
        }
    );
    assert_eq!(
        undo_seeing(
            &reveals,
            &hidden,
            &reveals.after,
            &reveals.after,
            &reveals.before,
            None
        ),
        undone(
            &[".archive/n.md", "p/r.md", "r.md"],
            hidden.to_vec(),
            &[],
            &[]
        )
    );
}

#[test]
fn undo_is_refused_when_the_old_path_is_taken() {
    let world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    let notes = [note("n.md", "[a](<a.md>)")];
    assert_eq!(
        undo_after(&world, &notes, &["b.md", "n.md", "A.md"], None),
        None
    );
    let up = renames(&["x/a.md"], &[("x/a.md", "a.md")]);
    assert_eq!(undo_after(&up, &[], &["a.md", "x"], None), None);
    assert_eq!(undo_after(&up, &[], &["x", "a.md"], None), None);
    assert!(undo_after(&up, &[], &["a.md", "xx"], None).is_some());
    let down = renames(&["x"], &[("x", "y")]);
    assert_eq!(undo_after(&down, &[], &["y", "x/new.md"], None), None);
}

#[test]
fn undo_is_refused_when_a_hidden_file_shares_a_key() {
    let mut world = renames(
        &["strasse.md", "stra\u{df}e.md"],
        &[("strasse.md", ".archive/strasse.md")],
    );
    let on_disk = world.after.clone();
    let undo = |world: &World| undo_seeing(world, &[], &on_disk, &world.after, &world.before, None);
    assert_eq!(
        undo(&world),
        undone(&["strasse.md", "stra\u{df}e.md"], Vec::new(), &[], &[])
    );
    world.after = files(&["stra\u{df}e.md"]);
    assert_eq!(undo(&world), None);
}

#[test]
fn a_fragment_taken_into_angle_brackets_is_closed() {
    let world = renames(&["a.md", "n.md"], &[("a.md", "b.md")]);
    assert_eq!(
        rewritten(&world, "n.md", "[a](a.md#x>y)"),
        "[a](<b.md#x\\>y>)"
    );
    assert_eq!(
        rewritten(&world, "n.md", "[a](<a.md#x\ty>)"),
        "[a](<b.md#x\ty>)"
    );
    let controls: String = "a.md#x"
        .chars()
        .chain('\0'..' ')
        .chain(['\u{7f}', 'y'])
        .collect();
    for (raw, new) in [
        ("a.md#<\\<>\\>", "b.md#\\<\\<\\>\\>"),
        ("a.md#h\\", "b.md#h\\\\"),
        ("a.md#h\\\\", "b.md#h\\\\"),
        ("a.md\\#h\\i", "b.md\\#h\\i"),
        (&controls, &controls.replace("a.md", "b.md")),
    ] {
        let dest = Dest {
            angle: false,
            raw: raw.as_bytes().to_vec(),
        };
        assert_eq!(
            rewrite_dest(&world.change(), &file("n.md"), &dest),
            Dest {
                angle: true,
                raw: new.as_bytes().to_vec()
            },
            "{raw}"
        );
    }
}

#[test]
fn backlinks_come_from_notes_and_lead_to_notes() {
    let present = FileSet::new(INSENSITIVE, files(&["a.md", "p/n.md", "pic.png"]));
    let notes = [
        note("a.md", "[me](A.md) ![p](pic.png)"),
        note(
            "p/n.md",
            "[x](x.md) [a](<../a.md>) [p](../pic.png) [a](../a%2Emd#h)",
        ),
    ];
    let to = |path: &str| backlinks(&link_spans, &present, &notes, &file(path));
    assert_eq!(
        to("a.md"),
        [(file("a.md"), 0), (file("p/n.md"), 1), (file("p/n.md"), 3)]
    );
    assert_eq!(to("p/n.md"), []);
    assert_eq!(to("pic.png"), []);
    assert_eq!(to("A.md"), []);
}

#[test]
fn paths_that_no_file_can_have_are_refused() {
    for path in ["", "/a", "a/", "a//b", ".", "..", "a/./b", "../a", "a/.."] {
        assert!(FilePath::new(path).is_err(), "{path}");
    }
    for path in ["a", "...", ".a", "a/b c/.d", "a\\b"] {
        assert_eq!(file(path).as_str(), path);
    }
}
