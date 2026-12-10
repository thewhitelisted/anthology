use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use anthology_vault::links::{
    AffectedNotes, Change, Dest, FilePath, FileSet, IndexState, Move, Note, Outcome, Renamed,
    Volume, backlinks, link_key, link_spans, locate, notes_affected_by_rename,
    notes_affected_by_undo, plan, rewrite_dest, rewrite_vault, target_for, target_naming,
    undo_moves, undo_texts,
};
use anthology_vault::registry::overlap::path_key;
use anthology_vault::registry::system::{SystemVolume, Volume as _};
use proptest::prelude::*;

use super::cases::{
    Rng, Size, exhaustive, random_notes, random_path, random_text, random_world, strings,
    with_invalid_bytes,
};
use super::fixed_seed;
use super::session::{
    INSENSITIVE, SENSITIVE, Session, Undo, UndoneVault, World, file, files, mv, note, on_disk,
    renamed_notes, undo,
};

const RECORDED: [(&str, &str); 9] = [
    ("backlinks", "a24fc86842648a87"),
    ("dest", "de33d5297c52ba1a"),
    ("folder", "adb9f11957eed57c"),
    ("locate", "aa7801bb9923387e"),
    ("paths", "9deb6f3067c0008e"),
    ("resolve", "3027da544d8a94bd"),
    ("undo", "4a3d472eb4234cf0"),
    ("vault", "e3c306042a7485a2"),
    ("write", "b494e75a339668f8"),
];

pub fn assert_answers_are_the_recorded_ones(answers: &[(&str, &str)]) {
    let mut digests: BTreeMap<&str, blake3::Hasher> = BTreeMap::new();
    for (input, answer) in answers {
        let question = input.split(' ').next().unwrap_or_default();
        let digest = digests.entry(question).or_default();
        digest.update(input.as_bytes());
        digest.update(b"\n");
        digest.update(answer.as_bytes());
        digest.update(b"\n");
    }
    let found: Vec<(&str, String)> = digests
        .into_iter()
        .filter(|(question, _)| !matches!(*question, "change" | "name" | "spans"))
        .map(|(question, digest)| (question, digest.finalize().to_hex()[..16].to_owned()))
        .collect();
    let recorded: Vec<(&str, String)> = RECORDED
        .iter()
        .map(|(question, digest)| (*question, (*digest).to_owned()))
        .collect();
    assert_eq!(
        found, recorded,
        "the answers to all small cases differ from those of the Lean model; run \
         lean_links_model_matches_rust with --ignored to see which"
    );
}

#[test]
fn small_cases_have_the_answers_recorded_from_the_lean_model() {
    let mut session = Session::new();
    exhaustive(&mut session, Size::Small);
    let answers: Vec<(&str, &str)> = session
        .lines
        .iter()
        .map(|(input, rust)| (input.as_str(), rust.as_str()))
        .collect();
    assert_answers_are_the_recorded_ones(&answers);
}

fn shuffle<T>(rng: &mut Rng, items: &mut [T]) {
    for at in (1..items.len()).rev() {
        items.swap(at, rng.below(at + 1));
    }
}

fn naive_pick(volume: Volume, present: &[FilePath], wanted: &str) -> Option<FilePath> {
    let key = |path: &str| path_key(path, volume.case_sensitive);
    let exact = present.iter().find(|path| path.as_str() == wanted);
    exact
        .or_else(|| {
            present
                .iter()
                .filter(|path| key(path.as_str()) == key(wanted))
                .min_by_key(|path| path.as_str().split('/').collect::<Vec<_>>())
        })
        .cloned()
}

fn under(volume: Volume, folder: &FilePath, path: &FilePath) -> bool {
    let key = |path: &FilePath| -> Vec<String> {
        path.as_str()
            .split('/')
            .map(|name| path_key(name, volume.case_sensitive))
            .collect()
    };
    key(path).starts_with(&key(folder))
}

fn links_of(note: &Note) -> Vec<Dest> {
    let mut spans = link_spans(&note.text);
    spans.sort();
    spans
        .iter()
        .map(|span| Dest {
            angle: span.angle,
            raw: note.text.as_bytes()[span.start..span.end].to_vec(),
        })
        .collect()
}

fn chosen(affected: &AffectedNotes, volume: Volume, notes: &[Note]) -> Vec<Note> {
    let stored_keys = |note: &Note| -> Vec<String> {
        if note.index != IndexState::Current {
            return Vec::new();
        }
        links_of(note)
            .iter()
            .filter_map(|dest| link_key(volume, &note.path, &dest.raw))
            .collect()
    };
    let asked_for = |note: &Note| {
        note.index == IndexState::Outdated
            || affected.moved_or_edited().contains(&note.path)
            || stored_keys(note)
                .iter()
                .any(|key| affected.link_keys().contains(key))
    };
    for note in notes {
        let included = affected.include(&note.path, note.index, stored_keys(note));
        assert_eq!(included, asked_for(note), "{note:?}");
    }
    notes
        .iter()
        .filter(|note| asked_for(note))
        .cloned()
        .collect()
}

fn vary(rng: &mut Rng, visible: &mut Vec<FilePath>, known: &[FilePath]) {
    visible.retain(|_| !rng.chance(12));
    for _ in 0..rng.below(4) {
        visible.push(match rng.below(3) {
            0 => random_path(rng),
            1 => file(&rng.pick(known).as_str().to_uppercase()),
            _ => rng.pick(known).clone(),
        });
    }
    shuffle(rng, visible);
}

fn moves_to_distinct_paths(rng: &mut Rng) -> (Vec<FilePath>, World) {
    loop {
        let (present, world) = random_world(rng);
        let arrivals: BTreeSet<&FilePath> = world.moves.iter().map(|m| &m.new).collect();
        if arrivals.len() == world.moves.len() {
            return (present, world);
        }
    }
}

struct Clean {
    present: Vec<FilePath>,
    world: World,
    notes: Vec<Note>,
}

fn clean_rename(rng: &mut Rng) -> Clean {
    loop {
        let (present, world) = random_world(rng);
        let keys: BTreeSet<String> = present
            .iter()
            .map(|path| world.volume.key(path.as_str()))
            .collect();
        let full = World::renames(
            world.volume,
            &present,
            world.moves.clone(),
            world.folders.clone(),
        );
        let distinct = |moves: &[Move], of: fn(&Move) -> &FilePath| {
            let set: BTreeSet<&FilePath> = moves.iter().map(of).collect();
            set.len() == moves.len()
        };
        let change = full.change();
        let settled =
            |path: &&FilePath| change.follow(path).as_ref() == Some(path) && present.contains(path);
        let after_keys: BTreeSet<String> = full
            .after
            .iter()
            .map(|path| world.volume.key(path.as_str()))
            .collect();
        let fresh = world.folders.iter().all(|folder| {
            present
                .iter()
                .filter(settled)
                .all(|path| !under(world.volume, &folder.new, path))
        });
        let nested = full.after.iter().chain(&present).any(|a| {
            full.after
                .iter()
                .chain(&present)
                .any(|b| a != b && under(world.volume, a, b) && !under(world.volume, b, a))
        });
        if keys.len() == present.len()
            && after_keys.len() == present.len()
            && distinct(&world.moves, |m| &m.old)
            && distinct(&world.moves, |m| &m.new)
            && distinct(&world.folders, |m| &m.old)
            && distinct(&world.folders, |m| &m.new)
            && fresh
            && !nested
        {
            let notes = random_notes(rng, &present, &world);
            return Clean {
                present,
                world,
                notes,
            };
        }
    }
}

fn on_disk_after(change: &Change, present: &[FilePath]) -> Vec<FilePath> {
    present.iter().map(|path| change.new_path(path)).collect()
}

#[test]
fn volume_keys_are_the_ones_the_rest_of_anthology_uses() {
    let names: Vec<char> = ('\0'..'\u{250}')
        .chain('\u{300}'..'\u{500}')
        .chain('\u{1e00}'..'\u{2200}')
        .chain('\u{fb00}'..'\u{fb07}')
        .filter(|c| *c != '/')
        .collect();
    for volume in [INSENSITIVE, SENSITIVE] {
        for pair in names.windows(2) {
            let (a, b) = (format!("{}{}", pair[0], pair[1]), format!("x{}", pair[1]));
            let whole = format!("{a}/{b}/Az");
            let key = volume.key(&whole);
            assert_eq!(key, path_key(&whole, volume.case_sensitive));
            assert_eq!(
                key,
                [a, b, "Az".to_owned()]
                    .map(|name| volume.key(&name))
                    .join("/")
            );
            assert_eq!(key.matches('/').count(), 2);
        }
    }
}

#[test]
fn volume_keys_agree_with_the_disk() {
    let dir = tempfile::tempdir().expect("a temp dir can be created");
    let volume = Volume {
        case_sensitive: SystemVolume
            .is_case_sensitive(dir.path())
            .expect("the volume answers"),
    };
    for (k, (a, b)) in [
        ("strasse", "stra\u{df}e"),
        ("SS", "\u{1e9e}"),
        ("\u{e9}", "e\u{301}"),
        ("\u{c9}", "e\u{301}"),
        ("A", "a"),
        ("\u{fb01}", "fi"),
        ("\u{131}", "I"),
        ("\u{3a3}", "\u{3c2}"),
        ("K", "\u{212a}"),
        ("a", "b"),
    ]
    .into_iter()
    .enumerate()
    {
        let folder = dir.path().join(k.to_string());
        std::fs::create_dir(&folder).expect("a folder can be created");
        std::fs::write(folder.join(a), "").expect("a file can be created");
        assert_eq!(
            folder.join(b).exists(),
            volume.key(a) == volume.key(b),
            "{a:?} {b:?}"
        );
    }
}

#[test]
fn every_way_to_write_a_name_reaches_it() {
    let plain = |b: u8| vec![b];
    let escaped = |b: u8| vec![b'\\', b];
    let upper = |b: u8| format!("%{b:02X}").into_bytes();
    let lower = |b: u8| format!("%{b:02x}").into_bytes();
    let forms: [&dyn Fn(u8) -> Vec<u8>; 4] = [&plain, &escaped, &upper, &lower];
    let mut tried = 0;
    for b in (1..=127_u8).filter(|b| *b != b'/') {
        let name = format!("{}z", char::from(b));
        for (k, form) in forms.iter().enumerate() {
            let allowed = match k {
                0 => !matches!(b, b'#' | b'\\' | b'%'),
                1 => b.is_ascii_punctuation() && b != b'#',
                _ => true,
            };
            if !allowed || name == "." {
                continue;
            }
            let raw = [b"./".to_vec(), form(b), b"z#f".to_vec()].concat();
            let place = locate(&file("p/n.md"), &raw).expect("this names a file");
            assert_eq!(
                (place.levels_above_vault(), place.path()),
                (0, format!("p/{name}").as_bytes()),
                "{raw:?}"
            );
            tried += 1;
        }
    }
    assert!(tried > 300, "{tried}");
}

proptest! {
    #![proptest_config(fixed_seed::cases(1024))]

    #[test]
    fn resolving_finds_what_a_search_through_all_files_finds(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let mut present: Vec<FilePath> = (0..rng.below(9)).map(|_| random_path(rng)).collect();
        for volume in [INSENSITIVE, SENSITIVE] {
            let set = FileSet::new(volume, present.iter().cloned());
            shuffle(rng, &mut present);
            let shuffled = FileSet::new(volume, present.iter().cloned());
            let mut asked = present.clone();
            asked.extend((0..8).map(|_| random_path(rng)));
            for wanted in asked {
                let src = random_path(rng);
                let raw = target_for(&src, &wanted);
                for raw in [raw.clone(), raw.to_uppercase(), raw.to_lowercase()] {
                    let place = locate(&src, raw.as_bytes()).expect("a written target");
                    let wanted = str::from_utf8(place.path()).expect("a UTF-8 path");
                    let found = set.resolve(&src, raw.as_bytes());
                    prop_assert_eq!(&found, &naive_pick(volume, &present, wanted));
                    prop_assert_eq!(&found, &shuffled.resolve(&src, raw.as_bytes()));
                    prop_assert_eq!(
                        link_key(volume, &src, raw.as_bytes()),
                        Some(volume.key(wanted))
                    );
                    let invalid = with_invalid_bytes(&raw);
                    if invalid != raw {
                        prop_assert_eq!(set.resolve(&src, invalid.as_bytes()), None);
                        prop_assert_eq!(link_key(volume, &src, invalid.as_bytes()), None);
                    }
                }
            }
        }
    }

    #[test]
    fn a_written_target_reaches_its_file_through_the_parser(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (src, dst) = (random_path(rng), random_path(rng));
        let target = target_for(&src, &dst);
        let text = format!("- a [l](<{target}#h>) ![i](<{target}>)");
        let note = note(src.as_str(), &text);
        let links = links_of(&note);
        prop_assert_eq!(links.len(), 2, "{}", text);
        for volume in [INSENSITIVE, SENSITIVE] {
            let crowd = files(&["a.md", "A.md", "strasse.md", "p/a.md"]);
            let set = FileSet::new(volume, crowd.into_iter().chain([dst.clone()]));
            for link in &links {
                prop_assert_eq!(set.resolve(&src, &link.raw), Some(dst.clone()));
            }
        }
    }

    #[test]
    fn links_still_reach_their_files_after_a_rename(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (present, world) = random_world(rng);
        let change = world.change();
        for note in random_notes(rng, &present, &world) {
            let text = match plan(&link_spans, &change, &note) {
                Outcome::Rewritten(text) => text,
                Outcome::Unchanged => note.text.clone(),
                Outcome::Skipped(_) => continue,
            };
            if !change.before().contains(&note.path)
                || note.index == IndexState::NotIndexed
                || change.follow(&note.path).is_none()
            {
                prop_assert_eq!(&text, &note.text);
                continue;
            }
            let moved = Note { path: change.new_path(&note.path), text, ..note.clone() };
            let (old, new) = (links_of(&note), links_of(&moved));
            prop_assert_eq!(old.len(), new.len());
            for (old, new) in old.iter().zip(&new) {
                let target = change.before().resolve(&note.path, &old.raw);
                let followed = target.as_ref().and_then(|target| change.follow(target));
                if let Some(followed) = followed {
                    prop_assert_eq!(
                        change.after().resolve(&moved.path, &new.raw),
                        Some(followed)
                    );
                } else if note.path == moved.path {
                    prop_assert_eq!(old, new);
                }
                if locate(&note.path, &old.raw).is_none() {
                    prop_assert_eq!(old, new);
                }
            }
        }
    }

    #[test]
    fn the_order_of_files_moves_and_notes_does_not_matter(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let Clean { world, notes, .. } = clean_rename(rng);
        let mut shuffled = world.clone();
        shuffle(rng, &mut shuffled.before);
        shuffle(rng, &mut shuffled.after);
        shuffle(rng, &mut shuffled.moves);
        shuffle(rng, &mut shuffled.folders);
        for note in &notes {
            prop_assert_eq!(
                plan(&link_spans, &world.change(), note),
                plan(&link_spans, &shuffled.change(), note)
            );
        }
        for path in world.before.iter().chain(&world.after) {
            prop_assert_eq!(world.change().undo_path(path), shuffled.change().undo_path(path));
        }
    }

    #[test]
    fn undo_at_once_restores_the_vault(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let Clean { present, world, notes } = clean_rename(rng);
        let change = world.change();
        let renamed = rewrite_vault(&link_spans, &change, &notes);
        let from = Undo {
            files: &on_disk_after(&change, &present),
            visible: &world.after,
            visible_next: &world.before,
            notes: &renamed_notes(&change, &renamed, &notes),
        };
        prop_assert_eq!(
            undo(&link_spans, &change, &renamed, &from),
            Some(UndoneVault {
                files: present.clone(),
                notes,
                skipped: Vec::new(),
                broken: Vec::new(),
            })
        );
    }

    #[test]
    fn a_reverse_rename_restores_canonical_notes(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let Clean { present, world, .. } = clean_rename(rng);
        let world = World::renames(world.volume, &present, world.moves, world.folders);
        for path in &present {
            let links: Vec<String> = (0..4)
                .map(|_| format!("[l](<{}>)", target_for(path, rng.pick(&present))))
                .collect();
            let was = note(path.as_str(), &links.join(" "));
            let go = |world: &World, note: &Note| {
                let change = world.change();
                let notes = std::slice::from_ref(note);
                let renamed = rewrite_vault(&link_spans, &change, notes);
                assert_eq!(renamed.skipped, []);
                renamed_notes(&change, &renamed, notes).remove(0)
            };
            prop_assert_eq!(go(&world.reversed(), &go(&world, &was)), was);
        }
    }

    #[test]
    fn the_chosen_notes_give_the_result_of_all_notes(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (present, mut world) = moves_to_distinct_paths(rng);
        let known: Vec<FilePath> = present.iter().chain(&world.after).cloned().collect();
        vary(rng, &mut world.before, &known);
        vary(rng, &mut world.after, &known);
        let change = world.change();
        let notes = random_notes(rng, &present, &world);
        let renamed = rewrite_vault(&link_spans, &change, &notes);
        let some = chosen(&notes_affected_by_rename(&change), world.volume, &notes);
        prop_assert_eq!(&rewrite_vault(&link_spans, &change, &some), &renamed);

        let mut later = renamed_notes(&change, &renamed, &notes);
        for note in &mut later {
            if rng.chance(20) {
                note.text = random_text(rng, &note.path, &known);
                note.index = *rng.pick(&[IndexState::Outdated, IndexState::Current]);
            }
            note.online_only ^= rng.chance(10);
        }
        later.retain(|_| !rng.chance(10));
        for path in (0..rng.below(3)).map(|_| random_path(rng)).collect::<Vec<_>>() {
            if !later.iter().any(|note| note.path == path) {
                later.push(note(path.as_str(), &random_text(rng, &path, &known)));
            }
        }
        let files: Vec<FilePath> = later.iter().map(|note| note.path.clone()).collect();
        let Some(back) = undo_moves(&change, &on_disk(&files)) else {
            return Ok(());
        };
        let mut visible = files.clone();
        let mut visible_next = files.iter().map(|path| change.undo_path(path)).collect();
        vary(rng, &mut visible, &known);
        vary(rng, &mut visible_next, &known);
        let seen = FileSet::new(world.volume, visible);
        let next = FileSet::new(world.volume, visible_next);
        let affected = notes_affected_by_undo(&back, &renamed, &seen, &next);
        let some = chosen(&affected, world.volume, &later);
        let undone =
            |notes: &[Note]| undo_texts(&link_spans, &back, &renamed, &seen, &next, notes);
        prop_assert_eq!(undone(&some), undone(&later));
    }

    #[test]
    fn undo_is_refused_exactly_when_a_path_is_taken(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (present, world) = random_world(rng);
        let change = world.change();
        let mut present_now = on_disk_after(&change, &present);
        for _ in 0..rng.below(4) {
            present_now.push(if rng.chance(50) {
                file(&rng.pick(&present).as_str().to_uppercase())
            } else {
                random_path(rng)
            });
        }
        let was_at = |path: &FilePath| {
            let undone = change.undo_path(path);
            world.before.contains(&undone) && change.follow(&undone).as_ref() == Some(path)
        };
        let taken = present_now.iter().any(|p| {
            present_now.iter().any(|q| {
                let (up, uq) = (change.undo_path(p), change.undo_path(q));
                p != q
                    && (up != *p || uq != *q)
                    && !(was_at(p) && was_at(q))
                    && under(world.volume, &up, &uq)
            })
        });
        prop_assert_eq!(undo_moves(&change, &on_disk(&present_now)).is_none(), taken);
    }

    #[test]
    fn backlinks_are_the_links_that_resolve_to_the_note(seed in 1..u64::MAX) {
        let rng = &mut Rng(seed);
        let (present, world) = random_world(rng);
        let notes = random_notes(rng, &present, &world);
        let set = FileSet::new(world.volume, present.iter().cloned());
        for target in &present {
            let expected: Vec<(FilePath, usize)> = notes
                .iter()
                .filter(|_| notes.iter().any(|note| note.path == *target))
                .flat_map(|note| {
                    let links = links_of(note).into_iter().enumerate();
                    let hits = links
                        .filter(|(_, l)| set.resolve(&note.path, &l.raw).as_ref() == Some(target));
                    hits.map(|(index, _)| (note.path.clone(), index)).collect::<Vec<_>>()
                })
                .collect();
            prop_assert_eq!(backlinks(&link_spans, &set, &notes, target), expected);
        }
    }
}

#[test]
fn an_edited_destination_is_canonical_and_reads_back() {
    let world = World::renames(
        INSENSITIVE,
        &files(&["p/a.md", "p/n.md", "a.md"]),
        vec![mv("p/n.md", "www.q/n.md"), mv("p/a.md", "www.q/www.a")],
        Vec::new(),
    );
    let change = world.change();
    let src = file("p/n.md");
    let mut edited = 0;
    for raw in strings(b"a.md/#\\<>% ", 5) {
        for angle in [false, true] {
            let text = if angle {
                format!("[l](<{}>)", String::from_utf8_lossy(&raw))
            } else {
                format!("[l]({})", String::from_utf8_lossy(&raw))
            };
            let dest = Dest {
                angle,
                raw: raw.clone(),
            };
            if raw.len() > 3 && raw[0] != b'a' || links_of(&note("p/n.md", &text)) != [dest.clone()]
            {
                continue;
            }
            let new = rewrite_dest(&change, &src, &dest);
            if new == dest {
                continue;
            }
            let shown = str::from_utf8(&new.raw).expect("valid text stays valid");
            edited += 1;
            let moved = change.new_path(&src);
            let text = format!("[l](<{shown}>)");
            assert_eq!(links_of(&note(moved.as_str(), &text)), vec![new.clone()]);
            let place = locate(&moved, &new.raw).expect("an edited link names a file");
            let written = target_naming(&moved, &place);
            let fragment = shown.strip_prefix(&written).expect("canonical");
            assert!(
                fragment.is_empty() || fragment.starts_with('#') || fragment.starts_with("\\#")
            );
        }
    }
    assert!(edited > 1000, "{edited}");
}

#[test]
#[should_panic(expected = "a rename stays on one volume")]
fn a_change_across_volumes_is_refused() {
    let set = |volume| Arc::new(FileSet::new(volume, files(&["a.md"])));
    Change::new(set(INSENSITIVE), set(SENSITIVE), &[], &[]);
}

#[test]
fn undo_refuses_visible_files_of_another_volume() {
    let world = World::renames(INSENSITIVE, &files(&["a.md"]), Vec::new(), Vec::new());
    let change = world.change();
    let back = undo_moves(&change, &on_disk(&world.after)).expect("nothing is in the way");
    let renamed = Renamed::default();
    let set = |volume| FileSet::new(volume, files(&["a.md"]));
    let refused = |seen: Volume, next: Volume| {
        let (seen, next) = (set(seen), set(next));
        let choosing = catch_unwind(AssertUnwindSafe(|| {
            notes_affected_by_undo(&back, &renamed, &seen, &next)
        }));
        let undoing = catch_unwind(AssertUnwindSafe(|| {
            undo_texts(&link_spans, &back, &renamed, &seen, &next, &[])
        }));
        (choosing.is_err(), undoing.is_err())
    };
    assert_eq!(refused(INSENSITIVE, INSENSITIVE), (false, false));
    assert_eq!(refused(SENSITIVE, INSENSITIVE), (true, true));
    assert_eq!(refused(INSENSITIVE, SENSITIVE), (true, true));
}
