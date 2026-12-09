use anthology_vault::links::{
    Dest, FilePath, IndexState, LinkSpan, Note, Outcome, Skip, Volume, folder_moves, link_spans,
    locate, target_for,
};

use super::session::{INSENSITIVE, SENSITIVE, Session, Undo, World, file, files, mv, note};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Small,
    Large,
}

pub fn strings<T: Copy>(alphabet: &[T], longest: usize) -> Vec<Vec<T>> {
    let mut all = vec![Vec::new()];
    let mut start = 0;
    for _ in 0..longest {
        let end = all.len();
        for at in start..end {
            for &symbol in alphabet {
                let mut longer = all[at].clone();
                longer.push(symbol);
                all.push(longer);
            }
        }
        start = end;
    }
    all
}

const BYTES: &[u8] = b"a./\\#%2FE:w";

const TOKENS: &[&[u8]] = &[
    b"a.md",
    b"A.MD",
    b"../",
    b"p",
    b"/",
    b".",
    b"..",
    b"%2E",
    b"%2f",
    b"%2",
    b"\\",
    b"\\.",
    b"\\/",
    b"#",
    b"\\#",
    b"%23",
    b"www.",
    b"WwW.",
    b"a+1-b.c:",
    b"1a:",
    b"\xC3\xA9",
    b"%C3%A9",
    b"e%CC%81",
    b"%FF",
    b"%C3",
    b"%a9",
    b"<",
    b"\\>",
    b" ",
];

const UTF8_EDGES: &[u8] = &[
    b'a', b'%', 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xED, 0xEF,
    0xF0, 0xF3, 0xF4, 0xF5, 0xFF,
];

const FEW_UTF8_EDGES: &[u8] = &[b'a', 0x80, 0x90, 0xA0, 0xC3, 0xE0, 0xED, 0xF0, 0xF4];

fn percent_encoded(name: &[u8]) -> Vec<u8> {
    name.iter()
        .flat_map(|b| format!("%{b:02X}").into_bytes())
        .collect()
}

fn sources() -> Vec<FilePath> {
    files(&["n.md", "p/n.md", "p/q/n.md"])
}

fn destinations(s: &mut Session, size: Size) {
    let longest = if size == Size::Large { 5 } else { 4 };
    for raw in strings(BYTES, longest) {
        s.locate(&file("p/n.md"), &raw);
    }
    for raw in strings(BYTES, 3) {
        s.locate(&file("n.md"), &raw);
        s.locate(&file("p/q/n.md"), &raw);
    }
    let present = files(&[
        "a.md",
        "p/a.md",
        "p/A.md",
        "é.md",
        "p/e\u{301}",
        "p/q/n.md",
        "p/n.md",
        "p/\u{fffd}",
    ]);
    let moves = vec![
        mv("p/n.md", "q/r/n.md"),
        mv("a.md", "p/www.a"),
        mv("p/a.md", "é/x>y.md"),
    ];
    let tokens = |longest| -> Vec<Vec<u8>> {
        strings(TOKENS, longest)
            .iter()
            .map(|tokens| tokens.concat())
            .collect()
    };
    for volume in [INSENSITIVE, SENSITIVE] {
        s.change(&World::renames(
            volume,
            &present,
            moves.clone(),
            vec![mv("p", "q")],
        ));
        for raw in strings(BYTES, longest - 1) {
            for angle in [false, true] {
                let raw = raw.clone();
                s.dest(&file("p/n.md"), &Dest { angle, raw });
            }
        }
        for start in ["", "./", "../p/", ".././P/"] {
            for name in ["a.mD", "a.Md", "a.MD", "A.md", "A.mD", "A.Md", "A.MD"] {
                s.resolve(&file("p/n.md"), format!("{start}{name}").as_bytes());
            }
        }
        for raw in tokens(if size == Size::Large { 3 } else { 2 }) {
            for src in &sources() {
                s.locate(src, &raw);
                s.resolve(src, &raw);
                for angle in [false, true] {
                    let raw = raw.clone();
                    s.dest(src, &Dest { angle, raw });
                }
            }
        }
    }
}

const NAMES: &[&str] = &[
    "a.md",
    "www.a.md",
    "WWW.b",
    "wwwa",
    "p",
    "é.md",
    "a b",
    "#$%:<>\\`",
    "&*()[]'\"~|",
    "\u{0}\u{1f}\u{7f}",
    "100% 2F",
];

fn written_targets(s: &mut Session) {
    let folders = ["", "p/", "q/", "p/q/", "www.f/", "p/p/"];
    let paths: Vec<FilePath> = folders
        .iter()
        .flat_map(|folder| {
            NAMES
                .iter()
                .map(move |name| file(&format!("{folder}{name}")))
        })
        .collect();
    for folder in folders {
        let src = file(&format!("{folder}n.md"));
        for path in &paths {
            s.write(&src, &path.into());
            let outside = format!("../../{}", target_for(&file("n.md"), path));
            let place = locate(&file("n.md"), outside.as_bytes()).expect("a relative path");
            s.write(&src, &place);
        }
    }
}

fn names_with_invalid_bytes(s: &mut Session, size: Size) {
    let (longest, longest_of_few) = if size == Size::Large { (4, 6) } else { (3, 4) };
    let mut names = strings(UTF8_EDGES, longest);
    names.extend(strings(FEW_UTF8_EDGES, longest_of_few));
    if size == Size::Large {
        let bytes: Vec<u8> = (0..=u8::MAX).collect();
        names.extend(strings(&bytes, 2));
    }
    let src = file("p/n.md");
    for name in names {
        if let Some(place) = locate(&src, &percent_encoded(&name)) {
            s.write(&src, &place);
        }
    }
    let folders = vec![mv("p", "q"), mv("p/\u{fffd}", "r")];
    let moves = vec![
        mv("p/n.md", "q/r/n.md"),
        mv("p/\u{fffd}/\u{e9}.md", "r/\u{e9}.md"),
    ];
    let present = files(&[
        "p/n.md",
        "p/\u{e9}/a.md",
        "p/\u{fffd}\u{fffd}",
        "p/\u{fffd}/\u{e9}.md",
    ]);
    s.change(&World::renames(INSENSITIVE, &present, moves, folders));
    let names = strings(UTF8_EDGES, if size == Size::Large { 3 } else { 2 });
    for name in names.iter().map(|name| percent_encoded(name)) {
        for raw in [
            [&name[..], b"#", "\u{e9}".as_bytes()].concat(),
            [b"../p/", &name[..], b"/%C3%A9.md"].concat(),
            [b"../../", &name[..]].concat(),
        ] {
            for angle in [false, true] {
                let raw = raw.clone();
                s.dest(&src, &Dest { angle, raw });
            }
        }
    }
}

const UNIVERSE: &[&str] = &["a.md", "b.md", "p/a.md", "p/b.md", "P/a.md", "q/www.a"];

const ASKED: &[(bool, &str)] = &[
    (false, "a.md"),
    (false, "A.md#h"),
    (true, "./a.md"),
    (false, "../a.md"),
    (true, "p/a.md"),
    (true, "../p/x.md"),
    (true, "../../p/a.md"),
    (true, "../p"),
    (false, "q/x.md"),
    (true, "x.md#i\\>j"),
];

fn subsets(universe: &[&str], smallest: usize, largest: usize) -> Vec<Vec<FilePath>> {
    (0..1_u32 << universe.len())
        .filter(|set| (smallest..=largest).contains(&(set.count_ones() as usize)))
        .map(|set| {
            (0..universe.len())
                .filter(|k| set >> k & 1 == 1)
                .map(|k| file(universe[k]))
                .collect()
        })
        .collect()
}

fn all_renames(volume: Volume, present: &[FilePath]) -> Vec<World> {
    let indices: Vec<usize> = (0..UNIVERSE.len()).collect();
    strings(&indices, present.len())
        .into_iter()
        .filter(|map| map.len() == present.len())
        .map(|map| {
            let moves = present
                .iter()
                .zip(map)
                .filter(|(old, new)| old.as_str() != UNIVERSE[*new])
                .map(|(old, new)| mv(old.as_str(), UNIVERSE[new]))
                .collect();
            World::renames(volume, present, moves, Vec::new())
        })
        .collect()
}

fn ask_every_link(s: &mut Session, world: &World, universe: &[&str]) {
    s.change(world);
    for path in files(universe) {
        s.paths(&path);
    }
    for src in &world.before {
        for (angle, raw) in ASKED {
            s.dest(
                src,
                &Dest {
                    angle: *angle,
                    raw: raw.as_bytes().to_vec(),
                },
            );
        }
        for path in files(universe) {
            s.dest(
                src,
                &Dest {
                    angle: true,
                    raw: target_for(src, &path).into_bytes(),
                },
            );
        }
    }
}

fn with_visibility(world: &World) -> Vec<World> {
    let mut hidden_after = world.clone();
    hidden_after.after.remove(0);
    let mut hidden_before = world.clone();
    hidden_before.before.remove(0);
    let mut old_path_reused = world.clone();
    let vacated = world.moves.iter().map(|m| &m.old);
    let vacated = vacated.filter(|old| !world.after.contains(old)).take(1);
    old_path_reused.after.extend(vacated.cloned());
    vec![world.clone(), hidden_after, hidden_before, old_path_reused]
}

const LAYOUT: &[&str] = &["p/a.md", "p/q/b.md", "q/a.md", "a.md"];

const FOLDER_RENAMES: &[(&str, &str)] = &[
    ("p", "q"),
    ("p", "P"),
    ("p", "p/q"),
    ("p/q", "p"),
    ("p", "r/s"),
    ("p/q", "q"),
    ("q", "p"),
];

const NESTED_PATHS: &[&str] = &[
    "r/s/q/b.md",
    "P/x.md",
    "p/q/x.md",
    "r/x.md",
    "s/x.md",
    "p/t/x.md",
];

const NESTED_RENAMES: &[(&str, &str)] = &[("r", "s"), ("P", "r/s"), ("p/q", "p"), ("q", "p/t")];

fn nested_folder_rename(volume: Volume, present: &[FilePath], outer: &str, inner: &str) -> World {
    let (mut moves, mut folders) = folder_moves(present, &file("p/q"), &file(inner));
    let (outer_moves, outer_folders) = folder_moves(present, &file("p"), &file(outer));
    for (all, more) in [(&mut moves, outer_moves), (&mut folders, outer_folders)] {
        for m in more {
            if !all.iter().any(|known| known.old == m.old) {
                all.push(m);
            }
        }
    }
    World::renames(volume, present, moves, folders)
}

fn folder_worlds(volume: Volume) -> Vec<World> {
    let mut worlds = Vec::new();
    for present in subsets(LAYOUT, 1, 3) {
        for (outer, inner) in NESTED_RENAMES {
            worlds.push(nested_folder_rename(volume, &present, outer, inner));
        }
        for (old, new) in FOLDER_RENAMES {
            let alone = World::folder(volume, &present, old, new);
            worlds.push(alone.clone());
            for arrival in [format!("{new}/x.md"), format!("{old}/x.md")] {
                if present.contains(&file("a.md")) {
                    let mut moves = alone.moves.clone();
                    moves.push(mv("a.md", &arrival));
                    worlds.push(World::renames(
                        volume,
                        &present,
                        moves,
                        alone.folders.clone(),
                    ));
                }
            }
        }
    }
    worlds
}

fn tiny_vaults(s: &mut Session, size: Size) {
    for volume in [INSENSITIVE, SENSITIVE] {
        for present in subsets(UNIVERSE, 1, 2) {
            for world in all_renames(volume, &present) {
                for world in with_visibility(&world) {
                    ask_every_link(s, &world, UNIVERSE);
                }
            }
        }
        for world in folder_worlds(volume) {
            for world in with_visibility(&world) {
                ask_every_link(s, &world, &[LAYOUT, NESTED_PATHS].concat());
            }
        }
    }
    for present in subsets(&[LAYOUT, &["p/q/r/c.md", "pq/d.md"]].concat(), 0, 3) {
        for (old, new) in FOLDER_RENAMES {
            s.folder(&present, old, new);
        }
    }
    if size == Size::Large {
        for present in subsets(UNIVERSE, 3, 3) {
            for world in all_renames(INSENSITIVE, &present) {
                ask_every_link(s, &world, UNIVERSE);
            }
        }
    }
}

const TEXTS: &[&str] = &[
    "[a](<a.md>) [b](b.md)",
    "[a](p/a.md) ![b](<../p/b.md>) [x](<x.md>)",
    "[b](<b.md>) [b](<b.md>) <!X [a](a.md)",
    "[a](../a.md#h) [b](<p/b.md \"t\">)\n- [ ] [w](<q/www.a>)",
];

#[derive(Debug, Clone, Copy)]
enum Since {
    Nothing,
    Edited,
    LinkRepeated,
    Deleted,
    Evicted,
    LeftTheIndex,
    NoteCreated,
    OldPathTaken,
    FolderNameTaken,
    ReturnsHidden,
}

const SINCE: &[Since] = &[
    Since::Nothing,
    Since::Edited,
    Since::LinkRepeated,
    Since::Deleted,
    Since::Evicted,
    Since::LeftTheIndex,
    Since::NoteCreated,
    Since::OldPathTaken,
    Since::FolderNameTaken,
    Since::ReturnsHidden,
];

fn files_after(world: &World, present: &[FilePath]) -> Vec<FilePath> {
    let change = world.change();
    let mut on_disk: Vec<FilePath> = Vec::new();
    for path in present.iter().map(|path| change.new_path(path)) {
        if !on_disk.contains(&path) {
            on_disk.push(path);
        }
    }
    on_disk
}

fn one_per_path(notes: Vec<Note>) -> Vec<Note> {
    let mut kept: Vec<Note> = Vec::new();
    for note in notes {
        kept.retain(|other| other.path != note.path);
        kept.push(note);
    }
    kept
}

fn undo_since(s: &mut Session, world: &World, present: &[FilePath], notes: &[Note], since: Since) {
    let change = world.change();
    let mut notes = notes.to_vec();
    let mut on_disk = files_after(world, present);
    on_disk.extend(world.unmoved_arrivals(&on_disk));
    let mut visible = world.after.clone();
    let add = |path: &str, on_disk: &mut Vec<FilePath>, visible: &mut Vec<FilePath>| {
        if !on_disk.contains(&file(path)) {
            on_disk.push(file(path));
            visible.push(file(path));
        }
    };
    let first_old = world.moves.first().map(|m| m.old.as_str().to_owned());
    match since {
        Since::Nothing | Since::ReturnsHidden => {}
        Since::Edited => notes[0].text.push_str(" more"),
        Since::LinkRepeated => notes[0].text = format!("{0} {0}", notes[0].text),
        Since::Deleted => {
            let gone = notes.remove(0).path;
            on_disk.retain(|path| *path != gone);
            visible.retain(|path| *path != gone);
        }
        Since::Evicted => notes[0].online_only = true,
        Since::LeftTheIndex => notes[0].index = IndexState::NotIndexed,
        Since::NoteCreated => {
            for path in ["new.md", "q/new.md"] {
                add(path, &mut on_disk, &mut visible);
                let links: Vec<String> = world
                    .after
                    .iter()
                    .map(|to| format!("[x](<{}>)", target_for(&file(path), to)))
                    .collect();
                notes.push(note(path, &links.join(" ")));
            }
        }
        Since::OldPathTaken => {
            let taken = first_old.as_deref().unwrap_or("a.md").to_uppercase();
            add(&taken, &mut on_disk, &mut visible);
        }
        Since::FolderNameTaken => add("p", &mut on_disk, &mut visible),
    }
    let mut visible_next: Vec<FilePath> =
        visible.iter().map(|path| change.undo_path(path)).collect();
    if matches!(since, Since::ReturnsHidden) {
        visible_next.truncate(1);
    }
    let from = Undo {
        files: &on_disk,
        visible: &visible,
        visible_next: &visible_next,
        notes: &notes,
    };
    s.undo(&link_spans, &from);
}

fn tiny_undos(s: &mut Session, size: Size) {
    let mut worlds = Vec::new();
    for present in subsets(UNIVERSE, 2, 2) {
        worlds.extend(all_renames(INSENSITIVE, &present));
    }
    worlds.extend(folder_worlds(INSENSITIVE));
    if size == Size::Large {
        worlds.extend(folder_worlds(SENSITIVE));
        for present in subsets(&UNIVERSE[..4], 3, 3) {
            worlds.extend(all_renames(INSENSITIVE, &present));
        }
    }
    for (k, world) in worlds.iter().enumerate() {
        let notes: Vec<Note> = world
            .before
            .iter()
            .enumerate()
            .map(|(at, path)| note(path.as_str(), TEXTS[(k + at) % TEXTS.len()]))
            .collect();
        let visibility = with_visibility(world);
        let seen = if size == Size::Large {
            &visibility[..]
        } else {
            &visibility[k % 4..=k % 4]
        };
        let present = &world.before;
        for world in seen {
            s.change(world);
            let after = one_per_path(s.vault(&link_spans, &notes));
            for &since in SINCE {
                undo_since(s, world, present, &after, since);
            }
            s.backlinks(&link_spans, &notes, &present[0]);
        }
    }
}

pub fn exhaustive(s: &mut Session, size: Size) {
    destinations(s, size);
    written_targets(s);
    names_with_invalid_bytes(s, size);
    tiny_vaults(s, size);
    tiny_undos(s, size);
}

pub struct Rng(pub u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

const FOLDERS: &[&str] = &[
    "p",
    "P",
    "q",
    "www.f",
    "caf\u{e9}",
    "cafe\u{301}",
    "a b",
    "50%",
    "caf\u{fffd}",
];

const STEMS: &[&str] = &[
    "a.md",
    "A.md",
    "b.md",
    "stra\u{df}e.md",
    "strasse.md",
    "STRASSE.md",
    "\u{e9}.md",
    "e\u{301}.md",
    "\u{c9}.md",
    "www.x.md",
    "C# notes.md",
    "Plan: 50%.md",
    "x>y.md",
    "q$z`k.md",
    "ba\\ck.md",
    "b(1).md",
    "d--.md",
    "i\"j.md",
    "pic.png",
    "\u{65e5}\u{672c}.md",
    "\u{fffd}.md",
];

pub fn random_path(rng: &mut Rng) -> FilePath {
    let mut path = String::new();
    while path.len() < 12 && rng.chance(45) {
        path.push_str(rng.pick(FOLDERS));
        path.push('/');
    }
    path.push_str(rng.pick(STEMS));
    file(&path)
}

pub fn with_invalid_bytes(target: &str) -> String {
    target.replace('\u{fffd}', "%E9")
}

fn respelled(rng: &mut Rng, target: &str) -> String {
    match rng.below(9) {
        0 => target.to_uppercase(),
        1 => target.to_lowercase(),
        2 => format!("./{target}"),
        3 => target.replace(' ', "%20"),
        4 => target.bytes().fold(String::new(), |out, b| {
            if b.is_ascii_alphanumeric() || b == b'/' {
                out + &char::from(b).to_string()
            } else {
                format!("{out}%{b:02x}")
            }
        }),
        5 => target.replace('.', "\\."),
        6 => format!("p/../{target}"),
        7 => with_invalid_bytes(target),
        _ => target.replace('/', "//"),
    }
}

const ODD_TARGETS: &[&str] = &[
    "x.md",
    "../x.md",
    "../../../out/x.md",
    "p",
    "../p/",
    ".",
    "..",
    "#h",
    "",
    "/a.md",
    "http://a.md",
    "www.a.md",
    "..%2Fa.md",
    "%FF.md",
    "caf%E9.pdf",
    "../%c3%a9%c3/%A9.md",
    "caf%C3%A9/z.md",
];

const FRAGMENTS: &[&str] = &[
    "",
    "",
    "",
    "",
    "#h",
    "#h i",
    "#x\\>y",
    "#a$b",
    "\\#z",
    "#\\",
    "#i\tj\u{1}",
];

const AROUND: &[&str] = &[
    " ", " and ", "\n", "\r\n", "\n\n", "\n- [ ] ", "\n> ", "\n# ", "$5 ", "`", "<!X ", "<!-- ",
    "<a t=\"", "@due(", " #tag ", "$", "[", "]", "\\", "*b*", "\u{e9}", "\n```\n",
];

fn random_link(rng: &mut Rng, src: &FilePath, known: &[FilePath]) -> String {
    let target = if rng.chance(75) {
        let target = target_for(src, rng.pick(known));
        if rng.chance(45) {
            respelled(rng, &target)
        } else {
            target
        }
    } else {
        (*rng.pick(ODD_TARGETS)).to_owned()
    };
    let target = format!("{target}{}", rng.pick(FRAGMENTS));
    let bare = rng.chance(35) && !target.contains([' ', '(', ')', '<', '\t']);
    let dest = if bare { target } else { format!("<{target}>") };
    let title = if rng.chance(15) { " \"t (u)\"" } else { "" };
    let gap = if rng.chance(8) { "\n" } else { "" };
    let image = if rng.chance(20) { "!" } else { "" };
    format!("{image}[l]({gap}{dest}{title})")
}

pub fn random_text(rng: &mut Rng, src: &FilePath, known: &[FilePath]) -> String {
    let mut text = String::new();
    for _ in 0..rng.below(5) {
        if rng.chance(50) {
            text.push_str(rng.pick(AROUND));
        }
        let link = random_link(rng, src, known);
        if rng.chance(10) {
            text.push_str("[![i](pic.png)](<a.md>)");
        }
        text.push_str(&link);
        text.push_str(rng.pick(AROUND));
    }
    text
}

pub fn random_world(rng: &mut Rng) -> (Vec<FilePath>, World) {
    let mut present: Vec<FilePath> = Vec::new();
    for _ in 0..rng.below(7) + 2 {
        let path = random_path(rng);
        if !present.contains(&path) {
            present.push(path);
        }
    }
    let mut moves = Vec::new();
    let mut folders = Vec::new();
    for _ in 0..rng.below(2) + 1 {
        let old = rng.pick(&present).clone();
        let folder_of = |path: &FilePath| {
            let (folder, _) = path.as_str().split_once('/')?;
            Some(folder.to_owned())
        };
        match (folder_of(&old), rng.below(10)) {
            (Some(folder), 0..6) => {
                let new = match rng.below(4) {
                    0 => folder.to_uppercase(),
                    1 => format!("{folder}/{}", rng.pick(FOLDERS)),
                    2 => format!("{}/{}", rng.pick(FOLDERS), rng.pick(FOLDERS)),
                    _ => (*rng.pick(FOLDERS)).to_owned(),
                };
                let (files, inside) = folder_moves(&present, &file(&folder), &file(&new));
                moves.extend(files);
                folders.extend(inside);
            }
            (_, 6 | 7) => {
                let other = rng.pick(&present).clone();
                moves.push(mv(old.as_str(), other.as_str()));
                moves.push(mv(other.as_str(), old.as_str()));
            }
            _ => moves.push(mv(old.as_str(), random_path(rng).as_str())),
        }
    }
    let volume = if rng.chance(75) {
        INSENSITIVE
    } else {
        SENSITIVE
    };
    let mut world = World::renames(volume, &present, moves, folders);
    world.before.retain(|_| !rng.chance(8));
    world.after.retain(|_| !rng.chance(8));
    if rng.chance(20) {
        let arrival = match world.moves.first() {
            Some(first) if rng.chance(70) => first.old.clone(),
            _ => random_path(rng),
        };
        if !world.after.contains(&arrival) {
            world.after.push(arrival);
        }
    }
    (present, world)
}

pub fn random_notes(rng: &mut Rng, present: &[FilePath], world: &World) -> Vec<Note> {
    let known: Vec<FilePath> = present.iter().chain(&world.after).cloned().collect();
    present
        .iter()
        .filter(|path| !path.as_str().ends_with(".png"))
        .map(|path| Note {
            path: path.clone(),
            text: random_text(rng, path, &known),
            index: match rng.below(12) {
                0 => IndexState::NotIndexed,
                1 => IndexState::Outdated,
                _ => IndexState::Current,
            },
            online_only: rng.chance(10),
        })
        .collect()
}

fn misreading(seed: usize) -> impl Fn(&str) -> Vec<LinkSpan> {
    move |text| {
        let mut spans = link_spans(text);
        let len = spans.len();
        if let Some(span) = spans.get_mut(seed % len.max(1)) {
            match seed % 7 {
                0 => span.start += 1,
                1 => span.start = span.start.saturating_sub(1),
                2 => span.end += 1 + seed % 5,
                3 => span.end = span.start.saturating_sub(1),
                4 => span.angle = !span.angle,
                5 => span.start = 0,
                _ => span.end = text.len() + 3,
            }
            let span = *span;
            if seed.is_multiple_of(3) {
                spans.push(span);
            }
        }
        spans.reverse();
        spans
    }
}

fn changes_since(
    s: &mut Session,
    rng: &mut Rng,
    on_disk: &mut Vec<FilePath>,
    visible: &mut Vec<FilePath>,
    notes: &mut Vec<Note>,
) {
    for _ in 0..rng.below(4) {
        let at = rng.below(notes.len().max(1));
        match (rng.below(9), notes.get_mut(at)) {
            (0, Some(note)) => {
                note.text.push_str(&random_text(rng, &note.path, on_disk));
            }
            (1, Some(note)) => {
                let path = note.path.clone();
                notes.remove(at);
                on_disk.retain(|file| *file != path);
                visible.retain(|file| *file != path);
            }
            (2, Some(note)) => {
                s.count(if note.online_only {
                    "since: downloaded"
                } else {
                    "since: evicted"
                });
                note.online_only = !note.online_only;
            }
            (3, Some(note)) => {
                note.index = match note.index {
                    IndexState::NotIndexed => IndexState::Current,
                    _ => IndexState::NotIndexed,
                };
            }
            (4, Some(note)) => note.text = note.text.repeat(2),
            (5 | 6, _) => {
                let mut path = random_path(rng);
                if rng.chance(50) {
                    path = file(&format!("{}/{path}", rng.pick(FOLDERS)));
                }
                if !on_disk.contains(&path) {
                    s.count("since: file created");
                    on_disk.push(path.clone());
                    if rng.chance(85) {
                        visible.push(path.clone());
                    }
                    let text = random_text(rng, &path, on_disk);
                    notes.push(note(path.as_str(), &text));
                }
            }
            (7, _) if !visible.is_empty() => {
                visible.remove(rng.below(visible.len()));
            }
            _ => {}
        }
    }
}

pub fn random(s: &mut Session, rng: &mut Rng) {
    let (present, world) = random_world(rng);
    s.change(&world);
    let notes = random_notes(rng, &present, &world);
    let seed = rng.below(10_000);
    let misread = misreading(seed);
    let hostile = rng.chance(12);
    s.count(if hostile {
        "scan: spans that do not fit the text"
    } else {
        "scan: spans from the real parser"
    });
    let scan: &dyn Fn(&str) -> Vec<LinkSpan> = if hostile { &misread } else { &link_spans };
    for note in &notes {
        let outcome = s.note(scan, note);
        if !hostile && outcome == Outcome::Skipped(Skip::LinksWouldChange) {
            s.count("note: the parser would read other links");
        }
        s.paths(&note.path);
    }
    let mut after = one_per_path(s.vault(scan, &notes));
    if let Some(target) = notes.get(seed % notes.len().max(1)) {
        s.backlinks(scan, &notes, &target.path);
    }
    s.backlinks(scan, &notes, &file("pic.png"));
    let change = world.change();
    let mut on_disk = files_after(&world, &present);
    on_disk.extend(world.unmoved_arrivals(&on_disk));
    let mut visible = world.after.clone();
    for _ in 0..2 {
        let mut visible_next: Vec<FilePath> =
            visible.iter().map(|path| change.undo_path(path)).collect();
        if rng.chance(40) {
            visible_next.retain(|_| !rng.chance(20));
        } else if rng.chance(50) {
            visible_next = world.before.clone();
        }
        let hidden = on_disk.iter().filter(|path| !visible.contains(path));
        let revealed: Vec<&FilePath> = hidden.filter(|_| rng.chance(40)).collect();
        if !revealed.is_empty() {
            s.count("undo: hidden file revealed");
        }
        visible_next.extend(revealed.into_iter().map(|path| change.undo_path(path)));
        let from = Undo {
            files: &on_disk,
            visible: &visible,
            visible_next: &visible_next,
            notes: &after,
        };
        s.undo(scan, &from);
        changes_since(s, rng, &mut on_disk, &mut visible, &mut after);
    }
}
