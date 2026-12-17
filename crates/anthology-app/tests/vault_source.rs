use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::symlink;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};

use anthology_app::vault::{
    DiskVault, Entry, EntryKind, LaunchError, TEXT_SNIFF_LEN, VaultError, VaultSource, is_listed,
    is_text_file, resolve_launch,
};

fn fixture_vault() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/vault")
}

fn listed(vault: &DiskVault, folder: &str) -> BTreeSet<(String, EntryKind)> {
    vault
        .list(Path::new(folder))
        .expect("list")
        .into_iter()
        .map(|entry| (entry.path.to_string_lossy().into_owned(), entry.kind))
        .collect()
}

fn set(items: &[(&str, EntryKind)]) -> BTreeSet<(String, EntryKind)> {
    items
        .iter()
        .map(|(path, kind)| ((*path).to_owned(), *kind))
        .collect()
}

#[test]
fn fixture_root_lists_folders_and_files_but_no_hidden_paths() {
    let vault = DiskVault::open(&fixture_vault()).expect("open");
    assert_eq!(vault.name(), "vault");
    assert_eq!(
        listed(&vault, ""),
        set(&[
            ("Empty", EntryKind::Folder),
            ("Lecture 10.md", EntryKind::File),
            ("Lecture 2.md", EntryKind::File),
            ("Projects", EntryKind::Folder),
            ("Reading", EntryKind::Folder),
            ("Welcome.md", EntryKind::File),
            ("drafts", EntryKind::Folder),
        ])
    );
}

#[test]
fn gitignore_is_not_read_so_the_ignored_draft_is_listed() {
    let vault = DiskVault::open(&fixture_vault()).expect("open");
    assert!(fixture_vault().join(".gitignore").is_file());
    assert_eq!(
        listed(&vault, "drafts"),
        set(&[("drafts/wip.md", EntryKind::File)])
    );
}

#[test]
fn nested_folders_list_with_vault_relative_paths() {
    let vault = DiskVault::open(&fixture_vault()).expect("open");
    assert_eq!(
        listed(&vault, "Projects"),
        set(&[
            ("Projects/Research", EntryKind::Folder),
            ("Projects/Roadmap.md", EntryKind::File),
        ])
    );
    assert_eq!(
        listed(&vault, "Projects/Research"),
        set(&[("Projects/Research/Risk review.md", EntryKind::File)])
    );
    assert_eq!(
        listed(&vault, "Reading"),
        set(&[
            ("Reading/Long note.md", EntryKind::File),
            ("Reading/diagram.png", EntryKind::File),
        ])
    );
}

#[test]
fn a_folder_holding_only_a_gitkeep_lists_empty() {
    let vault = DiskVault::open(&fixture_vault()).expect("open");
    assert!(fixture_vault().join("Empty/.gitkeep").is_file());
    assert_eq!(listed(&vault, "Empty"), BTreeSet::new());
}

#[test]
fn hidden_folders_and_paths_outside_the_vault_are_refused() {
    let vault = DiskVault::open(&fixture_vault()).expect("open");
    assert!(fixture_vault().join(".trash/old.md").is_file());
    for folder in [".trash", "..", "Projects/../.trash", "/tmp"] {
        assert!(
            matches!(vault.list(Path::new(folder)), Err(VaultError::NotListed(_))),
            "{folder} should be refused"
        );
    }
    assert!(matches!(
        vault.list(Path::new("Welcome.md")),
        Err(VaultError::NotListed(_))
    ));
    assert!(matches!(
        vault.list(Path::new("No such folder")),
        Err(VaultError::Io { .. })
    ));
}

#[test]
fn symlinks_and_special_files_are_never_listed_or_entered() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    fs::write(root.join("real.md"), "# real\n").expect("write");
    fs::create_dir(root.join("Folder")).expect("mkdir");
    fs::write(root.join("Folder/inside.md"), "inside\n").expect("write");
    symlink(root.join("real.md"), root.join("link.md")).expect("symlink file");
    symlink(root.join("Folder"), root.join("Linked folder")).expect("symlink dir");
    symlink(root.join("missing.md"), root.join("dangling.md")).expect("dangling");
    let _socket = UnixListener::bind(root.join("socket.md")).expect("socket");
    let vault = DiskVault::open(root).expect("open");
    assert_eq!(
        listed(&vault, ""),
        set(&[("Folder", EntryKind::Folder), ("real.md", EntryKind::File)])
    );
    assert!(matches!(
        vault.list(Path::new("Linked folder")),
        Err(VaultError::NotListed(_))
    ));
}

#[test]
fn the_listing_rule_is_the_watchers_hidden_rule_plus_symlinks() {
    let cases = [
        ("a.md", false, true),
        ("a.md", true, false),
        (".a.md", false, false),
        ("x/.git/config", false, false),
        (".git", false, false),
        ("x/.y/z.md", false, false),
        ("x.y/z.md", false, true),
        ("drafts/wip.md", false, true),
        ("../a.md", false, false),
        ("/a.md", false, false),
    ];
    for (path, is_symlink, expected) in cases {
        assert_eq!(
            is_listed(Path::new(path), is_symlink),
            expected,
            "{path} symlink={is_symlink}"
        );
    }
}

#[test]
fn entry_name_is_the_last_component() {
    let entry = Entry {
        path: PathBuf::from("Projects/Research"),
        kind: EntryKind::Folder,
    };
    assert_eq!(entry.name(), "Research");
}

#[test]
fn launching_a_folder_opens_it_as_the_vault_with_no_tab() {
    let launch = resolve_launch(&fixture_vault()).expect("launch");
    assert_eq!(
        launch.vault,
        fs::canonicalize(fixture_vault()).expect("real")
    );
    assert_eq!(launch.open, None);
}

#[test]
fn launching_a_file_opens_its_parent_with_the_file_in_a_tab() {
    let showcase = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/showcase.md");
    let launch = resolve_launch(&showcase).expect("launch");
    assert_eq!(
        launch.vault,
        fs::canonicalize(showcase.parent().expect("parent")).expect("real")
    );
    assert_eq!(launch.open, Some(PathBuf::from("showcase.md")));

    let nested = fixture_vault().join("Projects/Research/Risk review.md");
    let launch = resolve_launch(&nested).expect("launch");
    assert!(launch.vault.ends_with("vault/Projects/Research"));
    assert_eq!(launch.open, Some(PathBuf::from("Risk review.md")));
}

#[test]
fn launching_a_missing_path_or_a_symlinked_file_fails() {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    fs::write(root.join("real.md"), "x").expect("write");
    symlink(root.join("real.md"), root.join("link.md")).expect("symlink");
    assert!(matches!(
        resolve_launch(&root.join("missing.md")),
        Err(LaunchError::Missing { .. })
    ));
    assert!(matches!(
        resolve_launch(&root.join("link.md")),
        Err(LaunchError::Symlink(_))
    ));
    symlink(root, root.join("folder link")).ok();
    let through_link = resolve_launch(&root.join("folder link")).expect("folder symlink");
    assert_eq!(through_link.vault, fs::canonicalize(root).expect("real"));
}

#[test]
fn opening_a_file_as_a_vault_fails() {
    assert!(matches!(
        DiskVault::open(&fixture_vault().join("Welcome.md")),
        Err(VaultError::NotAFolder(_))
    ));
}

fn with_nul_at(len: usize, at: usize) -> Vec<u8> {
    let mut bytes = vec![b'a'; len];
    bytes[at] = 0;
    bytes
}

#[test]
fn the_text_check_refuses_a_nul_in_the_first_8000_bytes_only() {
    assert_eq!(TEXT_SNIFF_LEN, 8000);
    assert!(!is_text_file(&with_nul_at(1, 0)));
    assert!(!is_text_file(&with_nul_at(9000, 0)));
    assert!(!is_text_file(&with_nul_at(9000, 7999)));
    assert!(!is_text_file(&with_nul_at(7999, 7998)));
    assert!(!is_text_file(&with_nul_at(8000, 7999)));
    assert!(is_text_file(&with_nul_at(8001, 8000)));
    assert!(is_text_file(&with_nul_at(9000, 8000)));
    assert!(is_text_file(&with_nul_at(9000, 8999)));
}

#[test]
fn the_text_check_opens_valid_utf8_and_empty_and_refuses_invalid_anywhere() {
    assert!(is_text_file(b""));
    assert!(is_text_file("caf\u{e9} \u{65e5}\n".as_bytes()));
    assert!(is_text_file(b"\xEF\xBB\xBFbom\n"));
    assert!(is_text_file(&[b'a'; 8000]));
    assert!(!is_text_file(b"bad \xFF bytes"));
    assert!(!is_text_file(b"\xC3"));
    let mut late = vec![b'a'; 9000];
    late[8999] = 0xFF;
    assert!(!is_text_file(&late));
}
