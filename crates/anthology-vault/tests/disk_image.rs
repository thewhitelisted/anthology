use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::Path;

#[path = "support/image.rs"]
mod image;

use image::Image;

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "a new ExFAT disk whose partition is held read-only while it is formatted, \
         and again while it is mounted",
        "a_new_disk_held_while_it_is_formatted_is_waited_for_and_then_mounted",
    ),
    (
        "an HFS+ image with a file on it, dropped",
        "a_dropped_image_is_detached_and_its_folder_removed",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("disk_image.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

#[test]
fn a_new_disk_held_while_it_is_formatted_is_waited_for_and_then_mounted() {
    let base = tempfile::tempdir().expect("temp dir");
    let mut tries = BTreeMap::<String, usize>::new();
    let counted = &mut tries;
    let mut holding = Vec::new();
    let image = Image::attach_calling(base.path(), "ExFAT", "mnt", move |program, args| {
        let tried = counted.entry(program.to_owned()).or_default();
        *tried += 1;
        holding.clear();
        if *tried == 1 {
            let device = Path::new(args.last().expect("every step names its device"));
            holding.push(fs::File::open(device).expect("this test's own new device opens"));
        }
    });
    assert!(
        tries.get("newfs_exfat").is_some_and(|tried| *tried >= 2),
        "formatting is busy while the device is held, and tried again until it is not: {tries:?}"
    );
    assert!(
        tries.contains_key("diskutil"),
        "mounting goes through the same runner: {tries:?}"
    );
    let mounted = fs::metadata(&image.mount).expect("mount point").dev();
    assert_ne!(mounted, fs::metadata(base.path()).expect("base").dev());
    let note = image.mount.join("note.md");
    fs::write(&note, "kept").expect("the volume is writable");
    assert_eq!(fs::read_to_string(&note).expect("read back"), "kept");
}

#[test]
fn a_dropped_image_is_detached_and_its_folder_removed() {
    let base = tempfile::tempdir().expect("temp dir");
    let image = Image::attach(base.path(), "HFS+", "mnt");
    fs::write(image.mount.join("note.md"), "kept").expect("the volume is writable");
    let folder = image.mount.parent().expect("image folder").to_owned();
    drop(image);
    assert!(!folder.exists(), "{}", folder.display());
}
