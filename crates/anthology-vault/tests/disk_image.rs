use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;
use std::process::Command;

#[path = "support/image.rs"]
mod image;

use image::{Image, Watch};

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
    (
        "a base-disk kind that neither hdiutil attach nor hdiutil info prints as expected, \
         or a base disk printed with no device node",
        "an_attached_disk_with_no_usable_base_disk_is_found_by_its_image_file_and_detached",
    ),
];

const NOT_COVERED: &[(&str, &str)] = &[
    (
        "a device still busy after BUSY_LIMIT",
        "the test would hold its disk for 20 s",
    ),
    (
        "the device is another disk now",
        "another disk would have to take the name of the test's own device",
    ),
    (
        "hdiutil info failing, or listing the image file with no device",
        "hdiutil would have to fail",
    ),
    (
        "an MS-DOS device held across formatting and mounting",
        "its mount fails without saying busy and is not retried, accepted by the owner",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("disk_image.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
    for (class, reason) in NOT_COVERED {
        assert!(!reason.is_empty(), "{class}");
        assert!(
            INPUT_SPACE.iter().all(|(covered, _)| covered != class),
            "{class}"
        );
    }
}

struct HoldsEachStepOnce<'a> {
    tries: &'a mut BTreeMap<String, usize>,
    holding: Option<fs::File>,
}

impl Watch for HoldsEachStepOnce<'_> {
    fn trying(&mut self, program: &str, args: &[&OsStr]) {
        let tried = self.tries.entry(program.to_owned()).or_default();
        *tried += 1;
        self.holding = (*tried == 1).then(|| {
            let device = Path::new(args.last().expect("every step names its device"));
            fs::File::open(device).expect("this test's own new device opens")
        });
    }
}

struct Misprints {
    printed: &'static str,
    as_: &'static str,
    listings: usize,
}

impl Watch for Misprints {
    fn printed(&mut self, listing: &mut String) {
        if self.listings > 0 {
            self.listings -= 1;
            *listing = listing.replace(self.printed, self.as_);
        }
    }
}

#[test]
fn a_new_disk_held_while_it_is_formatted_is_waited_for_and_then_mounted() {
    let base = tempfile::tempdir().expect("temp dir");
    let mut tries = BTreeMap::new();
    let holds = HoldsEachStepOnce {
        tries: &mut tries,
        holding: None,
    };
    let image = Image::attach_watched(base.path(), "ExFAT", "mnt", holds);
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

#[test]
fn an_attached_disk_with_no_usable_base_disk_is_found_by_its_image_file_and_detached() {
    for (printed, misprinted, listings) in [
        ("_partition_scheme", "_unknown", usize::MAX),
        ("/dev/disk", "/dev/nodisk", 1),
    ] {
        let base = tempfile::tempdir().expect("temp dir");
        let misprints = Misprints {
            printed,
            as_: misprinted,
            listings,
        };
        let attached = panic::catch_unwind(AssertUnwindSafe(|| {
            Image::attach_watched(base.path(), "HFS+", "mnt", misprints)
        }));
        let Err(payload) = attached else {
            panic!("attaching went on with {printed} printed as {misprinted}");
        };
        let message = payload
            .downcast_ref::<String>()
            .expect("a formatted message");
        assert!(
            message.contains("listed for the image file by hdiutil info, is detached"),
            "{message}"
        );
        let info = Command::new("hdiutil")
            .arg("info")
            .output()
            .expect("hdiutil runs");
        let listed = String::from_utf8_lossy(&info.stdout);
        let real = fs::canonicalize(base.path()).expect("temp dir");
        for folder in [base.path(), real.as_path()] {
            let folder = folder.to_str().expect("temp dirs are UTF-8");
            assert!(
                !listed.contains(folder),
                "{folder} is still attached: {listed}"
            );
        }
    }
}
