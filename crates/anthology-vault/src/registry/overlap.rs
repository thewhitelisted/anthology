use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::Path;

use unicode_normalization::UnicodeNormalization;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Overlap {
    Skipped,
    Enough { percent: u8 },
    Low { percent: u8 },
}

pub fn path_key(path: &str, case_sensitive: bool) -> String {
    if case_sensitive {
        path.nfc().collect()
    } else {
        let decomposed: String = path.nfd().collect();
        caseless::default_case_fold_str(&decomposed).nfc().collect()
    }
}

pub fn overlap<S: AsRef<str>, F: AsRef<str>>(
    snapshot: &[S],
    folder: &[F],
    case_sensitive: bool,
) -> Overlap {
    let snapshot: BTreeSet<&str> = snapshot.iter().map(AsRef::as_ref).collect();
    if snapshot.is_empty() {
        return Overlap::Skipped;
    }
    let present: BTreeSet<String> = folder
        .iter()
        .map(|p| path_key(p.as_ref(), case_sensitive))
        .collect();
    let total = snapshot.len() as u64;
    let matched = snapshot
        .iter()
        .filter(|p| present.contains(&path_key(p, case_sensitive)))
        .count() as u64;
    let percent = u8::try_from(matched * 100 / total)
        .expect("matched never exceeds total, so the floor percentage is at most 100");
    if matched * 2 < total {
        Overlap::Low { percent }
    } else {
        Overlap::Enough { percent }
    }
}

pub fn folder_paths(root: &Path) -> io::Result<Vec<String>> {
    let mut out = Vec::new();
    let mut stack = vec![(root.to_owned(), String::new())];
    while let Some((dir, prefix)) = stack.pop() {
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_str().ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{} has a non-UTF-8 name", entry.path().display()),
                )
            })?;
            let relative = if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}/{name}")
            };
            let file_type = entry.file_type()?;
            if file_type.is_dir() {
                if name != ".git" {
                    stack.push((entry.path(), relative));
                }
            } else {
                out.push(relative);
            }
        }
    }
    out.sort();
    Ok(out)
}
