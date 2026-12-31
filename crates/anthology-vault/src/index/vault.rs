use std::sync::Arc;

use super::{Env, Link, Name, Parsed, Path};
use crate::links::{FilePath, FileSet, Volume, link_spans_from_doc, locate};
use crate::tasks::{TaskLine, task_lines_from_doc};

const BOM: &[u8] = "\u{feff}".as_bytes();

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Vault {
    pub volume: Volume,
}

fn file_path(p: &[Name]) -> Option<FilePath> {
    let names: Option<Vec<&str>> = p.iter().map(|n| std::str::from_utf8(n).ok()).collect();
    FilePath::new(&names?.join("/")).ok()
}

fn names(s: &[u8]) -> Path {
    s.split(|&b| b == b'/').map(Name::from).collect()
}

impl Vault {
    fn place(&self, src: &Path, link: &[u8]) -> Option<Path> {
        let place = locate(&file_path(src)?, link)?;
        (place.levels_above_vault() == 0).then(|| names(place.path()))
    }
}

impl Env for Vault {
    type Task = TaskLine;

    fn fold(&self, name: &[u8]) -> Name {
        match std::str::from_utf8(name) {
            Ok(s) => Name::from(self.volume.key(s).as_bytes()),
            Err(_) => Name::from(name),
        }
    }

    fn hidden(&self, name: &[u8]) -> bool {
        name.first() == Some(&b'.')
    }

    fn note(&self, name: &[u8]) -> bool {
        name.len() >= 3 && name[name.len() - 3..].eq_ignore_ascii_case(b".md")
    }

    fn parse(&self, content: &[u8]) -> Parsed<TaskLine> {
        let body = content.strip_prefix(BOM).unwrap_or(content);
        let Ok(text) = std::str::from_utf8(body) else {
            return Parsed {
                links: Vec::new(),
                tasks: Vec::new(),
            };
        };
        let doc = anthology_parse::parse(text);
        Parsed {
            links: link_spans_from_doc(&doc)
                .iter()
                .map(|s| Link::from(&body[s.start..s.end]))
                .collect(),
            tasks: task_lines_from_doc(text, &doc),
        }
    }

    fn link_key(&self, src: &Path, link: &[u8]) -> Path {
        self.place(src, link)
            .map(|p| self.fold_path(&p))
            .unwrap_or_else(|| Arc::from(Vec::new()))
    }

    fn resolve(&self, src: &Path, link: &[u8], candidates: &[Path]) -> Option<Path> {
        if candidates.is_empty() {
            return None;
        }
        let note = file_path(src)?;
        if candidates.len() == 1 {
            let place = locate(&note, link)?;
            if place.levels_above_vault() != 0 {
                return None;
            }
            let wanted = std::str::from_utf8(place.path()).ok()?;
            let cand = file_path(&candidates[0])?;
            if cand.as_str() == wanted || self.volume.key(cand.as_str()) == self.volume.key(wanted)
            {
                return Some(names(cand.as_str().as_bytes()));
            }
            return None;
        }
        let files = FileSet::new(self.volume, candidates.iter().filter_map(|c| file_path(c)));
        let found = files.resolve(&note, link)?;
        Some(names(found.as_str().as_bytes()))
    }
}
