use std::ops::Range;

use anthology_parse::{BlockKind, Document};

use super::OutlineHeading;

fn lines_around(text: &str, span: Range<usize>) -> Range<usize> {
    let start = text[..span.start].rfind('\n').map_or(0, |at| at + 1);
    let body_end = span.start + text[span.clone()].trim_end_matches(['\r', '\n']).len();
    let end = text[body_end..]
        .find('\n')
        .map_or(text.len(), |at| body_end + at);
    start..end
}

pub(super) fn heading_at_caret(document: &Document, text: &str, caret: usize) -> Option<usize> {
    let caret_line = lines_around(text, caret..caret);
    let nearby = caret_line.start.saturating_sub(1)..(caret_line.end + 1).min(text.len());
    let mut found = None;
    document.visit_blocks_in_range(nearby, |block_ref| {
        let base = block_ref.offset();
        let relative = block_ref.relative();
        for idx in relative.preorder() {
            let node = &relative[idx];
            let span = base + node.span.start..base + node.span.end;
            if matches!(node.kind, BlockKind::Heading { .. })
                && text.get(span.clone()).is_some()
                && let lines = lines_around(text, span.clone())
                && (lines.start..=lines.end).contains(&caret)
            {
                found = Some(span.start);
            }
        }
    });
    found
}

pub(super) fn only_changed_at(
    old: &[OutlineHeading],
    new: &[OutlineHeading],
    changed: usize,
) -> bool {
    let at = new.partition_point(|heading| heading.byte_offset < changed);
    let after = at + usize::from(new.get(at).is_some_and(|h| h.byte_offset == changed));
    let same = |old: &[OutlineHeading], new: &[OutlineHeading]| {
        old.len() == new.len()
            && old
                .iter()
                .zip(new)
                .all(|(old, new)| old.level == new.level && old.title == new.title)
    };
    old.get(..at).is_some_and(|before| same(before, &new[..at]))
        && (same(&old[at..], &new[after..])
            || old
                .get(at + 1..)
                .is_some_and(|rest| same(rest, &new[after..])))
}

#[cfg(test)]
mod tests {
    use anthology_parse::parse;

    use super::*;
    use crate::outline::extract_document_headings;

    fn caret_heading(marked: &str) -> Option<usize> {
        let caret = marked.find('|').expect("caret");
        let text = marked.replace('|', "");
        heading_at_caret(&parse(&text), &text, caret)
    }

    #[test]
    fn the_caret_is_in_a_heading_anywhere_on_its_lines() {
        for (marked, start) in [
            ("|# One\n\nBody\n", Some(0)),
            ("# One|\n\nBody\n", Some(0)),
            ("# One\n|\nBody\n", None),
            ("# One\n\nBo|dy\n", None),
            ("Body\n\n## T|wo", Some(6)),
            ("Body\n\n## |", Some(6)),
            ("Body\n\n##|\n\nMore\n", Some(6)),
            ("Body\n\n##|Two\n", None),
            ("Title|\n===\n", Some(0)),
            ("Title\n==|=\n", Some(0)),
            ("- # Lis|ted\n", Some(2)),
            ("caf\u{e9} \u{1f980}\n\n# \u{6f22}|\u{5b57}\n", Some(12)),
            ("|", None),
        ] {
            assert_eq!(caret_heading(marked), start, "{marked:?}");
        }
    }

    #[test]
    fn only_edits_to_the_heading_itself_count_as_its_own() {
        let headings = |text: &str| extract_document_headings(&parse(text), text);
        let old = headings("# T\n\n## One\n\n## Two\n\n## Three\n");
        let check = |text: &str, at: &str| {
            only_changed_at(&old, &headings(text), text.find(at).expect("heading"))
        };
        assert!(check("# T\n\n## One\n\n## Twofold\n\n## Three\n", "## Two"));
        assert!(check("# T\n\n## One\n\n### Two\n\n## Three\n", "### Two"));
        assert!(check(
            "# T\n\n## One\n\n## N\n\n## Two\n\n## Three\n",
            "## N"
        ));
        assert!(check("# T\n\n## One\n\n## \n\n## Three\n", "## \n"));
        assert!(!check(
            "# T\n\n## Won\n\n## Twofold\n\n## Three\n",
            "## Two"
        ));
        assert!(!check(
            "# T\n\n## Twofold\n\n## Three\n\n## Four\n",
            "## Two"
        ));
        assert!(!check("# Other\n", "# Other"));
    }
}
