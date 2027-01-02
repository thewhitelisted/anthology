use crate::differential::{Anc, Verdict, inner, pulldown_verdict, strip_for_oracle, walk};
use crate::model::Span;
use crate::oracle::OracleBlock as Block;
use crate::{lines, parse};

pub(crate) const CLASS: &str =
    "pulldown: lazy setext-like line not taken as part of a definition title";

fn setext_like(line: &str) -> bool {
    let line = line.trim();
    !line.is_empty() && (line.bytes().all(|c| c == b'=') || line.bytes().all(|c| c == b'-'))
}

pub(crate) fn lazy_setext_destination(text: &str) -> bool {
    let lines: Vec<&str> = text.split('\n').collect();
    lines.windows(2).any(|w| {
        let next = w[1].trim_start_matches([' ', '\t', '>', '-', '*', '+']);
        w[0].trim_end().ends_with("]:") && setext_like(next)
    })
}

fn lazy_setext_lines(text: &str, paragraph: Span, outer: &[Anc]) -> Vec<Span> {
    let mut found = Vec::new();
    let mut from = lines::next_line_start(text, paragraph.start);
    while from < paragraph.end {
        let to = lines::next_line_start(text, from);
        let (at, _, reached) = walk(&text.as_bytes()[from..to], from, outer);
        if reached < outer.len() && setext_like(&text[from + at..to]) {
            found.push(Span::new(from + at, to));
        }
        from = to;
    }
    found
}

fn cut_title_lines(text: &str, theirs: &[Block], outer: &[Anc], out: &mut Vec<Span>) {
    for b in theirs {
        if text[b.span.start..].starts_with(['\'', '"', '(']) {
            out.extend(lazy_setext_lines(text, b.span, outer));
        }
        cut_title_lines(text, &b.children, &inner(text, &b.kind, outer), out);
    }
}

pub(crate) fn explains(text: &str, ours: &[Block], theirs: &[Block]) -> bool {
    let mut lazy = Vec::new();
    cut_title_lines(text, theirs, &[], &mut lazy);
    let mut plain = text.to_owned();
    for line in &lazy {
        let letters = text[line.start..line.end].replace(['=', '-'], "x");
        plain.replace_range(line.start..line.end, &letters);
    }
    !lazy.is_empty()
        && strip_for_oracle(&parse(&plain).blocks()) == ours
        && !matches!(pulldown_verdict(&plain), Verdict::Mismatch(_))
        && !matches!(
            crate::conformance::comrak_verdict_with(text, false),
            Verdict::Mismatch(_)
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::differential::oracle_with_trimmed_ends;
    use crate::model::BlockKind;

    const NIGHTLY: &str = "> > [b]:\nx\n  'multi\n===\nline'\n";
    const COMRAK_WRONG: &str = "> line'\n</a>\n> --\n";
    const PULLDOWN_WRONG: &str = "- \t[b]:\n===\n      -\n<x-y>\n";

    fn trees(text: &str) -> (Vec<Block>, Vec<Block>) {
        (
            strip_for_oracle(&parse(text).blocks()),
            oracle_with_trimmed_ends(text, &crate::oracle::blocks(text)),
        )
    }

    fn quote(start: usize, end: usize, children: Vec<Block>) -> Block {
        Block {
            kind: BlockKind::BlockQuote,
            span: Span::new(start, end),
            children,
        }
    }

    fn paragraph(start: usize, end: usize) -> Block {
        Block {
            kind: BlockKind::Paragraph,
            span: Span::new(start, end),
            children: Vec::new(),
        }
    }

    #[test]
    fn a_lazy_setext_like_line_stays_in_our_definition_title_and_cuts_pulldowns() {
        let (ours, theirs) = trees(NIGHTLY);
        assert_eq!(ours, [quote(0, 30, vec![quote(2, 30, Vec::new())])]);
        assert_eq!(
            theirs,
            [quote(0, 30, vec![quote(2, 30, vec![paragraph(13, 30)])])]
        );
        for text in [
            NIGHTLY,
            "> [b]: /u\n\"multi\n--\nline\"\n",
            "- [b]: /u\n  (multi\n===\nline)\n",
            "> [b]: /u\n> 'multi\n===\n> line'\n",
            "> [b]: /u\n'multi\n===\nline'\nafter\n",
        ] {
            assert!(
                matches!(pulldown_verdict(text), Verdict::Diverge(CLASS)),
                "{text:?}"
            );
        }
    }

    #[test]
    fn only_lazy_setext_like_lines_are_found() {
        let text = "> 'multi\n> ===\n===\n  --\nx\n=-=\n> line'\n";
        let found = lazy_setext_lines(text, Span::new(2, text.len()), &[Anc::Quote]);
        let lines: Vec<&str> = found.iter().map(|l| &text[l.start..l.end]).collect();
        assert_eq!(lines, ["===\n", "  --\n"]);
        assert_eq!(found[0].start, 15);
    }

    #[test]
    fn a_cut_title_under_a_real_underline_is_a_heading_only_in_pulldown() {
        let text = "> [b]: /u\n'multi\n===\n> line'\n> ===\n";
        let (ours, theirs) = trees(text);
        assert_eq!(ours, [quote(0, 35, vec![paragraph(31, 35)])]);
        assert!(matches!(
            theirs[0].children[0].kind,
            BlockKind::Heading { .. }
        ));
        assert!(matches!(pulldown_verdict(text), Verdict::Diverge(CLASS)));
        assert!(!explains(text, &[quote(0, 35, Vec::new())], &theirs));
    }

    #[test]
    fn a_wrong_tree_of_ours_is_still_reported() {
        let (ours, theirs) = trees(NIGHTLY);
        assert!(explains(NIGHTLY, &ours, &theirs));
        for wrong in [
            Vec::new(),
            vec![quote(0, 30, Vec::new())],
            vec![quote(0, 30, vec![quote(2, 30, vec![paragraph(23, 30)])])],
            vec![quote(0, 23, vec![quote(2, 23, Vec::new())])],
        ] {
            assert!(!explains(NIGHTLY, &wrong, &theirs), "{wrong:?}");
        }
    }

    #[test]
    fn a_second_unrecognised_difference_is_still_reported() {
        let (ours, theirs) = trees(NIGHTLY);
        assert!(explains(NIGHTLY, &ours, &theirs));
        for other in [PULLDOWN_WRONG, COMRAK_WRONG] {
            let text = format!("{NIGHTLY}\n{other}");
            let (ours, theirs) = trees(&text);
            assert!(!explains(&text, &ours, &theirs), "{text:?}");
            assert!(matches!(pulldown_verdict(&text), Verdict::Mismatch(_)));
        }
    }

    #[test]
    fn a_cut_destination_is_not_taken_for_a_cut_title() {
        let text = "- [b]:\n===\n";
        let (ours, theirs) = trees(text);
        assert_ne!(ours, theirs);
        assert!(!explains(text, &ours, &theirs));
    }

    #[test]
    fn a_shape_without_the_quirk_is_not_excused() {
        for text in [
            "> > [b]:\n> > x\n> >  'multi\n> > ===\n> > line'\n",
            "[b]: /u\n'multi\n===\nline'\n",
            "> [b]: /u\n'multi\nx\nline'\n",
            "> [b]: /u\n'multi\n=-=\nline'\n",
            "> [b]: /u\nmulti\n===\nline\n",
            "> [b]: /u\n\n'multi\n===\nline'\n",
        ] {
            let (ours, theirs) = trees(text);
            assert_eq!(ours, theirs, "{text:?}");
            assert!(!explains(text, &ours, &theirs), "{text:?}");
            let wrong = [quote(0, text.len(), Vec::new())];
            assert!(!explains(text, &wrong, &theirs), "{text:?}");
        }
    }
}
