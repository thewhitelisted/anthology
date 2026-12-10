mod cases;
mod examples;
mod lean_diff;
mod parser;
mod properties;
mod session;
mod speed;

#[path = "../../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "every destination of up to 4 bytes over a . / \\ # % 2 F E : w, and every sequence of up to \
         2 larger pieces (names, escapes, percent escapes, www., schemes, NFC and NFD, bytes that \
         are not UTF-8); up to 5 bytes and 3 pieces against the Lean model",
        "small_cases_have_the_answers_recorded_from_the_lean_model",
    ),
    (
        "every name of up to 3 bytes at the edges of UTF-8 (overlong forms, surrogates, values above \
         U+10FFFF, characters cut short), and of up to 4 of the main ones, as a file, a folder and \
         outside the vault; up to 4 and 6 bytes and every pair of bytes against the Lean model",
        "small_cases_have_the_answers_recorded_from_the_lean_model",
    ),
    (
        "such a name beside a file or a folder that has U+FFFD in place of the bytes that are not \
         UTF-8",
        "a_dead_link_with_bytes_that_are_not_utf8_never_follows_a_file_named_with_u_fffd",
    ),
    (
        "control characters in the part after #",
        "a_fragment_taken_into_angle_brackets_is_closed",
    ),
    (
        "every rename of every vault of one or two files over six paths, swaps and overwritten files \
         included, with one file hidden before or after, on both kinds of volume; three files \
         against the Lean model",
        "small_cases_have_the_answers_recorded_from_the_lean_model",
    ),
    (
        "folder renames into, out of and over one another, respelled, and with a file arriving in the \
         old or the new folder in the same batch",
        "small_cases_have_the_answers_recorded_from_the_lean_model",
    ),
    (
        "Undo after nothing, after notes were edited, deleted, evicted, dropped from the index or \
         created, after an old path or folder name was taken, and when files come back hidden",
        "small_cases_have_the_answers_recorded_from_the_lean_model",
    ),
    (
        "random vaults with accented, NFD, folded and reserved names, hidden files, outdated, \
         unindexed and online-only notes, downloads, and spans that do not fit the text",
        "lean_links_model_matches_rust",
    ),
    (
        "each worked example of lean/AnthologyLinks/Examples.lean",
        "undo_restores_a_captured_dangling_link",
    ),
    (
        "a destination alone on a line, beside math, code, HTML, tokens, tags, lists, quotes, \
         headings, frontmatter and link definitions, opened or closed or neither",
        "pairs_of_surroundings_keep_their_parse",
    ),
    (
        "new names with ) ( $ ` -- \" ' > < ] \\ and names that read as HTML once in < >",
        "pairs_of_surroundings_keep_their_parse",
    ),
    (
        "LF, CRLF and CR line endings, text of many bytes a character, empty text",
        "parser_spans_are_what_the_model_assumes",
    ),
    (
        "10,000 notes, 200 links into one of them",
        "a_rename_in_a_large_vault_looks_only_at_the_notes_it_concerns",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let sources = [
        include_str!("examples.rs"),
        include_str!("lean_diff.rs"),
        include_str!("parser.rs"),
        include_str!("properties.rs"),
        include_str!("speed.rs"),
    ];
    for (_, test) in INPUT_SPACE {
        let name = format!("fn {test}(");
        assert!(sources.iter().any(|s| s.contains(&name)), "{test}");
    }
}
