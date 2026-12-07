use check_house_rules::{
    APPROVED_UNSAFE, Kind, file_violation, kind, manifest_violation, scan, source_violations,
};

fn lines(path: &str, source: &str) -> Vec<usize> {
    source_violations(path, source)
        .iter()
        .map(|found| {
            let rest = found.strip_prefix(path).expect("names the file");
            let line = rest[1..].split(':').next().expect("names the line");
            line.parse().expect("a line number")
        })
        .collect()
}

#[test]
fn rust_comments_are_found() {
    for source in [
        "// plain",
        "/// doc",
        "//! inner doc",
        "/* block */",
        "/* outer /* nested */ still */",
        "let x = 1; // trailing",
        "#[doc = \"hidden comment\"]",
        "#![doc=\"hidden comment\"]",
        "let c = '\"'; // after a quote character",
        "let c = '\\''; // after an escaped quote",
        "let s = \"\\\"\"; // after an escaped string",
        "let s = r#\"\"#; // after a raw string",
        "fn f<'a>(x: &'a str) {} // after a lifetime",
        "let r#type = 1; // after a raw identifier",
        "// SAFETY: there is no unsafe code here\nlet x = 1;",
        "// SAFETY:\nunsafe {}",
        "/// SAFETY: a doc comment\nunsafe {}",
    ] {
        assert_eq!(lines("src/a.rs", source), [1], "{source}");
    }
}

#[test]
fn rust_text_that_only_looks_like_a_comment_passes() {
    for source in [
        "let s = \"// not /* a comment\";",
        "let s = \"\\\" // still a string\";",
        "let s = r\"C:\\\"; let t = \"// x\";",
        "let s = r#\"quote \" // x\"#;",
        "let s = br##\"a \"# // x\"##;",
        "let c = '/'; let d = '\"'; let s = \"// x\";",
        "let c = b'\\''; let s = \"//\";",
        "// SAFETY: the handles outlive the call.\nunsafe { f() }",
        "#[doc(hidden)]\nfn f() {}",
    ] {
        assert_eq!(lines("src/a.rs", source), [0usize; 0], "{source}");
    }
}

#[test]
fn rust_line_numbers_count_lines_inside_strings_and_blocks() {
    let source = "let s = \"a\nb\";\n/* c\nd */\nlet y = 2; // e\n";
    assert_eq!(lines("src/a.rs", source), [3, 5]);
}

#[test]
fn unsafe_needs_an_approved_file() {
    let source = "#[allow(unsafe_code)]\nfn f() {}\n#![expect( unsafe_code )]\n";
    assert_eq!(lines("crates/strata-vault/src/db/mod.rs", source), [1, 3]);
    assert_eq!(lines(APPROVED_UNSAFE[0], source), [0usize; 0]);
}

#[test]
fn lean_comments_are_found() {
    for source in [
        "-- plain",
        "/- block -/",
        "/-- doc -/",
        "/-! module doc -/",
        "/- outer /- nested -/ still -/",
        "  · -- after a bullet",
        "have h' := 1 -- after a primed name",
        "let c := '\"' -- after a quote character",
        "let s := \"\\\"\" -- after an escaped string",
    ] {
        assert_eq!(lines("lean/A.lean", source), [1], "{source}");
    }
}

#[test]
fn lean_text_that_only_looks_like_a_comment_passes() {
    for source in [
        "\"<!-- c -->\"",
        "\"> --- \".toList = '-' :: '-' :: '-' :: [' ']",
        "let c := '\"'; let s := \"--\"",
        "r#\"a \" -- b\"#",
        "a - -b",
    ] {
        assert_eq!(lines("lean/A.lean", source), [0usize; 0], "{source}");
    }
}

#[test]
fn unfinished_and_compiled_lean_proofs_are_found() {
    for source in [
        "theorem t : True := by sorry",
        "def f : Nat := sorry",
        "theorem t : True := by admit",
        "axiom a : False",
        "theorem t : True := by native_decide",
        "theorem t : True := by decide +native",
        "theorem t : True := sorryAx _",
        "theorem t : True := Lean.ofReduceBool _ _ rfl",
        "theorem t : True := Lean.ofReduceNat _ _ rfl",
        "theorem t : True := Lean.trustCompiler",
    ] {
        assert_eq!(lines("lean/A.lean", source), [1], "{source}");
    }
    for source in [
        "theorem sorry_free : True := by decide +kernel",
        "theorem axiom' : \"sorry native_decide\" = \"\" := h",
        "theorem admitted : True := trivial",
    ] {
        assert_eq!(lines("lean/A.lean", source), [0usize; 0], "{source}");
    }
}

#[test]
fn toml_comments_are_found_outside_strings() {
    assert_eq!(
        lines("Cargo.toml", "# a\nb = 1 # c\nd = \"#e\"\nf = '#g'\n"),
        [1, 2]
    );
    assert_eq!(
        lines("Cargo.toml", "a = \"\"\"\n# b\n\"\"\" # c\nd = '''#\n'''\n"),
        [3]
    );
    assert_eq!(lines("Cargo.toml", "a = \"\\\"#\" # b\n"), [1]);
}

#[test]
fn yaml_comments_are_found_in_yaml_and_in_run_blocks() {
    let source = "# a\nname: b # c\nkey: \"# d\"\nother: e#f\nrun: |\n  # g\n  echo '# h' # i\n  echo don't # j\n";
    assert_eq!(lines(".github/workflows/ci.yml", source), [1, 2, 6, 7, 8]);
    assert_eq!(lines("a.yaml", "# a"), [1]);
}

#[test]
fn shell_comments_are_found() {
    for source in [
        "# a",
        "echo a # b",
        "echo a;# b",
        "x=$(echo \"a\") # b",
        "x=\"$(sed \"s/a/b/\")\" # c",
        "x=\"$(echo a # b\n)\"",
        "cat <<< \"a\" # b",
    ] {
        assert_eq!(lines("tools/a.sh", source), [1], "{source}");
    }
    assert_eq!(lines("tools/a.sh", "#!/bin/sh\n# a\n"), [2]);
    assert_eq!(lines("tools/a.sh", "cat <<-'E'\n# a\n\tE\n# b\n"), [4]);
}

#[test]
fn shell_text_that_only_looks_like_a_comment_passes() {
    for source in [
        "#!/usr/bin/env bash\n",
        "echo '# a' \"# b\" \\# c#d $# ${a#b}",
        "x=\"$(echo \"a # b\") # c\"",
        "cat <<'EOF'\n# a\nEOF\n",
        "awk '\n  # inside a program\n'",
    ] {
        assert_eq!(lines("tools/a.sh", source), [0usize; 0], "{source}");
    }
}

#[test]
fn ignore_file_comments_are_found() {
    assert_eq!(lines(".gitignore", "/target\n# a\nb#c\n"), [2]);
}

#[test]
fn comment_text_is_blanked_and_the_layout_kept() {
    let scan = scan::lean("a -- b\n\"c\" d");
    assert_eq!(scan.code, "a     \n    d");
    assert_eq!(scan.comments.len(), 1);
    assert_eq!(scan.comments[0].text, "-- b");
}

#[test]
fn new_prose_files_are_refused_and_test_data_is_not() {
    for path in [
        "README.md",
        "AGENTS.md",
        "docs/DESIGN.md",
        "crates/strata-text/README.md",
        "notes.txt",
        ".claude/skills/x/SKILL.md",
    ] {
        assert_eq!(kind(path), Kind::Prose, "{path}");
        assert!(file_violation(path).is_some(), "{path}");
    }
    for path in [
        "SPEC.md",
        "tests/fixtures/vault/note.md",
        "crates/strata-parse/tests/data/examples.txt",
        "Cargo.lock",
        "lean/lean-toolchain",
    ] {
        assert_eq!(file_violation(path), None, "{path}");
    }
}

#[test]
fn files_of_an_unknown_kind_are_refused() {
    for path in [
        ".cursor/rules/a.mdc",
        ".cursorrules",
        "tools/a.py",
        "Makefile",
    ] {
        assert_eq!(kind(path), Kind::Unknown, "{path}");
        assert!(file_violation(path).is_some(), "{path}");
    }
}

#[test]
fn a_crate_without_the_workspace_lints_is_reported() {
    let good = "[package]\nname = \"a\"\n\n[lints]\nworkspace = true\n";
    assert_eq!(manifest_violation("Cargo.toml", good), None);
    assert_eq!(manifest_violation("Cargo.toml", "[workspace]\n"), None);
    for bad in [
        "[package]\nname = \"a\"\n",
        "[package]\nname = \"a\"\n[lints]\nworkspace = false\n",
        "[package]\nname = \"a\"\n[lints]\n[dependencies]\nworkspace = true\n",
    ] {
        assert!(manifest_violation("Cargo.toml", bad).is_some(), "{bad}");
    }
}
