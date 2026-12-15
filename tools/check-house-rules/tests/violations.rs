use check_house_rules::{
    Kind, LINT_EXCEPTIONS, file_violation, kind, manifest_violation, repository_root, scan,
    source_violations,
};

const UNSAFE_FILE: &str = "crates/anthology-vault/src/disk_guard.rs";
const OTHER_FILE: &str = "crates/anthology-vault/src/dates.rs";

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
        "#[cfg_attr(all(), doc = \"hidden comment\")]",
        "#[doc = include_str!(\"a\")]",
        "// SAFETY: there is no unsafe code here\nlet x = 1;",
        "// SAFETY:\nunsafe {}",
        "/// SAFETY: a doc comment\nunsafe {}",
        "let x = 1; // SAFETY: not above the code\nunsafe {}",
        "// plain\n// SAFETY: the reason comes second\nunsafe {}",
        "// SAFETY: an attribute, but no unsafe code\n#[inline]\nfn f() {}",
    ] {
        assert_eq!(lines(UNSAFE_FILE, source), [1], "{source}");
    }
    let after = "// SAFETY: a\nunsafe { f() } // b\n// c\n\n// d\nunsafe { g() }\n";
    assert_eq!(lines(UNSAFE_FILE, after), [2, 3, 5]);
}

#[test]
fn comment_violation_includes_pr_escalation_hint() {
    let found = source_violations(OTHER_FILE, "// workaround\nlet x = 1;\n");
    assert_eq!(found.len(), 1);
    assert!(
        found[0].contains(
            "If a non-obvious OS/UI workaround genuinely cannot be expressed in a name, type, or \
             test, surface it in `## Decisions & Risks` on the PR to ask the owner."
        ),
        "{}",
        found[0]
    );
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
        "// SAFETY: the handles outlive\n// the call.\nunsafe { f() }",
        "// SAFETY: the caller keeps the handle.\n#[inline]\nunsafe fn f() {}",
        "#[doc(hidden)]\nfn f() {}",
    ] {
        assert_eq!(lines(UNSAFE_FILE, source), [0usize; 0], "{source}");
    }
}

#[test]
fn rust_line_numbers_count_lines_inside_strings_and_blocks() {
    let source = "let s = \"a\nb\";\n/* c\nd */\nlet y = 2; // e\n";
    assert_eq!(lines("src/a.rs", source), [3, 5]);
}

#[test]
fn unsafe_needs_an_approved_file() {
    let source = "fn f() {\n    // SAFETY: a reason.\n    unsafe { g() }\n}\n\
                  #[unsafe(no_mangle)]\nunsafe fn h() {}\nlet unsafe_code = \"unsafe\";\n";
    assert_eq!(lines(OTHER_FILE, source), [3, 5, 6]);
    assert_eq!(lines(UNSAFE_FILE, source), [0usize; 0]);
}

#[test]
fn guarded_lints_are_switched_off_only_in_approved_files() {
    for lint in [
        "unsafe_code",
        "clippy::disallowed_methods",
        "clippy::disallowed_types",
        "clippy::style",
        "clippy::all",
        "warnings",
    ] {
        for source in [
            format!("#[allow({lint})]"),
            format!("#![expect( {lint} )]"),
            format!("#[cfg_attr(test, allow(dead_code, {lint}))]"),
            format!("#[allow(\n    dead_code,\n    {lint},\n)]"),
        ] {
            assert_eq!(lines(OTHER_FILE, &source), [1], "{source}");
        }
    }
    for source in [
        "#[allow(dead_code)]",
        "#[deny(unsafe_code)]",
        "let warnings = x.expect(\"all\");",
    ] {
        assert_eq!(lines(OTHER_FILE, source), [0usize; 0], "{source}");
    }
    for (path, lint) in LINT_EXCEPTIONS {
        let source = format!("#[allow({lint})]");
        assert_eq!(lines(path, &source), [0usize; 0], "{source}");
    }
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
        "theorem t : True := by decide+native",
        "theorem t : True := by decide (config := { native := true })",
        "set_option debug.skipKernelTC true",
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
        "x=$((1<<4)) # b",
        "x='a # in a string too, so that none can be missed'",
    ] {
        assert_eq!(lines("tools/a.sh", source), [1], "{source}");
    }
    assert_eq!(lines("tools/a.sh", "#!/bin/sh\n# a\n"), [2]);
    assert_eq!(lines("tools/a.sh", "cat <<-'E'\n# a\n\tE\n# b\n"), [2, 4]);
}

#[test]
fn shell_text_that_only_looks_like_a_comment_passes() {
    for source in [
        "#!/usr/bin/env bash\n",
        "echo '# a' \"# b\" \\# c#d $# ${a#b}",
        "printf '#print axioms %s\\n' a",
    ] {
        assert_eq!(lines("tools/a.sh", source), [0usize; 0], "{source}");
    }
}

#[test]
fn a_refused_shell_line_is_not_called_a_comment() {
    let found = source_violations("tools/a.sh", "echo \"see issue #42\"\n");
    assert_eq!(found.len(), 1);
    assert!(found[0].starts_with("tools/a.sh:1: \"#42\\\"\" starts with `#`."));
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
        "crates/anthology-text/README.md",
        "notes.txt",
        ".claude/skills/x/SKILL.md",
        "tests/README.md",
        "crates/anthology-vault/tests/NOTES.md",
        "crates/anthology-vault/tests/support/notes.txt",
        "docs/data/notes.md",
    ] {
        assert_eq!(kind(path), Kind::Prose, "{path}");
        assert!(file_violation(path).is_some(), "{path}");
    }
    for path in [
        "SPEC.md",
        "tests/fixtures/vault/note.md",
        "tests/fixtures/vault/photo.png",
        "crates/anthology-vault/tests/data/old.sqlite",
        "crates/anthology-parse/tests/data/examples.txt",
        "Cargo.lock",
        "lean/lean-toolchain",
    ] {
        assert_eq!(file_violation(path), None, "{path}");
    }
}

#[test]
fn test_data_may_have_comments_and_test_code_may_not() {
    for path in [
        "tests/fixtures/vault/.gitignore",
        "crates/anthology-vault/tests/data/vault/.gitignore",
        "tests/fixtures/settings.toml",
        "tests/fixtures/settings.yml",
    ] {
        assert_eq!(lines(path, "# a\n"), [0usize; 0], "{path}");
        assert_eq!(file_violation(path), None, "{path}");
    }
    assert_eq!(lines("tests/fixtures/a.rs", "// a\n"), [1]);
    assert_eq!(lines("tests/fixtures/a.lean", "-- a\n"), [1]);
    assert_eq!(lines("tests/fixtures/a.sh", "# a\n"), [1]);
    assert_eq!(
        lines("crates/anthology-vault/tests/.gitignore", "# a\n"),
        [1]
    );
}

#[test]
fn another_workflow_may_have_conditions_and_its_own_triggers() {
    let path = ".github/workflows/nightly.yml";
    let nightly = "name: Nightly\non:\n  schedule:\n    - cron: \"0 3 * * *\"\njobs:\n  soak:\n    \
                   if: github.repository_owner == 'x'\n    steps:\n      - run: cargo test\n        \
                   continue-on-error: true\n      - run: echo\n        if: failure()\n";
    assert_eq!(file_violation(path), None);
    assert_eq!(lines(path, nightly), [0usize; 0]);
}

#[test]
fn cargo_settings_that_can_switch_off_lints_are_refused() {
    for path in [
        ".cargo/config.toml",
        ".cargo/config",
        "crates/anthology-vault/.cargo/config.toml",
    ] {
        assert!(file_violation(path).is_some(), "{path}");
    }
}

#[test]
fn only_the_root_clippy_settings_are_allowed() {
    assert_eq!(file_violation("clippy.toml"), None);
    for path in [".clippy.toml", "crates/anthology-vault/clippy.toml"] {
        assert!(file_violation(path).is_some(), "{path}");
    }
}

#[test]
fn files_of_an_unknown_kind_are_refused() {
    for path in [
        ".cursor/rules/a.mdc",
        ".cursorrules",
        "tools/a.py",
        "Makefile",
        "docs/logo.svg",
        "crates/anthology-app/logo.png",
    ] {
        assert_eq!(kind(path), Kind::Unknown, "{path}");
        assert!(file_violation(path).is_some(), "{path}");
    }
}

#[test]
fn app_brand_assets_are_allowed_without_comment_scanning() {
    for path in [
        "crates/anthology-app/assets/brand/macos/Anthology.icns",
        "crates/anthology-app/assets/brand/macos/AppIcon.iconset/icon_128x128.png",
        "crates/anthology-app/assets/brand/svg/Anthology symbol.svg",
        "crates/anthology-app/assets/brand/web/favicon.ico",
    ] {
        assert_eq!(kind(path), Kind::NoComments, "{path}");
        assert_eq!(file_violation(path), None, "{path}");
        assert_eq!(
            source_violations(path, "<!-- comment -->"),
            Vec::<String>::new()
        );
    }
    assert_eq!(
        kind("crates/anthology-app/assets/brand/script.rs"),
        Kind::Rust
    );
}

#[test]
fn bundled_fonts_and_their_licence_are_allowed_only_in_the_app_fonts_folder() {
    for path in [
        "crates/anthology-app/assets/fonts/SourceSerif4-Regular.otf",
        "crates/anthology-app/assets/fonts/LICENSE-OFL",
    ] {
        assert_eq!(kind(path), Kind::NoComments, "{path}");
        assert_eq!(file_violation(path), None, "{path}");
    }
    for path in [
        "crates/anthology-app/assets/brand/SourceSerif4-Regular.otf",
        "crates/anthology-app/assets/fonts/SourceSerif4-Regular.ttf",
        "crates/anthology-app/assets/fonts/OFL",
        "crates/anthology-app/LICENSE-OFL",
    ] {
        assert_eq!(kind(path), Kind::Unknown, "{path}");
        assert!(file_violation(path).is_some(), "{path}");
    }
    assert_eq!(
        kind("crates/anthology-app/assets/fonts/OFL.txt"),
        Kind::Prose
    );
    assert!(file_violation("crates/anthology-app/assets/fonts/OFL.txt").is_some());
}

#[test]
fn a_crate_without_the_workspace_lints_is_reported() {
    let path = "crates/a/Cargo.toml";
    let good = "[package]\nname = \"a\"\n\n[lints]\nworkspace = true\n";
    assert_eq!(manifest_violation(path, good), None);
    for bad in [
        "[package]\nname = \"a\"\n",
        "[package]\nname = \"a\"\n[lints]\nworkspace = false\n",
        "[package]\nname = \"a\"\n[lints]\n[dependencies]\nworkspace = true\n",
    ] {
        assert!(manifest_violation(path, bad).is_some(), "{bad}");
    }
}

#[test]
fn changed_workspace_lint_levels_are_reported() {
    let good = std::fs::read_to_string(repository_root().join("Cargo.toml")).expect("readable");
    assert_eq!(manifest_violation("Cargo.toml", &good), None);
    for (from, to) in [
        ("unsafe_code = \"deny\"", "unsafe_code = \"allow\""),
        ("todo = \"forbid\"\n", ""),
        ("todo = \"forbid\"", "todo = \"deny\""),
        ("unwrap_used = \"forbid\"", "unwrap_used = \"warn\""),
        (
            "unimplemented = \"forbid\"\n",
            "unimplemented = \"forbid\"\nrestriction = { level = \"allow\", priority = 1 }\n",
        ),
    ] {
        assert!(good.contains(from), "{from}");
        let bad = good.replace(from, to);
        assert!(manifest_violation("Cargo.toml", &bad).is_some(), "{to}");
    }
}
