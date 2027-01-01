pub struct Job {
    pub key: &'static str,
    pub name: &'static str,
    pub draft_name: Option<&'static str>,
    pub keys: &'static str,
    pub steps: &'static [&'static str],
}

impl Job {
    pub fn yaml_name(&self) -> String {
        match self.draft_name {
            None => self.name.to_owned(),
            Some(draft) => format!(
                "${{{{ github.event.pull_request.draft && '{draft}' || '{}' }}}}",
                self.name
            ),
        }
    }
}

pub const LINUX_CLIPPY: &str = "run: >-\n  cargo clippy -p anthology-parse -p anthology-math \
     -p anthology-vim -p anthology-layout -p test-knobs -p anthology-text -p anthology-git \
     -p lake-build -p long-run --all-targets --locked -- -D warnings";

pub const LINUX_TESTS: &str = "run: >-\n  cargo test -p anthology-parse -p anthology-math \
     -p anthology-vim -p anthology-layout -p test-knobs -p anthology-text -p anthology-git \
     -p lake-build -p long-run --locked";

pub const MACOS_CLIPPY: &str = "run: >-\n  cargo clippy --workspace --exclude anthology-parse \
     --exclude anthology-math --exclude anthology-vim --exclude anthology-layout \
     --exclude test-knobs --exclude check-house-rules --exclude check-layering \
     --all-targets --locked -- -D warnings";

pub const MACOS_TESTS: &str = "run: >-\n  cargo test --workspace --exclude anthology-parse \
     --exclude anthology-math --exclude anthology-vim --exclude anthology-layout \
     --exclude test-knobs --exclude check-house-rules --exclude check-layering --locked";

pub const NIGHTLY_MACOS_KEYS: &str = "needs: seed\nruns-on: macos-latest";

pub const NIGHTLY_PORTABLE_KEYS: &str = "if: ${{ !cancelled() && (steps.links.outcome == 'success' \
     || steps.links.outcome == 'failure') }}\n\
     run: >-\n  cargo run --locked --release -p long-run -- portable -- \
     test --release --locked --no-fail-fast";

pub const HOUSE_RULES_TESTS: &str = "run: cargo test -p check-house-rules --locked";

pub const LAYERING_TESTS: &str = "run: cargo test -p check-layering --locked";

pub const FAST_CLIPPY: &str = "run: cargo clippy -p check-house-rules -p check-layering --all-targets \
     --locked -- -D warnings";

pub const LINUX_KEYS: &str = "runs-on: ubuntu-latest";

pub const MACOS_KEYS: &str = "runs-on: macos-latest\nneeds: same-tree\nif: >-\n  !cancelled() \
     && (github.event_name != 'pull_request' || !github.event.pull_request.draft) \
     && needs.same-tree.outputs.proved != 'true'";

pub const REPEAT_KEYS: &str = "runs-on: ubuntu-latest\nneeds: gate\nif: always()";

pub const REPEAT_STEP: &str = "run: test \"${{ needs.gate.result }}\" = success";

pub const REQUIRED_JOBS: &[Job] = &[
    Job {
        key: "fast",
        name: "Fast checks",
        draft_name: None,
        keys: LINUX_KEYS,
        steps: &[
            "run: cargo run --locked -p check-house-rules -- --pr-check",
            "run: cargo fmt --all --check",
            HOUSE_RULES_TESTS,
            LAYERING_TESTS,
            FAST_CLIPPY,
        ],
    },
    Job {
        key: "rust-linux",
        name: "Rust on Linux",
        draft_name: None,
        keys: LINUX_KEYS,
        steps: &[LINUX_CLIPPY, LINUX_TESTS],
    },
    Job {
        key: "rust-lean-linux",
        name: "Rust-Lean on Linux",
        draft_name: None,
        keys: LINUX_KEYS,
        steps: &["run: cargo run --locked -p check-house-rules -- --compare linux"],
    },
    Job {
        key: "same-tree",
        name: "Same tree",
        draft_name: None,
        keys: "runs-on: ubuntu-latest\n\
               if: github.event_name == 'push' && github.ref == 'refs/heads/main'\n\
               permissions:\n  actions: read\n  contents: read\n\
               outputs:\n  proved: ${{ steps.proof.outputs.proved }}",
        steps: &[
            "run: cargo run --locked -p check-house-rules -- --same-tree\n\
                  env:\n  GH_TOKEN: ${{ github.token }}",
        ],
    },
    Job {
        key: "rust-macos",
        name: "Rust on macOS",
        draft_name: None,
        keys: MACOS_KEYS,
        steps: &[MACOS_CLIPPY, MACOS_TESTS],
    },
    Job {
        key: "rust-lean-macos",
        name: "Rust-Lean on macOS",
        draft_name: None,
        keys: MACOS_KEYS,
        steps: &["run: cargo run --locked -p check-house-rules -- --compare macos"],
    },
    Job {
        key: "lean",
        name: "Lean",
        draft_name: None,
        keys: LINUX_KEYS,
        steps: &[
            "run: lake build\nworking-directory: lean",
            "run: tools/lean-audit.sh",
        ],
    },
    Job {
        key: "gate",
        name: "Merge gate",
        draft_name: Some("Draft checks"),
        keys: "runs-on: ubuntu-latest\nif: always()\nneeds: [fast, rust-linux, rust-lean-linux, \
               lean, same-tree, rust-macos, rust-lean-macos]",
        steps: &[
            "run: cargo run --locked -p check-house-rules -- --merge-gate\n\
                  env:\n  NEEDS: ${{ toJSON(needs) }}",
        ],
    },
    Job {
        key: "rust",
        name: "Rust",
        draft_name: Some("Draft checks (Rust)"),
        keys: REPEAT_KEYS,
        steps: &[REPEAT_STEP],
    },
    Job {
        key: "rust-lean",
        name: "Rust-Lean",
        draft_name: Some("Draft checks (Rust-Lean)"),
        keys: REPEAT_KEYS,
        steps: &[REPEAT_STEP],
    },
];

pub const HEADER: &str = "run-name: \"${{ github.event_name == 'pull_request' && \
     format('{0} [tested {1}]', github.event.pull_request.title, github.sha) || '' }}\"\n\
     permissions:\n  contents: read\n\
     concurrency:\n  \
     group: ${{ github.workflow }}-${{ github.ref }}${{ (github.ref == 'refs/heads/main' \
     || github.run_attempt > 1) && format('-{0}', github.run_id) || '' }}\n  \
     cancel-in-progress: ${{ github.ref != 'refs/heads/main' }}\n";

pub const RETRY_HEADER: &str = "on:\n  workflow_run:\n    workflows: [CI]\n    types: [completed]\n\
     permissions: {}\n\
     concurrency:\n  group: retry-${{ github.event.workflow_run.id }}\n  \
     cancel-in-progress: false\n";

pub const RETRY_JOB: Job = Job {
    key: "retry",
    name: "Retry dropped macOS jobs",
    draft_name: None,
    keys: "runs-on: ubuntu-latest\nif: >-\n  \
           github.event.workflow_run.conclusion == 'failure' \
           && github.event.workflow_run.run_attempt == 1 \
           && github.event.workflow_run.head_repository.full_name == github.repository\n\
           permissions:\n  actions: write\n  checks: read\n  contents: read",
    steps: &[
        "uses: actions/checkout@v4\nwith:\n  persist-credentials: false",
        "run: cargo build --locked -p check-house-rules",
        "run: target/debug/check-house-rules --retry-dropped \"$RUN\"\n\
         env:\n  GH_TOKEN: ${{ github.token }}\n  RUN: ${{ github.event.workflow_run.id }}",
    ],
};
