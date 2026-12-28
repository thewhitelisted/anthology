use std::env::{self, VarError};
use std::ffi::OsString;
use std::fmt::Display;
use std::str::FromStr;

use proptest::test_runner::{Config, RngSeed};

pub const SEED: &str = "ANTHOLOGY_SEED";
pub const SCALE: &str = "ANTHOLOGY_SCALE";
pub const PROPTEST_CASES: &str = "PROPTEST_CASES";
pub const PROPTEST_RNG_SEED: &str = "PROPTEST_RNG_SEED";

pub const KNOBS: &[&str] = &[
    "ANTHOLOGY_CASES",
    "ANTHOLOGY_CHECK_DEPTH",
    "ANTHOLOGY_EXHAUSTIVE_LINES",
    "ANTHOLOGY_EXHAUSTIVE_REPARSE_LINES",
    "ANTHOLOGY_EXPLORE",
    "ANTHOLOGY_FEW_OPEN_FILES",
    "ANTHOLOGY_GATE_B_CHUNK",
    "ANTHOLOGY_GATE_B_LINES",
    "ANTHOLOGY_LAKE_BUILD_CHILD",
    "ANTHOLOGY_LINKS_CASES",
    "ANTHOLOGY_LINKS_SIZE",
    "ANTHOLOGY_MIRROR_DEPTH",
    "ANTHOLOGY_REDUCED_MOTION",
    SCALE,
    SEED,
    "ANTHOLOGY_SURVEY",
    "ANTHOLOGY_TEST_TMP",
    "ANTHOLOGY_THREADS",
    "ANTHOLOGY_WATCH_CASES",
    "ANTHOLOGY_WATCH_RESPELL_CASES",
    "ANTHOLOGY_WATCH_RUNS",
];

pub const ENDINGS: &[&str] = &[
    "_CHECK_DEPTH",
    "_EXHAUSTIVE_LINES",
    "_EXHAUSTIVE_REPARSE_LINES",
    "_FEW_OPEN_FILES",
    "_GATE_B_CHUNK",
    "_GATE_B_LINES",
    "_LAKE_BUILD_CHILD",
    "_LINKS_CASES",
    "_LINKS_SIZE",
    "_MIRROR_DEPTH",
    "_REDUCED_MOTION",
    "_WATCH_CASES",
    "_WATCH_RESPELL_CASES",
    "_WATCH_RUNS",
];

pub const GENERIC_ENDINGS: &[&str] = &[
    "_CASES",
    "_EXPLORE",
    "_SCALE",
    "_SEED",
    "_SURVEY",
    "_TEST_TMP",
    "_THREADS",
];

pub const FIXED_SEED: u64 = 20_261_207;

pub fn unknown_knobs(names: impl IntoIterator<Item = OsString>) -> Vec<String> {
    let mut unknown: Vec<String> = names
        .into_iter()
        .map(|name| name.to_string_lossy().into_owned())
        .filter_map(|name| {
            if name.starts_with("ANTHOLOGY_") {
                (!KNOBS.contains(&name.as_str()))
                    .then(|| format!("{name}: no test reads it; the knobs are {KNOBS:?}"))
            } else {
                ENDINGS
                    .iter()
                    .find(|ending| name.ends_with(*ending))
                    .map(|ending| {
                        format!(
                            "{name}: ends like the knob ANTHOLOGY{ending}, and no test reads \
                             it under any other name"
                        )
                    })
            }
        })
        .collect();
    unknown.sort();
    unknown
}

pub fn check() {
    let unknown = unknown_knobs(env::vars_os().map(|(name, _)| name));
    assert!(
        unknown.is_empty(),
        "unknown test knobs are set, so the run would not be the one asked for:\n{}",
        unknown.join("\n")
    );
}

pub fn parse<T>(name: &str, value: Result<String, VarError>) -> Option<T>
where
    T: FromStr,
    T::Err: Display,
{
    match value {
        Err(VarError::NotPresent) => None,
        Ok(text) => Some(
            text.parse()
                .unwrap_or_else(|error| panic!("{name}={text:?} is not a number: {error}")),
        ),
        Err(error) => panic!("{name} is not a number: {error}"),
    }
}

fn read<T>(name: &str) -> Option<T>
where
    T: FromStr,
    T::Err: Display,
{
    check();
    parse(name, env::var(name))
}

pub fn seed() -> Option<u64> {
    read(SEED)
}

pub fn scale_from(asked: Option<u32>) -> u32 {
    match asked {
        None => 1,
        Some(0) => panic!("{SCALE}=0 would run no cases; it is 1 or more"),
        Some(scale) => scale,
    }
}

pub fn scaled_by(default: usize, scale: u32) -> usize {
    let scale = usize::try_from(scale).expect("a u32 fits in usize on every supported target");
    default
        .checked_mul(scale)
        .unwrap_or_else(|| panic!("{default} cases times {SCALE}={scale} is too many"))
}

pub fn scaled(default: usize) -> usize {
    scaled_by(default, scale_from(read(SCALE)))
}

fn known(name: &str) {
    assert!(KNOBS.contains(&name), "{name} is not in KNOBS");
}

pub fn some_cases(name: &str, cases: usize) -> usize {
    if cases == 0 {
        panic!("{name}=0 would run no cases; it is 1 or more");
    }
    cases
}

pub fn count(name: &str, default: usize) -> usize {
    known(name);
    match read(name) {
        Some(cases) => some_cases(name, cases),
        None => scaled(default),
    }
}

pub fn value<T>(name: &str) -> Option<T>
where
    T: FromStr,
    T::Err: Display,
{
    known(name);
    read(name)
}

pub fn text(name: &str) -> Option<String> {
    known(name);
    check();
    match env::var(name) {
        Ok(text) => Some(text),
        Err(VarError::NotPresent) => None,
        Err(error) => panic!("{name} is not text: {error}"),
    }
}

pub fn os(name: &str) -> Option<OsString> {
    known(name);
    check();
    env::var_os(name)
}

pub fn mixed(default: u64, seed: Option<u64>) -> u64 {
    let Some(seed) = seed else {
        return default;
    };
    let mut z = (default ^ seed).wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (z ^ (z >> 31)) | 1
}

pub fn generator_seed(default: u64) -> u64 {
    mixed(default, seed())
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Knobs {
    pub seed: Option<u64>,
    pub scale: Option<u32>,
    pub proptest_cases: Option<u32>,
    pub proptest_seed: Option<u64>,
}

impl Knobs {
    pub fn from_env() -> Knobs {
        Knobs {
            seed: read(SEED),
            scale: read(SCALE),
            proptest_cases: read(PROPTEST_CASES),
            proptest_seed: read(PROPTEST_RNG_SEED),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cases {
    Scaled(u32),
    Exactly(u32),
}

pub fn config_with(base: Config, knobs: Knobs, cases: Cases, replay_failures: bool) -> Config {
    let rng_seed = match (knobs.seed, knobs.proptest_seed) {
        (Some(ours), Some(theirs)) if ours != theirs => {
            panic!("{SEED}={ours} and {PROPTEST_RNG_SEED}={theirs} differ: set one, or both alike")
        }
        (Some(seed), _) | (None, Some(seed)) => RngSeed::Fixed(seed),
        (None, None) => RngSeed::Fixed(FIXED_SEED),
    };
    let cases = match (cases, knobs.proptest_cases, knobs.scale) {
        (Cases::Exactly(0), _, _) => panic!("a proptest of exactly 0 cases runs nothing"),
        (Cases::Exactly(cases), _, _) => cases,
        (Cases::Scaled(_), Some(_), Some(_)) => {
            panic!("{PROPTEST_CASES} and {SCALE} are both set: set one")
        }
        (Cases::Scaled(_), Some(0), None) => {
            panic!("{PROPTEST_CASES}=0 would run no cases; it is 1 or more")
        }
        (Cases::Scaled(_), Some(cases), None) => cases,
        (Cases::Scaled(in_ci), None, scale) => {
            let scaled = scaled_by(in_ci as usize, scale_from(scale));
            u32::try_from(scaled).unwrap_or_else(|_| panic!("{scaled} cases do not fit proptest"))
        }
    };
    let failure_persistence = if replay_failures {
        base.failure_persistence.clone()
    } else {
        None
    };
    Config {
        cases,
        rng_seed,
        failure_persistence,
        ..base
    }
}

pub fn cases(in_ci: u32) -> Config {
    config_with(
        Config::default(),
        Knobs::from_env(),
        Cases::Scaled(in_ci),
        false,
    )
}

pub fn cases_replaying_failures(in_ci: u32) -> Config {
    config_with(
        Config::default(),
        Knobs::from_env(),
        Cases::Scaled(in_ci),
        true,
    )
}

pub fn exactly(cases: u32) -> Config {
    config_with(
        Config::default(),
        Knobs::from_env(),
        Cases::Exactly(cases),
        false,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(names: &[&str]) -> Vec<OsString> {
        names.iter().map(OsString::from).collect()
    }

    #[test]
    fn every_known_knob_and_every_other_variable_passes() {
        let mut all = names(KNOBS);
        all.extend(names(&[
            "PATH",
            "PROPTEST_CASES",
            "ANTHOLOGY",
            "anthology_seed",
        ]));
        assert_eq!(unknown_knobs(all), [""; 0]);
    }

    #[test]
    fn a_mistyped_knob_is_named() {
        let found = unknown_knobs(names(&[
            "ANTHOLOGY_LINK_CASES",
            "ANTHOLOGY_LINKS_CASES",
            "ANTHOLOGY_",
        ]));
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(found[0].starts_with("ANTHOLOGY_: no test reads it"));
        assert!(found[1].starts_with("ANTHOLOGY_LINK_CASES: no test reads it"));
    }

    #[test]
    fn a_knob_under_another_prefix_is_named() {
        let found = unknown_knobs(names(&[
            "OTHER_LINKS_SIZE",
            "X_WATCH_RESPELL_CASES",
            "_CHECK_DEPTH",
            "LINKS_SIZE",
            "OTHER_SEED",
            "OTHER_LINKS_SIZES",
        ]));
        assert_eq!(
            found,
            [
                "OTHER_LINKS_SIZE: ends like the knob ANTHOLOGY_LINKS_SIZE, and no test reads it \
                 under any other name",
                "X_WATCH_RESPELL_CASES: ends like the knob ANTHOLOGY_WATCH_RESPELL_CASES, and no \
                 test reads it under any other name",
                "_CHECK_DEPTH: ends like the knob ANTHOLOGY_CHECK_DEPTH, and no test reads it \
                 under any other name",
            ]
        );
    }

    #[test]
    fn every_knob_ending_is_matched_only_if_it_is_distinctive() {
        let mut endings: Vec<&str> = ENDINGS.iter().chain(GENERIC_ENDINGS).copied().collect();
        endings.sort_unstable();
        let mut from_knobs: Vec<&str> = KNOBS
            .iter()
            .map(|knob| {
                knob.strip_prefix("ANTHOLOGY")
                    .expect("every knob is ANTHOLOGY_")
            })
            .collect();
        from_knobs.sort_unstable();
        assert_eq!(endings, from_knobs);
        for ending in ENDINGS {
            assert!(ending.matches('_').count() >= 2, "{ending} is one word");
            assert!(!GENERIC_ENDINGS.contains(ending), "{ending}");
        }
    }

    #[test]
    fn a_generic_ending_under_another_prefix_passes() {
        let found = unknown_knobs(names(&[
            "OTHER_CASES",
            "OTHER_EXPLORE",
            "OTHER_SCALE",
            "OTHER_SEED",
            "OTHER_SURVEY",
            "OTHER_TEST_TMP",
            "OTHER_THREADS",
            "CI_TEST_TMP",
            "BAZEL_TEST_TMP",
        ]));
        assert_eq!(found, [""; 0]);
    }

    #[test]
    fn realistic_unrelated_variables_pass() {
        let found = unknown_knobs(names(&[
            "PATH",
            "HOME",
            "USER",
            "LOGNAME",
            "SHELL",
            "SHLVL",
            "PWD",
            "OLDPWD",
            "LANG",
            "LC_ALL",
            "TERM",
            "TERM_PROGRAM",
            "TERM_PROGRAM_VERSION",
            "TERMINFO",
            "COLORTERM",
            "TMPDIR",
            "TMP",
            "TEMP",
            "MANPATH",
            "EDITOR",
            "GIT_EDITOR",
            "SSH_AUTH_SOCK",
            "COMMAND_MODE",
            "XPC_FLAGS",
            "XPC_SERVICE_NAME",
            "__CF_USER_TEXT_ENCODING",
            "__CFBundleIdentifier",
            "OSLogRateLimit",
            "NVM_DIR",
            "NVM_BIN",
            "NVM_INC",
            "OPAM_SWITCH_PREFIX",
            "XDG_CONFIG_HOME",
            "XDG_CACHE_HOME",
            "XDG_DATA_HOME",
            "XDG_STATE_HOME",
            "XDG_DATA_DIRS",
            "XDG_CONFIG_DIRS",
            "XDG_RUNTIME_DIR",
            "HOMEBREW_PREFIX",
            "HOMEBREW_CELLAR",
            "HOMEBREW_REPOSITORY",
            "HOMEBREW_NO_AUTO_UPDATE",
            "HOMEBREW_CLEANUP_PERIODIC_FULL_DAYS",
            "CARGO",
            "CARGO_HOME",
            "CARGO_TARGET_DIR",
            "CARGO_TARGET_TMPDIR",
            "CARGO_TERM_COLOR",
            "CARGO_INCREMENTAL",
            "CARGO_BUILD_JOBS",
            "CARGO_MANIFEST_DIR",
            "CARGO_MANIFEST_PATH",
            "CARGO_PKG_NAME",
            "CARGO_PKG_VERSION",
            "CARGO_CRATE_NAME",
            "CARGO_PRIMARY_PACKAGE",
            "CARGO_BIN_EXE_long-run",
            "CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS",
            "CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS",
            "CARGO_REGISTRIES_CRATES_IO_PROTOCOL",
            "RUSTC",
            "RUSTDOC",
            "RUSTC_WRAPPER",
            "RUSTFLAGS",
            "RUSTDOCFLAGS",
            "RUSTUP_HOME",
            "RUSTUP_TOOLCHAIN",
            "RUST_BACKTRACE",
            "RUST_LOG",
            "RUST_MIN_STACK",
            "RUST_TEST_THREADS",
            "RUST_TEST_NOCAPTURE",
            "PROPTEST_CASES",
            "PROPTEST_RNG_SEED",
            "PROPTEST_RNG_ALGORITHM",
            "PROPTEST_MAX_SHRINK_ITERS",
            "PROPTEST_MAX_SHRINK_TIME",
            "PROPTEST_MAX_LOCAL_REJECTS",
            "PROPTEST_MAX_GLOBAL_REJECTS",
            "PROPTEST_MAX_FLAT_MAP_REGENS",
            "PROPTEST_MAX_DEFAULT_SIZE_RANGE",
            "PROPTEST_DISABLE_FAILURE_PERSISTENCE",
            "PROPTEST_FORK",
            "PROPTEST_TIMEOUT",
            "PROPTEST_VERBOSE",
            "CI",
            "GITHUB_ACTION",
            "GITHUB_ACTIONS",
            "GITHUB_ACTOR",
            "GITHUB_API_URL",
            "GITHUB_BASE_REF",
            "GITHUB_ENV",
            "GITHUB_EVENT_NAME",
            "GITHUB_EVENT_PATH",
            "GITHUB_HEAD_REF",
            "GITHUB_JOB",
            "GITHUB_OUTPUT",
            "GITHUB_PATH",
            "GITHUB_REF",
            "GITHUB_REF_NAME",
            "GITHUB_REPOSITORY",
            "GITHUB_RUN_ATTEMPT",
            "GITHUB_RUN_ID",
            "GITHUB_RUN_NUMBER",
            "GITHUB_SERVER_URL",
            "GITHUB_SHA",
            "GITHUB_STATE",
            "GITHUB_STEP_SUMMARY",
            "GITHUB_WORKFLOW",
            "GITHUB_WORKSPACE",
            "RUNNER_ARCH",
            "RUNNER_DEBUG",
            "RUNNER_ENVIRONMENT",
            "RUNNER_NAME",
            "RUNNER_OS",
            "RUNNER_TEMP",
            "RUNNER_TOOL_CACHE",
            "RUNNER_TRACKING_ID",
            "RUNNER_WORKSPACE",
            "ACTIONS_RUNNER_DEBUG",
            "ACTIONS_STEP_DEBUG",
            "ImageOS",
            "ImageVersion",
            "AGENT_TOOLSDIRECTORY",
            "ANDROID_HOME",
            "ANDROID_NDK",
            "ANDROID_NDK_HOME",
            "ANDROID_NDK_LATEST_HOME",
            "ANDROID_NDK_ROOT",
            "ANDROID_SDK_ROOT",
            "CHROMEWEBDRIVER",
            "EDGEWEBDRIVER",
            "GECKOWEBDRIVER",
            "SELENIUM_JAR_PATH",
            "CONDA",
            "VCPKG_INSTALLATION_ROOT",
            "JAVA_HOME",
            "DEBIAN_FRONTEND",
            "DOTNET_NOLOGO",
            "ELAN_HOME",
            "LEAN_PATH",
            "LAKE_HOME",
            "GIT_DEPTH",
            "GIT_SUBMODULE_DEPTH",
            "TEST_TMPDIR",
            "PYTHONHASHSEED",
            "RANDOM_SEED",
            "QUICKCHECK_TESTS",
            "HISTSIZE",
            "GDK_SCALE",
            "QT_SCALE_FACTOR",
            "XCURSOR_SIZE",
            "MAX_DEPTH",
            "OPENBLAS_NUM_THREADS",
            "OMP_NUM_THREADS",
        ]));
        assert_eq!(found, [""; 0]);
    }

    #[test]
    fn knobs_parse_or_fail_loudly() {
        assert_eq!(parse::<u64>(SEED, Err(VarError::NotPresent)), None);
        assert_eq!(parse::<u64>(SEED, Ok("0".to_owned())), Some(0));
        assert_eq!(parse::<u64>(SEED, Ok(u64::MAX.to_string())), Some(u64::MAX));
        for (value, message) in [
            (
                Ok("12k".to_owned()),
                "ANTHOLOGY_SEED=\"12k\" is not a number",
            ),
            (Ok(String::new()), "ANTHOLOGY_SEED=\"\" is not a number"),
            (Ok("-1".to_owned()), "ANTHOLOGY_SEED=\"-1\" is not a number"),
            (
                Ok("18446744073709551616".to_owned()),
                "ANTHOLOGY_SEED=\"18446744073709551616\" is not a number",
            ),
            (
                Err(VarError::NotUnicode("x".into())),
                "ANTHOLOGY_SEED is not a number",
            ),
        ] {
            let failed = std::panic::catch_unwind(|| parse::<u64>(SEED, value.clone()));
            let payload = failed.expect_err("a bad knob fails");
            let shown = payload.downcast_ref::<String>().expect("a message");
            assert!(shown.starts_with(message), "{shown}");
        }
    }

    #[test]
    fn the_scale_multiplies_and_is_at_least_one() {
        assert_eq!(scale_from(None), 1);
        assert_eq!(scale_from(Some(7)), 7);
        assert_eq!(scaled_by(4000, 1), 4000);
        assert_eq!(scaled_by(4000, 20), 80_000);
        assert!(std::panic::catch_unwind(|| scale_from(Some(0))).is_err());
        assert!(std::panic::catch_unwind(|| scaled_by(usize::MAX, 2)).is_err());
    }

    #[test]
    fn a_generator_keeps_its_seed_unless_a_run_seed_is_given() {
        for default in [1, 0x5eed_0f0a_7c4e_6001, u64::MAX] {
            assert_eq!(mixed(default, None), default);
            for seed in [0, 1, default, u64::MAX] {
                let derived = mixed(default, Some(seed));
                assert_ne!(derived, 0);
                assert_eq!(derived, mixed(default, Some(seed)));
            }
            assert_ne!(mixed(default, Some(1)), mixed(default, Some(2)));
        }
        assert_ne!(mixed(1, Some(5)), mixed(2, Some(5)));
    }

    fn built(knobs: Knobs, cases: Cases, replay: bool) -> Config {
        config_with(Config::default(), knobs, cases, replay)
    }

    #[test]
    fn pull_requests_get_the_fixed_seed_and_the_same_case_count() {
        let config = built(Knobs::default(), Cases::Scaled(256), false);
        assert_eq!(config.cases, 256);
        assert_eq!(config.rng_seed, RngSeed::Fixed(FIXED_SEED));
        assert!(config.failure_persistence.is_none());
        let exact = built(Knobs::default(), Cases::Exactly(4000), false);
        assert_eq!(
            (exact.cases, exact.rng_seed),
            (4000, RngSeed::Fixed(FIXED_SEED))
        );
    }

    #[test]
    fn failures_are_replayed_only_where_asked() {
        let base = Config::default();
        assert!(base.failure_persistence.is_some());
        let kept = config_with(base.clone(), Knobs::default(), Cases::Scaled(1), true);
        assert!(kept.failure_persistence.is_some());
        let dropped = config_with(base, Knobs::default(), Cases::Scaled(1), false);
        assert!(dropped.failure_persistence.is_none());
    }

    #[test]
    fn a_long_run_gets_its_seed_and_more_cases() {
        let knobs = Knobs {
            seed: Some(99),
            scale: Some(20),
            ..Knobs::default()
        };
        let config = built(knobs, Cases::Scaled(48), false);
        assert_eq!((config.cases, config.rng_seed), (960, RngSeed::Fixed(99)));
        let exact = built(knobs, Cases::Exactly(5), false);
        assert_eq!((exact.cases, exact.rng_seed), (5, RngSeed::Fixed(99)));
        let theirs = Knobs {
            proptest_seed: Some(7),
            proptest_cases: Some(3),
            ..Knobs::default()
        };
        let config = built(theirs, Cases::Scaled(48), false);
        assert_eq!((config.cases, config.rng_seed), (3, RngSeed::Fixed(7)));
        let alike = Knobs {
            proptest_seed: Some(99),
            ..knobs
        };
        assert_eq!(
            built(alike, Cases::Scaled(1), false).rng_seed,
            RngSeed::Fixed(99)
        );
    }

    #[test]
    fn a_count_of_zero_fails_loudly() {
        assert_eq!(some_cases("ANTHOLOGY_WATCH_CASES", 1), 1);
        let zero = std::panic::catch_unwind(|| some_cases("ANTHOLOGY_WATCH_CASES", 0));
        let payload = zero.expect_err("0 cases fail");
        assert_eq!(
            payload.downcast_ref::<String>().map(String::as_str),
            Some("ANTHOLOGY_WATCH_CASES=0 would run no cases; it is 1 or more")
        );
        let none = Knobs {
            proptest_cases: Some(0),
            ..Knobs::default()
        };
        for (knobs, cases) in [
            (none, Cases::Scaled(5)),
            (Knobs::default(), Cases::Exactly(0)),
        ] {
            let failed = std::panic::catch_unwind(|| built(knobs, cases, false));
            assert!(failed.is_err(), "{knobs:?} {cases:?}");
        }
    }

    #[test]
    fn contradicting_knobs_fail_loudly() {
        let seeds = Knobs {
            seed: Some(1),
            proptest_seed: Some(2),
            ..Knobs::default()
        };
        let counts = Knobs {
            scale: Some(2),
            proptest_cases: Some(2),
            ..Knobs::default()
        };
        for knobs in [seeds, counts] {
            let failed = std::panic::catch_unwind(|| built(knobs, Cases::Scaled(1), false));
            assert!(failed.is_err(), "{knobs:?}");
        }
    }
}
