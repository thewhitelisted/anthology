use proptest::test_runner::{Config, RngSeed};

const SEED: u64 = 20_261_207;

pub fn cases(in_ci: u32) -> Config {
    let from_env = Config::default();
    let cases = match std::env::var_os("PROPTEST_CASES") {
        Some(_) => from_env.cases,
        None => in_ci,
    };
    let rng_seed = match from_env.rng_seed {
        RngSeed::Random => RngSeed::Fixed(SEED),
        fixed @ RngSeed::Fixed(_) => fixed,
    };
    Config {
        cases,
        rng_seed,
        failure_persistence: None,
        ..from_env
    }
}
