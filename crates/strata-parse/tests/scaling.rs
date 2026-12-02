#![cfg(test)]

use std::time::{Duration, Instant};

use strata_parse::{Edit, parse, reparse};

struct Shape {
    unit: &'static str,
    count: usize,
    parse_ms: u64,
    reparse_ms: u64,
    rebuilt_bytes: usize,
}

const SHAPES: &[Shape] = &[
    Shape {
        unit: "- $$\n  x = 1\n  $$\n",
        count: 800,
        parse_ms: 20,
        reparse_ms: 20,
        rebuilt_bytes: 14_401,
    },
    Shape {
        unit: "> $$\n> x = 1\n> $$\n>\n",
        count: 800,
        parse_ms: 20,
        reparse_ms: 20,
        rebuilt_bytes: 16_001,
    },
    Shape {
        unit: "> $$\n",
        count: 20_000,
        parse_ms: 60,
        reparse_ms: 60,
        rebuilt_bytes: 100_001,
    },
    Shape {
        unit: "$$\nx = 1\n$$\n",
        count: 8_000,
        parse_ms: 60,
        reparse_ms: 30,
        rebuilt_bytes: 64,
    },
    Shape {
        unit: "$$\n",
        count: 200_000,
        parse_ms: 300,
        reparse_ms: 150,
        rebuilt_bytes: 64,
    },
];

fn best_of_three<T>(mut run: impl FnMut() -> T) -> (T, Duration) {
    let mut best = Duration::MAX;
    let mut out = None;
    for _ in 0..3 {
        let started = Instant::now();
        let value = run();
        best = best.min(started.elapsed());
        out = Some(value);
    }
    (out.expect("the loop runs three times"), best)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "timing bounds hold for release builds only"
)]
fn dense_display_math_parses_and_reparses_within_bounds() {
    for shape in SHAPES {
        let unit = shape.unit;
        let text = unit.repeat(shape.count);
        let (doc, parse_time) = best_of_three(|| parse(&text));
        let middle = text.len() / 2;
        let at = (middle..text.len())
            .find(|&i| text.as_bytes()[i] == b'\n')
            .unwrap_or(middle);
        let new = format!("{} {}", &text[..at], &text[at..]);
        let edit = Edit {
            start: at,
            old_end: at,
            new_end: at + 1,
        };
        let (re, reparse_time) = best_of_three(|| reparse(&doc, &new, edit).unwrap());
        assert_eq!(re.document, parse(&new), "{unit:?}");
        println!(
            "{unit:?} x{} ({} bytes): parse {parse_time:?}, one-space reparse {reparse_time:?}, rebuilt {:?}",
            shape.count,
            text.len(),
            re.region
        );
        assert!(
            re.region.end - re.region.start <= shape.rebuilt_bytes,
            "{unit:?}: rebuilt {:?}, bound {} bytes",
            re.region,
            shape.rebuilt_bytes
        );
        assert!(
            parse_time <= Duration::from_millis(shape.parse_ms),
            "{unit:?}: parse took {parse_time:?}, bound {} ms",
            shape.parse_ms
        );
        assert!(
            reparse_time <= Duration::from_millis(shape.reparse_ms),
            "{unit:?}: reparse took {reparse_time:?}, bound {} ms",
            shape.reparse_ms
        );
    }
}
