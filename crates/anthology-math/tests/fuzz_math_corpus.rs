mod support;

use anthology_math::{
    MAX_NESTING_DEPTH, MAX_TEX_BYTES, MathStyle, hash_tex, render_math, validate_math,
};
use support::FONTS;

fn check_tex(tex: &str) {
    let _ = hash_tex(tex);
    for style in [MathStyle::Inline, MathStyle::Display] {
        if let Err(err) = validate_math(tex, style, &FONTS) {
            assert!(err.span.start <= err.span.end);
            assert!(err.span.end <= tex.len());
            assert!(tex.is_char_boundary(err.span.start));
            assert!(tex.is_char_boundary(err.span.end));
        }
        match render_math(tex, style, 17.0, &FONTS) {
            Ok(rendered) => {
                assert!(rendered.width.is_finite() && rendered.width >= 0.0);
                assert!(rendered.height.is_finite() && rendered.height >= 0.0);
                assert!(rendered.baseline.is_finite() && rendered.baseline >= 0.0);
            }
            Err(err) => {
                assert!(err.span.start <= err.span.end);
                assert!(err.span.end <= tex.len());
                assert!(tex.is_char_boundary(err.span.start));
                assert!(tex.is_char_boundary(err.span.end));
            }
        }
    }
}

#[test]
fn math_parse_seed_corpus_never_panics_and_preserves_invariants() {
    let deep_braces = format!(
        "{}{}",
        "{".repeat(MAX_NESTING_DEPTH + 4),
        "}".repeat(MAX_NESTING_DEPTH + 4)
    );
    let oversized = "x+1".repeat(MAX_TEX_BYTES / 2);

    let cases = [
        "",
        "   \n\t  ",
        "x^2 + y_i",
        r"\frac{a+b}{c+d}",
        r"\frac{a}",
        r"\sqrt{x^2 + 1}",
        r"\sqrt[3]{8}",
        r"\sqrt[\bad]{x}",
        r"\sum_{i=1}^{n} \int_0^\infty e^{-x}\,dx",
        r"\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}",
        r"\begin{cases} x & x > 0 \\ 0 & x \le 0 \end{cases}",
        r"\begin{aligned} a &= b",
        r"\end{aligned}",
        r"\left( \frac{1}{2} \right",
        r"\right)",
        r"\newcommand{\foo}{bar}",
        r"\text{日本語}",
        "{é",
        "\\é",
        "\\lefté",
        "^^^^____",
        r"\\\&\%\#\$\{\}",
        deep_braces.as_str(),
        oversized.as_str(),
    ];

    for case in cases {
        check_tex(case);
    }
}
