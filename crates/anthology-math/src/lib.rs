#[cfg(panic = "abort")]
compile_error!(
    "anthology-math relies on catch_unwind to turn MiTeX parser panics into math errors; build with panic = \"unwind\""
);

mod alphabet;
mod classes;
#[cfg(test)]
mod font_tests;
mod fonts;
mod layout;
mod matrix;
mod parser;
mod row;
#[cfg(test)]
mod row_tests;
mod spacing;
mod symbols;
mod text_runs;

use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};

pub use fonts::{MathFont, MathFontData, MathFontError, MathFonts, OutlineSegment};
pub use parser::{MAX_NESTING_DEPTH, MAX_TEX_BYTES};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MathStyle {
    Inline,
    Display,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GlyphOutline {
    pub x: f32,
    pub y: f32,
    pub font_size: f32,
    pub glyph: u16,
    pub segments: Vec<OutlineSegment>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MathPrimitive {
    GlyphRun {
        x: f32,
        y: f32,
        text: String,
        font_size: f32,
        font: MathFont,
    },
    Rule {
        x: f32,
        y: f32,
        width: f32,
        height: f32,
    },
    StrokePath {
        points: Vec<(f32, f32)>,
        stroke_width: f32,
    },
    Outline(GlyphOutline),
}

#[derive(Debug, Clone, PartialEq)]
pub struct RenderedMath {
    pub width: f32,
    pub height: f32,
    pub baseline: f32,
    pub primitives: Vec<MathPrimitive>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathError {
    pub message: String,
    pub span: Range<usize>,
}

pub fn hash_tex(tex: &str) -> u64 {
    let mut hash: u64 = 0xcbf29ce484222325;
    for byte in tex.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

pub fn validate_math(tex: &str, style: MathStyle, fonts: &MathFonts) -> Result<(), MathError> {
    catch_unwind(AssertUnwindSafe(|| {
        parser::parse_tex(tex, style, fonts).map(|_| ())
    }))
    .unwrap_or_else(|_| {
        Err(MathError {
            message: "internal math parser error".to_owned(),
            span: 0..tex.len(),
        })
    })
}

pub fn render_math(
    tex: &str,
    style: MathStyle,
    font_size: f32,
    fonts: &MathFonts,
) -> Result<RenderedMath, MathError> {
    let size = if font_size.is_finite() && font_size > 0.0 {
        font_size
    } else {
        17.0
    };
    catch_unwind(AssertUnwindSafe(|| {
        let ast = parser::parse_tex(tex, style, fonts)?;
        Ok(layout::layout_node(&ast, style, size, fonts))
    }))
    .unwrap_or_else(|_| {
        Err(MathError {
            message: "internal math renderer error".to_owned(),
            span: 0..tex.len(),
        })
    })
}

#[cfg(test)]
mod tests {
    use std::sync::LazyLock;

    use super::*;

    pub(crate) static FONTS: LazyLock<MathFonts> = LazyLock::new(|| {
        MathFonts::new(MathFontData {
            math: include_bytes!(
                "../../anthology-app/assets/fonts/stix-two-math/STIXTwoMath-Regular.otf"
            ),
            text: include_bytes!("../../anthology-app/assets/fonts/SourceSerif4-Regular.otf"),
            text_bold: include_bytes!("../../anthology-app/assets/fonts/SourceSerif4-Bold.otf"),
        })
        .expect("the bundled fonts are readable")
    });

    fn render_math(tex: &str, style: MathStyle, font_size: f32) -> Result<RenderedMath, MathError> {
        super::render_math(tex, style, font_size, &FONTS)
    }

    fn validate_math(tex: &str, style: MathStyle) -> Result<(), MathError> {
        super::validate_math(tex, style, &FONTS)
    }

    #[test]
    fn renders_core_spec_constructs() {
        let cases = [
            "x^2 + y_i",
            r"\frac{a+b}{c+d}",
            r"\sqrt{x^2 + 1}",
            r"\sqrt[3]{8}",
            r"\sum_{i=1}^{n} i^2",
            r"\int_0^\infty e^{-x}\,dx",
            r"\mathbb{R}^n \to \mathcal{L}",
            r"\mathrm{d}x + \text{hello} + \operatorname{Tr}(A)",
            r"\boxed{E = mc^2}",
            r"\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}",
            r"\begin{cases} x & x > 0 \\ 0 & x \le 0 \end{cases}",
            r"\begin{aligned} a &= b + c \\ d &= e \end{aligned}",
            r"\left( \frac{1}{2} \right)",
        ];
        for tex in cases {
            let rendered = render_math(tex, MathStyle::Display, 17.0)
                .unwrap_or_else(|e| panic!("expected valid TeX `{tex}`, got {e:?}"));
            assert!(rendered.width > 0.0);
            assert!(rendered.height > 0.0);
            assert!(!rendered.primitives.is_empty());
        }
    }

    #[test]
    fn reports_errors_with_byte_spans() {
        let err = render_math(r"\frac{a}", MathStyle::Inline, 17.0).expect_err("missing den");
        assert!(err.message.contains("missing required argument"));
        assert!(err.span.start < err.span.end);

        let err = render_math(r"\unknowncmd", MathStyle::Inline, 17.0).expect_err("unknown cmd");
        assert!(err.message.contains("unknown command"));
        assert_eq!(err.span, 0..11);

        let err = render_math(r"\newcommand{\foo}{bar}", MathStyle::Inline, 17.0)
            .expect_err("unsupported");
        assert!(err.message.contains("unsupported"));

        let err = render_math(r"\text{中文}", MathStyle::Inline, 17.0).expect_err("cjk glyph");
        assert!(err.message.contains("missing glyph"));
        assert_eq!(err.span, 6..9);
    }

    #[test]
    fn enforces_pre_parse_limits() {
        let huge = "x".repeat(MAX_TEX_BYTES + 1);
        assert!(validate_math(&huge, MathStyle::Inline).is_err());

        let deep = format!(
            "{}{}",
            "{".repeat(MAX_NESTING_DEPTH + 2),
            "}".repeat(MAX_NESTING_DEPTH + 2)
        );
        assert!(validate_math(&deep, MathStyle::Inline).is_err());

        let deep_sqrt_idx = format!(
            "{}x{}",
            "\\sqrt[".repeat(MAX_NESTING_DEPTH + 2),
            "]{2}".repeat(MAX_NESTING_DEPTH + 2)
        );
        let err = validate_math(&deep_sqrt_idx, MathStyle::Inline).expect_err("deep sqrt index");
        assert!(err.message.contains("nesting depth"));

        let deep_boxed = format!(
            "{}x{}",
            "\\boxed{".repeat(MAX_NESTING_DEPTH + 2),
            "}".repeat(MAX_NESTING_DEPTH + 2)
        );
        let err = validate_math(&deep_boxed, MathStyle::Inline).expect_err("deep boxed");
        assert!(err.message.contains("nesting depth"));

        let deep_hat = format!("{}x", "\\hat ".repeat(MAX_NESTING_DEPTH + 2));
        let err = validate_math(&deep_hat, MathStyle::Inline).expect_err("deep hat");
        assert!(err.message.contains("nesting depth"));
    }

    #[test]
    fn spaced_primes_do_not_nest() {
        let primes = MAX_TEX_BYTES / 2;
        for tex in [
            format!("f{}", "' ".repeat(primes - 1)),
            format!("f^a{}", "' ".repeat(primes - 2)),
        ] {
            let rendered = render_math(&tex, MathStyle::Inline, 16.0);
            assert!(rendered.is_ok(), "{rendered:?}");
        }
    }

    #[test]
    fn sqrt_index_and_non_ascii_errors_report_exact_char_boundary_spans() {
        let err = render_math(r"\sqrt[\bad]{x}", MathStyle::Inline, 17.0).expect_err("bad idx");
        assert!(err.message.contains("unknown command"));
        assert_eq!(err.span, 6..10);

        for bad in ["{é", "\\é", "\\lefté"] {
            let err = render_math(bad, MathStyle::Inline, 17.0).expect_err("non-ascii err");
            assert!(bad.is_char_boundary(err.span.start));
            assert!(bad.is_char_boundary(err.span.end));
            assert!(err.span.start <= err.span.end);
        }
    }
}
