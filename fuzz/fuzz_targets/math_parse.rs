#![no_main]

use std::sync::LazyLock;

use anthology_math::{
    MathFontData, MathFonts, MathStyle, hash_tex, render_math, validate_math,
};
use libfuzzer_sys::fuzz_target;

static FONTS: LazyLock<MathFonts> = LazyLock::new(|| {
    MathFonts::new(MathFontData {
        math: include_bytes!(
            "../../crates/anthology-app/assets/fonts/stix-two-math/STIXTwoMath-Regular.otf"
        ),
        text: include_bytes!("../../crates/anthology-app/assets/fonts/SourceSerif4-Regular.otf"),
        text_bold: include_bytes!("../../crates/anthology-app/assets/fonts/SourceSerif4-Bold.otf"),
    })
    .expect("the bundled fonts are readable")
});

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

fuzz_target!(|data: &[u8]| {
    if let Ok(tex) = std::str::from_utf8(data) {
        check_tex(tex);
    } else {
        let lossy = String::from_utf8_lossy(data);
        check_tex(&lossy);
    }
});
