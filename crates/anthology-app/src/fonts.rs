use std::borrow::Cow;
use std::sync::LazyLock;

use anthology_math::{MathFontData, MathFonts};
use gpui::TextSystem;

pub const BUNDLED_BODY_FAMILY: &str = "Source Serif 4";
pub const BUNDLED_MATH_FAMILY: &str = "STIX Two Math";

const BODY_REGULAR: &[u8] = include_bytes!("../assets/fonts/SourceSerif4-Regular.otf");
const BODY_BOLD: &[u8] = include_bytes!("../assets/fonts/SourceSerif4-Bold.otf");
const MATH_REGULAR: &[u8] = include_bytes!("../assets/fonts/stix-two-math/STIXTwoMath-Regular.otf");

const BUNDLED_FACES: [&[u8]; 7] = [
    BODY_REGULAR,
    include_bytes!("../assets/fonts/SourceSerif4-It.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-Semibold.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-SemiboldIt.otf"),
    BODY_BOLD,
    include_bytes!("../assets/fonts/SourceSerif4-BoldIt.otf"),
    MATH_REGULAR,
];

static MATH_FONTS: LazyLock<MathFonts> = LazyLock::new(|| {
    MathFonts::new(MathFontData {
        math: MATH_REGULAR,
        text: BODY_REGULAR,
        text_bold: BODY_BOLD,
    })
    .unwrap_or_else(|err| panic!("the bundled math fonts load: {err}"))
});

pub fn math_fonts() -> &'static MathFonts {
    &MATH_FONTS
}

pub fn load_bundled_fonts(text_system: &TextSystem) {
    text_system
        .add_fonts(BUNDLED_FACES.map(Cow::Borrowed).to_vec())
        .unwrap_or_else(|err| panic!("the bundled fonts load: {err}"));
}
