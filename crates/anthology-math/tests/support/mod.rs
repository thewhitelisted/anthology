use std::sync::LazyLock;

use anthology_math::{MathFontData, MathFonts};

pub static FONTS: LazyLock<MathFonts> = LazyLock::new(|| {
    MathFonts::new(MathFontData {
        math: include_bytes!(
            "../../../anthology-app/assets/fonts/stix-two-math/STIXTwoMath-Regular.otf"
        ),
        text: include_bytes!("../../../anthology-app/assets/fonts/SourceSerif4-Regular.otf"),
        text_bold: include_bytes!("../../../anthology-app/assets/fonts/SourceSerif4-Bold.otf"),
    })
    .expect("the bundled fonts are readable")
});
