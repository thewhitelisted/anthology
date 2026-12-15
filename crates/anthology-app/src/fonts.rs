use std::borrow::Cow;

use gpui::TextSystem;

pub const BUNDLED_BODY_FAMILY: &str = "Source Serif 4";

const BUNDLED_BODY_FACES: [&[u8]; 6] = [
    include_bytes!("../assets/fonts/SourceSerif4-Regular.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-It.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-Semibold.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-SemiboldIt.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-Bold.otf"),
    include_bytes!("../assets/fonts/SourceSerif4-BoldIt.otf"),
];

pub fn load_bundled_fonts(text_system: &TextSystem) {
    text_system
        .add_fonts(BUNDLED_BODY_FACES.map(Cow::Borrowed).to_vec())
        .unwrap_or_else(|err| panic!("the bundled {BUNDLED_BODY_FAMILY} faces load: {err}"));
}
