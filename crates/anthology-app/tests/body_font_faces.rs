use anthology_app::{BUNDLED_BODY_FAMILY, EditorTheme, load_bundled_fonts};
use anthology_layout::{Emphasis, RunStyle};
use gpui::{Application, FontStyle, FontWeight, px};

fn main() {
    let theme = EditorTheme::default();
    let text_system = Application::headless().text_system();
    assert_eq!(theme.body_font_family, BUNDLED_BODY_FAMILY);
    assert!(
        !text_system
            .all_font_names()
            .iter()
            .any(|name| name == BUNDLED_BODY_FAMILY),
        "{BUNDLED_BODY_FAMILY} is installed on this machine, so the test cannot tell the bundle from the system copy"
    );
    load_bundled_fonts(&text_system);
    assert!(
        text_system
            .all_font_names()
            .iter()
            .any(|name| name == BUNDLED_BODY_FAMILY)
    );
    let sample = "Hamburgefonstiv quickly";
    let mut faces = Vec::new();
    for (style, weight, slant) in [
        (
            RunStyle::Body(Emphasis::NONE),
            FontWeight::NORMAL,
            FontStyle::Normal,
        ),
        (
            RunStyle::Body(Emphasis::BOLD),
            FontWeight::BOLD,
            FontStyle::Normal,
        ),
        (
            RunStyle::Body(Emphasis::ITALIC),
            FontWeight::NORMAL,
            FontStyle::Italic,
        ),
        (
            RunStyle::Body(Emphasis::BOLD_ITALIC),
            FontWeight::BOLD,
            FontStyle::Italic,
        ),
        (
            RunStyle::Heading(1, Emphasis::NONE),
            FontWeight::SEMIBOLD,
            FontStyle::Normal,
        ),
        (
            RunStyle::Heading(1, Emphasis::ITALIC),
            FontWeight::SEMIBOLD,
            FontStyle::Italic,
        ),
    ] {
        let font = theme.font_for_style(style);
        assert_eq!(font.family.as_ref(), BUNDLED_BODY_FAMILY, "{style:?}");
        assert_eq!((font.weight, font.style), (weight, slant), "{style:?}");
        let id = text_system.resolve_font(&font);
        assert_eq!(
            text_system.get_font_for_id(id),
            Some(font.clone()),
            "{style:?} resolves in {}, not a fallback",
            font.family
        );
        let width: f32 = sample
            .chars()
            .map(|ch| {
                let advance = text_system
                    .advance(id, px(17.0), ch)
                    .unwrap_or_else(|e| panic!("{style:?} has a glyph for {ch:?}: {e}"));
                f32::from(advance.width)
            })
            .sum();
        faces.push((style, id, width));
    }
    for (i, a) in faces.iter().enumerate() {
        for b in &faces[i + 1..] {
            assert_ne!(a.1, b.1, "{:?} and {:?} share a face", a.0, b.0);
            assert_ne!(a.2, b.2, "{:?} and {:?} have the same advances", a.0, b.0);
        }
    }
    println!("body font faces: {faces:?}");
}
