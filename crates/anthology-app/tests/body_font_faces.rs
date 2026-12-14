use anthology_app::EditorTheme;
use anthology_layout::{Emphasis, RunStyle};
use gpui::{Application, FontStyle, FontWeight, px};

fn main() {
    let theme = EditorTheme::default();
    let text_system = Application::headless().text_system();
    let sample = "Hamburgefonstiv quickly";
    let mut faces = Vec::new();
    for emphasis in [
        Emphasis::NONE,
        Emphasis::BOLD,
        Emphasis::ITALIC,
        Emphasis::BOLD_ITALIC,
    ] {
        let font = theme.font_for_style(RunStyle::Body(emphasis));
        let id = text_system.resolve_font(&font);
        assert_eq!(
            text_system.get_font_for_id(id),
            Some(font.clone()),
            "{emphasis:?} resolves in {}, not a fallback",
            font.family
        );
        assert_eq!(
            (font.weight, font.style),
            (
                if emphasis.bold {
                    FontWeight::BOLD
                } else {
                    FontWeight::NORMAL
                },
                if emphasis.italic {
                    FontStyle::Italic
                } else {
                    FontStyle::Normal
                }
            )
        );
        let width: f32 = sample
            .chars()
            .map(|ch| {
                let advance = text_system
                    .advance(id, px(17.0), ch)
                    .unwrap_or_else(|e| panic!("{emphasis:?} has a glyph for {ch:?}: {e}"));
                f32::from(advance.width)
            })
            .sum();
        faces.push((emphasis, id, width));
    }
    for (i, a) in faces.iter().enumerate() {
        for b in &faces[i + 1..] {
            assert_ne!(a.1, b.1, "{:?} and {:?} share a face", a.0, b.0);
            assert_ne!(a.2, b.2, "{:?} and {:?} have the same advances", a.0, b.0);
        }
    }
    println!("body font faces: {faces:?}");
}
