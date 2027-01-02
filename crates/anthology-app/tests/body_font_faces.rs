use anthology_app::{
    BUNDLED_BODY_FAMILY, BUNDLED_MATH_FAMILY, EditorTheme, load_bundled_fonts, math_fonts,
};
use anthology_layout::{Emphasis, RunStyle};
use anthology_math::{MathFont, MathPrimitive, MathStyle, render_math};
use gpui::{Application, FontStyle, FontWeight, TextSystem, px};

const MATH_ROWS: [&str; 11] = [
    r"\text{x ∈ S}\textbf{A ⊆ B}",
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789",
    r"\alpha\beta\gamma\delta\epsilon\zeta\eta\theta\lambda\mu\pi\sigma\phi\omega",
    r"\Gamma\Delta\Theta\Lambda\Sigma\Phi\Omega\partial\nabla\infty",
    r"\mathbf{AaZz09}\boldsymbol{AaZz\alpha}",
    r"\mathsf{AaZz09}\mathtt{AaZz09}",
    r"\mathbb{ANRZ1}\mathcal{ABHL}\mathfrak{ACg}",
    r"()[]\{\}\langle\rangle\lfloor\rfloor\|",
    r"\times\cdot\leq\neq\approx\in\subseteq\to\Rightarrow\implies",
    r"\sum\int\prod",
    "x'+y''",
];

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
    math_runs_reserve_what_the_text_system_paints(&theme, &text_system);
}

fn math_runs_reserve_what_the_text_system_paints(theme: &EditorTheme, text_system: &TextSystem) {
    assert_eq!(theme.math_font_family, BUNDLED_MATH_FAMILY);
    let mut glyphs: Vec<(MathFont, char)> = Vec::new();
    for tex in MATH_ROWS {
        let rendered = render_math(tex, MathStyle::Inline, 17.0, math_fonts())
            .unwrap_or_else(|err| panic!("{tex} renders: {err:?}"));
        for primitive in &rendered.primitives {
            let MathPrimitive::GlyphRun { text, font, .. } = primitive else {
                panic!("{tex} paints {primitive:?}");
            };
            glyphs.extend(text.chars().map(|ch| (*font, ch)));
        }
    }
    for kind in [MathFont::Text, MathFont::TextBold] {
        glyphs.extend(('a'..='z').chain('A'..='Z').map(|ch| (kind, ch)));
    }
    for (kind, ch) in glyphs {
        let font = theme.math_font(kind);
        let id = text_system.resolve_font(&font);
        assert_eq!(text_system.get_font_for_id(id), Some(font), "{kind:?}");
        let painted = text_system
            .advance(id, px(1000.0), ch)
            .unwrap_or_else(|err| panic!("{kind:?} has a glyph for {ch:?}: {err}"));
        let painted = f32::from(painted.width) / 1000.0;
        let reserved = math_fonts().advance(kind, &ch.to_string());
        assert!(
            (reserved - painted).abs() <= 0.005,
            "{kind:?} {ch:?}: reserves {reserved} em and paints {painted} em"
        );
    }
}
