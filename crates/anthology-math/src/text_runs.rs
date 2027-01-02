use anthology_text::graphemes;

use crate::fonts::{MathFont, MathFonts};

const ZERO_WIDTH_NON_JOINER: char = '\u{200C}';
const ZERO_WIDTH_JOINER: char = '\u{200D}';

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TextRun {
    pub font: MathFont,
    pub text: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MissingGlyph {
    pub ch: char,
    pub at: usize,
}

pub fn split_by_font(
    text: &str,
    preferred: MathFont,
    fonts: &MathFonts,
) -> Result<Vec<TextRun>, MissingGlyph> {
    let mut runs: Vec<TextRun> = Vec::new();
    for (start, cluster) in graphemes(text) {
        if cluster.chars().all(is_joiner) {
            continue;
        }
        let font = font_of(cluster, preferred, fonts)
            .map_err(|(at, ch)| MissingGlyph { ch, at: start + at })?;
        match runs.last_mut() {
            Some(run) if run.font == font => run.text.push_str(cluster),
            _ => runs.push(TextRun {
                font,
                text: cluster.to_owned(),
            }),
        }
    }
    Ok(runs)
}

fn font_of(
    cluster: &str,
    preferred: MathFont,
    fonts: &MathFonts,
) -> Result<MathFont, (usize, char)> {
    let Some(in_preferred) = first_missing(cluster, preferred, fonts) else {
        return Ok(preferred);
    };
    match first_missing(cluster, MathFont::Math, fonts) {
        None => Ok(MathFont::Math),
        Some(in_math) => Err(in_preferred.max(in_math)),
    }
}

fn first_missing(cluster: &str, font: MathFont, fonts: &MathFonts) -> Option<(usize, char)> {
    cluster
        .char_indices()
        .find(|(_, ch)| !is_joiner(*ch) && !fonts.has_glyph(font, *ch))
}

fn is_joiner(ch: char) -> bool {
    matches!(ch, ZERO_WIDTH_NON_JOINER | ZERO_WIDTH_JOINER)
}
