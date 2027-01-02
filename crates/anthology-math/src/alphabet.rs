#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StyleKind {
    Roman,
    Bold,
    BoldItalic,
    Italic,
    Blackboard,
    Calligraphic,
    Fraktur,
    SansSerif,
    Monospace,
}

impl StyleKind {
    pub fn joins_the_row(self) -> bool {
        !matches!(self, Self::Roman | Self::Italic | Self::BoldItalic)
    }
}

const ITALIC_LATIN: u32 = 0x1D434;
const BOLD_GREEK: u32 = 0x1D6A8;
const ITALIC_GREEK: u32 = 0x1D6E2;
const BOLD_ITALIC_GREEK: u32 = 0x1D71C;
const GREEK_NABLA: u32 = 25;

pub fn styled_char(ch: char, style: Option<StyleKind>) -> char {
    alphabet_hole(ch, style)
        .or_else(|| styled_code_point(ch, style).and_then(char::from_u32))
        .unwrap_or(ch)
}

fn alphabet_hole(ch: char, style: Option<StyleKind>) -> Option<char> {
    let mapped = match (style, ch) {
        (None | Some(StyleKind::Italic), 'h') => '\u{210E}',
        (Some(StyleKind::Blackboard), _) => match ch {
            'C' => '\u{2102}',
            'H' => '\u{210D}',
            'N' => '\u{2115}',
            'P' => '\u{2119}',
            'Q' => '\u{211A}',
            'R' => '\u{211D}',
            'Z' => '\u{2124}',
            '\u{0393}' => '\u{213E}',
            '\u{03A0}' => '\u{213F}',
            '\u{03B3}' => '\u{213D}',
            '\u{03C0}' => '\u{213C}',
            _ => return None,
        },
        (Some(StyleKind::Calligraphic), _) => match ch {
            'B' => '\u{212C}',
            'E' => '\u{2130}',
            'F' => '\u{2131}',
            'H' => '\u{210B}',
            'I' => '\u{2110}',
            'L' => '\u{2112}',
            'M' => '\u{2133}',
            'R' => '\u{211B}',
            'e' => '\u{212F}',
            'g' => '\u{210A}',
            'o' => '\u{2134}',
            _ => return None,
        },
        (Some(StyleKind::Fraktur), _) => match ch {
            'C' => '\u{212D}',
            'H' => '\u{210C}',
            'I' => '\u{2111}',
            'R' => '\u{211C}',
            'Z' => '\u{2128}',
            _ => return None,
        },
        _ => return None,
    };
    Some(mapped)
}

fn styled_code_point(ch: char, style: Option<StyleKind>) -> Option<u32> {
    let cp = u32::from(ch);
    match ch {
        'A'..='Z' => latin_block(style).map(|start| start + cp - u32::from('A')),
        'a'..='z' => latin_block(style).map(|start| start + 26 + cp - u32::from('a')),
        '0'..='9' => digit_block(style).map(|start| start + cp - u32::from('0')),
        _ => greek_index(cp).and_then(|index| greek_block(index, style).map(|start| start + index)),
    }
}

fn latin_block(style: Option<StyleKind>) -> Option<u32> {
    match style {
        None | Some(StyleKind::Italic) => Some(ITALIC_LATIN),
        Some(StyleKind::Roman) => None,
        Some(StyleKind::Bold) => Some(0x1D400),
        Some(StyleKind::BoldItalic) => Some(0x1D468),
        Some(StyleKind::Calligraphic) => Some(0x1D49C),
        Some(StyleKind::Fraktur) => Some(0x1D504),
        Some(StyleKind::Blackboard) => Some(0x1D538),
        Some(StyleKind::SansSerif) => Some(0x1D5A0),
        Some(StyleKind::Monospace) => Some(0x1D670),
    }
}

fn digit_block(style: Option<StyleKind>) -> Option<u32> {
    match style? {
        StyleKind::Bold | StyleKind::BoldItalic => Some(0x1D7CE),
        StyleKind::Blackboard => Some(0x1D7D8),
        StyleKind::SansSerif => Some(0x1D7E2),
        StyleKind::Monospace => Some(0x1D7F6),
        StyleKind::Roman | StyleKind::Italic | StyleKind::Calligraphic | StyleKind::Fraktur => None,
    }
}

fn greek_index(cp: u32) -> Option<u32> {
    match cp {
        0x0391..=0x03A1 | 0x03A3..=0x03A9 => Some(cp - 0x0391),
        0x03F4 => Some(17),
        0x2207 => Some(GREEK_NABLA),
        0x03B1..=0x03C9 => Some(cp - 0x03B1 + 26),
        0x2202 => Some(51),
        0x03F5 => Some(52),
        0x03D1 => Some(53),
        0x03F0 => Some(54),
        0x03D5 => Some(55),
        0x03F1 => Some(56),
        0x03D6 => Some(57),
        _ => None,
    }
}

fn greek_block(index: u32, style: Option<StyleKind>) -> Option<u32> {
    let capital = index <= GREEK_NABLA;
    match style {
        Some(StyleKind::Roman) => None,
        Some(StyleKind::Bold | StyleKind::BoldItalic) if capital => Some(BOLD_GREEK),
        Some(StyleKind::Bold | StyleKind::BoldItalic) => Some(BOLD_ITALIC_GREEK),
        Some(StyleKind::Italic) if index != GREEK_NABLA => Some(ITALIC_GREEK),
        _ if capital => None,
        _ => Some(ITALIC_GREEK),
    }
}
