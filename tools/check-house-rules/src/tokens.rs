use serde_json::Value;

pub const TEXT_COLOURS: &[&str] = &[
    "text",
    "text-2",
    "text-3",
    "syntax",
    "accent",
    "link",
    "danger",
    "warning",
    "success",
    "pill-text",
];

pub const TEXT_BACKGROUNDS: &[&str] = &["bg", "surface", "surface-2", "chrome"];

pub const MIN_CONTRAST: f64 = 4.5;

pub fn unresolved_references(prose: &str, tokens: &Value) -> Vec<String> {
    prose
        .split('`')
        .skip(1)
        .step_by(2)
        .map(|span| span.strip_prefix("tokens.").unwrap_or(span))
        .filter(|span| {
            span.split_once('.')
                .is_some_and(|(group, _)| tokens.get(group).is_some())
        })
        .filter(|span| {
            let pointer = format!("/{}", span.replace('.', "/"));
            tokens.pointer(&pointer).is_none()
        })
        .map(str::to_owned)
        .collect()
}

pub fn low_contrast(tokens: &Value) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    for theme in ["light", "dark"] {
        for text in TEXT_COLOURS {
            for background in TEXT_BACKGROUNDS {
                let ratio = contrast(
                    luminance(colour(tokens, text, theme)?)?,
                    luminance(colour(tokens, background, theme)?)?,
                );
                if ratio < MIN_CONTRAST {
                    found.push(format!(
                        "{theme}: {text} on {background} has contrast {ratio:.2}, below \
                         {MIN_CONTRAST}"
                    ));
                }
            }
        }
    }
    Ok(found)
}

fn colour<'a>(tokens: &'a Value, name: &str, theme: &str) -> Result<&'a str, String> {
    tokens["color"][name][theme]
        .as_str()
        .ok_or_else(|| format!("tokens.json has no {theme} colour {name}"))
}

fn luminance(hex: &str) -> Result<f64, String> {
    let digits = hex
        .strip_prefix('#')
        .filter(|digits| digits.len() == 6)
        .ok_or_else(|| format!("{hex} is not an opaque #RRGGBB colour"))?;
    let value = u32::from_str_radix(digits, 16).map_err(|error| format!("{hex}: {error}"))?;
    let channel = |shift: u32| {
        let part = f64::from((value >> shift) & 0xff) / 255.0;
        if part <= 0.04045 {
            part / 12.92
        } else {
            ((part + 0.055) / 1.055).powf(2.4)
        }
    };
    Ok(0.2126 * channel(16) + 0.7152 * channel(8) + 0.0722 * channel(0))
}

fn contrast(a: f64, b: f64) -> f64 {
    (a.max(b) + 0.05) / (a.min(b) + 0.05)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn contrast_matches_the_wcag_reference_values() {
        let white = luminance("#FFFFFF").expect("opaque");
        let black = luminance("#000000").expect("opaque");
        let grey = luminance("#767676").expect("opaque");
        assert!((contrast(white, black) - 21.0).abs() < 1e-9);
        assert!((contrast(black, white) - 21.0).abs() < 1e-9);
        assert!((contrast(grey, white) - 4.54).abs() < 0.005);
    }

    #[test]
    fn translucent_and_malformed_colours_are_errors() {
        assert!(luminance("rgba(0,0,0,.5)").is_err());
        assert!(luminance("#FFF").is_err());
        assert!(luminance("#GGGGGG").is_err());
    }

    #[test]
    fn a_faint_text_colour_is_reported_in_its_theme() {
        let mut color = serde_json::Map::new();
        for name in TEXT_COLOURS {
            color.insert(
                (*name).to_owned(),
                json!({"light": "#000000", "dark": "#FFFFFF"}),
            );
        }
        for name in TEXT_BACKGROUNDS {
            color.insert(
                (*name).to_owned(),
                json!({"light": "#FFFFFF", "dark": "#000000"}),
            );
        }
        let good = json!({ "color": color });
        assert_eq!(low_contrast(&good), Ok(vec![]));
        let mut bad = good.clone();
        bad["color"]["text-3"]["light"] = json!("#999999");
        let found = low_contrast(&bad).expect("all colours are opaque");
        assert_eq!(found.len(), TEXT_BACKGROUNDS.len());
        assert!(found[0].starts_with("light: text-3 on bg has contrast 2.85"));
        bad["color"]["text-3"] = json!({});
        assert!(low_contrast(&bad).is_err());
    }

    #[test]
    fn references_to_missing_tokens_are_reported() {
        let tokens = json!({"size": {"toast_h": 38}, "type": {"ui_row": {"match_weight": 600}}});
        let prose = "`size.toast_h` `type.ui_row.match_weight` `tokens.size.toast_h` `a.b` \
                     `size.gone` `type.ui_row.gone` `size`";
        assert_eq!(
            unresolved_references(prose, &tokens),
            ["size.gone", "type.ui_row.gone"]
        );
    }
}
