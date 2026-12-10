use serde_json::Value;

pub const NOT_PAGE_TEXT: &[&str] = &[
    "bg",
    "chrome",
    "surface",
    "surface-2",
    "hover",
    "border",
    "border-strong",
    "faint",
    "accent-ink",
    "accent-soft",
    "accent-line",
    "link-underline",
    "selection",
    "caret",
    "cursor-line",
    "danger-soft",
    "danger-line",
    "warning-soft",
    "warning-line",
    "success-soft",
    "pill-border",
    "tag-bg",
    "diff-add-bg",
    "diff-add-mark",
    "diff-del-bg",
    "diff-del-mark",
    "code-bg",
    "scrim",
];

pub const TEXT_BACKGROUNDS: &[&str] = &["bg", "surface", "surface-2", "chrome"];

pub const MIN_CONTRAST: f64 = 4.5;

pub const DISTINCT_SEMANTIC_COLOURS: &[&str] = &["danger", "warning", "accent"];

pub const MIN_LIGHTNESS_SEPARATION: f64 = 0.5;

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
    let colours = tokens["color"]
        .as_object()
        .ok_or("tokens.json has no colours")?;
    let text_colours: Vec<&String> = colours
        .keys()
        .filter(|name| !NOT_PAGE_TEXT.contains(&name.as_str()))
        .collect();
    let mut found = Vec::new();
    for theme in ["light", "dark"] {
        for text in &text_colours {
            for background in TEXT_BACKGROUNDS {
                let ratio = contrast(
                    luminance(colour(tokens, text, theme)?)?,
                    luminance(colour(tokens, background, theme)?)?,
                );
                if ratio < MIN_CONTRAST {
                    found.push(format!(
                        "{theme}: {text} on {background} has contrast {ratio:.2}, below \
                         {MIN_CONTRAST}. Change the colour, or add it to NOT_PAGE_TEXT if it \
                         never colours text on these backgrounds"
                    ));
                }
            }
        }
    }
    Ok(found)
}

pub fn low_lightness_separation(tokens: &Value) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    for theme in ["light", "dark"] {
        let mut values = Vec::with_capacity(DISTINCT_SEMANTIC_COLOURS.len());
        for &name in DISTINCT_SEMANTIC_COLOURS {
            let l = lightness(luminance(colour(tokens, name, theme)?)?);
            values.push((name, l));
        }
        for (index, &(first, l_first)) in values.iter().enumerate() {
            for &(second, l_second) in &values[index + 1..] {
                let delta = (l_first - l_second).abs();
                if delta < MIN_LIGHTNESS_SEPARATION {
                    found.push(format!(
                        "{theme}: {first} (L*={l_first:.2}) and {second} (L*={l_second:.2}) \
                         differ in lightness by {delta:.2}, below {MIN_LIGHTNESS_SEPARATION}. \
                         Adjust their lightness so they remain distinguishable without colour vision"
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

fn lightness(y: f64) -> f64 {
    if y <= 216.0 / 24389.0 {
        y * (24389.0 / 27.0)
    } else {
        116.0 * y.cbrt() - 16.0
    }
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
    fn every_colour_not_listed_as_something_else_is_checked_as_text() {
        let mut good = json!({"color": {"faint": {"light": "#FFFFFF", "dark": "#000000"}}});
        for name in TEXT_BACKGROUNDS {
            good["color"][*name] = json!({"light": "#FFFFFF", "dark": "#000000"});
        }
        assert_eq!(low_contrast(&good), Ok(vec![]));
        for name in ["text-3", "diff-add-text", "code-com", "added-later"] {
            let mut tokens = good.clone();
            tokens["color"][name] = json!({"light": "#000000", "dark": "#FFFFFF"});
            assert_eq!(low_contrast(&tokens), Ok(vec![]), "{name}");
            tokens["color"][name]["light"] = json!("#999999");
            let found = low_contrast(&tokens).expect("all colours are opaque");
            assert_eq!(found.len(), TEXT_BACKGROUNDS.len(), "{name}");
            assert!(found[0].starts_with(&format!("light: {name} on bg has contrast 2.85")));
            tokens["color"][name] = json!({});
            assert!(low_contrast(&tokens).is_err(), "{name}");
        }
        assert!(low_contrast(&json!({})).is_err());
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

    #[test]
    fn lightness_matches_cie_reference_points() {
        assert!((lightness(0.0) - 0.0).abs() < 1e-9);
        assert!((lightness(0.005) - 0.005 * (24389.0 / 27.0)).abs() < 1e-9);
        assert!((lightness(1.0) - 100.0).abs() < 1e-9);
        assert!((lightness(0.184_186_518_512_444_16) - 50.0).abs() < 1e-6);
    }

    #[test]
    fn semantic_colours_with_near_identical_lightness_are_reported() {
        let distinct = json!({
            "color": {
                "danger": {"light": "#B3322A", "dark": "#F07D72"},
                "warning": {"light": "#8F560A", "dark": "#E2AA55"},
                "accent": {"light": "#2E59B5", "dark": "#86A8F0"}
            }
        });
        assert_eq!(low_lightness_separation(&distinct), Ok(vec![]));

        let colliding = json!({
            "color": {
                "danger": {"light": "#666666", "dark": "#F07D72"},
                "warning": {"light": "#676767", "dark": "#E2AA55"},
                "accent": {"light": "#2E59B5", "dark": "#86A8F0"}
            }
        });
        let found = low_lightness_separation(&colliding).expect("all colours are opaque");
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("light: danger"));
        assert!(found[0].contains("and warning"));
    }
}
