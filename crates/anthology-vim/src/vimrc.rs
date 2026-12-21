use std::collections::HashMap;

use crate::command::CommandName;
use crate::config::{ClipboardMode, KeyMapping, MapTarget, VimConfig, parse_key_sequence};
use crate::key::{Key, KeyCode};
use crate::mode::MapMode;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VimrcImport {
    pub config: VimConfig,
    pub toml: String,
    pub warnings: Vec<String>,
}

struct RawMapEntry {
    line: usize,
    lhs: String,
    rhs: String,
}

pub fn import_vimrc(src: &str) -> VimrcImport {
    let mut config = VimConfig::default();
    let mut warnings = Vec::new();
    let mut leader_raw: Option<String> = None;
    let mut raw_maps: HashMap<MapMode, Vec<RawMapEntry>> = HashMap::new();

    for (idx, raw_line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with('"') {
            continue;
        }
        let line = trimmed.strip_prefix(':').unwrap_or(trimmed).trim_start();
        if line.is_empty() || line.starts_with('"') {
            continue;
        }
        let (cmd, rest) = split_first_word(line);
        match cmd {
            "set" | "setlocal" => {
                parse_set_line(rest, line_no, &mut config, &mut warnings);
            }
            "let" => {
                parse_let_line(rest, line_no, &mut config, &mut leader_raw, &mut warnings);
            }
            "nnoremap" | "nnore" => {
                parse_map_line(MapMode::Normal, rest, line_no, &mut raw_maps, &mut warnings);
            }
            "inoremap" | "inore" => {
                parse_map_line(MapMode::Insert, rest, line_no, &mut raw_maps, &mut warnings);
            }
            "vnoremap" | "vnore" | "xnoremap" | "xnore" => {
                parse_map_line(MapMode::Visual, rest, line_no, &mut raw_maps, &mut warnings);
            }
            "onoremap" | "onore" => {
                parse_map_line(
                    MapMode::OperatorPending,
                    rest,
                    line_no,
                    &mut raw_maps,
                    &mut warnings,
                );
            }
            _ => {
                warnings.push(format!("line {line_no}: unsupported directive {trimmed:?}"));
            }
        }
    }

    let mut canonical_maps: HashMap<MapMode, Vec<(String, String)>> = HashMap::new();
    for mode in [
        MapMode::Normal,
        MapMode::Insert,
        MapMode::Visual,
        MapMode::OperatorPending,
    ] {
        let Some(entries) = raw_maps.remove(&mode) else {
            continue;
        };
        let mut resolved: Vec<KeyMapping> = Vec::new();
        let mut rendered: Vec<(String, String)> = Vec::new();
        for entry in entries {
            let lhs = match parse_key_sequence(&entry.lhs, config.leader) {
                Ok(keys) if !keys.is_empty() => keys,
                _ => {
                    warnings.push(format!(
                        "line {}: invalid mapping LHS {:?}",
                        entry.line, entry.lhs
                    ));
                    continue;
                }
            };
            let rhs = if let Ok(cmd) = CommandName::new(&entry.rhs) {
                MapTarget::Command(cmd)
            } else {
                match parse_key_sequence(&entry.rhs, config.leader) {
                    Ok(keys) if !keys.is_empty() => MapTarget::Keys(keys),
                    _ => {
                        warnings.push(format!(
                            "line {}: invalid mapping RHS {:?}",
                            entry.line, entry.rhs
                        ));
                        continue;
                    }
                }
            };
            if let Some(pos) = resolved.iter().position(|m| m.lhs == lhs) {
                warnings.push(format!(
                    "line {}: shadowed mapping for {:?} in {mode:?}; last wins",
                    entry.line, entry.lhs
                ));
                resolved[pos].rhs = rhs;
                rendered[pos] = (entry.lhs, entry.rhs);
            } else {
                resolved.push(KeyMapping { lhs, rhs });
                rendered.push((entry.lhs, entry.rhs));
            }
        }
        if !resolved.is_empty() {
            config.maps.insert(mode, resolved);
            canonical_maps.insert(mode, rendered);
        }
    }

    let toml = render_canonical_toml(&config, leader_raw.as_deref(), &canonical_maps);
    VimrcImport {
        config,
        toml,
        warnings,
    }
}

fn split_first_word(s: &str) -> (&str, &str) {
    match s.find(char::is_whitespace) {
        Some(idx) => (&s[..idx], s[idx..].trim_start()),
        None => (s, ""),
    }
}

fn strip_trailing_vim_comment(s: &str) -> &str {
    let mut in_single = false;
    let mut in_double = false;
    let mut prev_ws = true;
    for (i, c) in s.char_indices() {
        if !in_single && !in_double && c == '"' && prev_ws {
            return s[..i].trim_end();
        }
        match c {
            '\'' if !in_double => in_single = !in_single,
            '"' if !in_single => in_double = !in_double,
            _ => {}
        }
        prev_ws = c.is_whitespace();
    }
    s.trim_end()
}

fn parse_set_line(rest: &str, line_no: usize, config: &mut VimConfig, warnings: &mut Vec<String>) {
    let cleaned = strip_trailing_vim_comment(rest);
    if cleaned.is_empty() {
        warnings.push(format!("line {line_no}: empty set directive"));
        return;
    }
    for token in cleaned.split_whitespace() {
        if let Some((name, op, value)) = split_set_assignment(token) {
            match name {
                "clipboard" | "cb" => {
                    apply_clipboard_option(op, value, line_no, config, warnings);
                }
                "timeoutlen" | "tm" => match value.parse::<u64>() {
                    Ok(ms) => config.timeout_ms = ms,
                    Err(_) => warnings.push(format!(
                        "line {line_no}: invalid timeoutlen value {value:?}"
                    )),
                },
                _ => {
                    warnings.push(format!("line {line_no}: unsupported set option {token:?}"));
                }
            }
        } else {
            match token {
                "ignorecase" | "ic" => config.ignorecase = true,
                "noignorecase" | "noic" => config.ignorecase = false,
                "smartcase" | "scs" => config.smartcase = true,
                "nosmartcase" | "noscs" => config.smartcase = false,
                "number" | "nu" => config.number = true,
                "nonumber" | "nonu" => config.number = false,
                "relativenumber" | "rnu" => config.relativenumber = true,
                "norelativenumber" | "nornu" => config.relativenumber = false,
                _ => {
                    warnings.push(format!("line {line_no}: unsupported set option {token:?}"));
                }
            }
        }
    }
}

fn split_set_assignment(token: &str) -> Option<(&str, &str, &str)> {
    for op in ["+=", "^=", "-=", "=", ":"] {
        if let Some((name, value)) = token.split_once(op)
            && !name.is_empty()
        {
            return Some((name, op, value));
        }
    }
    None
}

fn apply_clipboard_option(
    op: &str,
    value: &str,
    line_no: usize,
    config: &mut VimConfig,
    warnings: &mut Vec<String>,
) {
    if op == "-=" {
        warnings.push(format!(
            "line {line_no}: unsupported clipboard removal {value:?}"
        ));
        return;
    }
    if value.is_empty() {
        if op == "=" || op == ":" {
            config.clipboard = ClipboardMode::Separate;
        }
        return;
    }
    let has_system_clipboard = value
        .split(',')
        .map(str::trim)
        .any(|item| item == "unnamed" || item == "unnamedplus");
    if has_system_clipboard {
        config.clipboard = ClipboardMode::UnnamedPlus;
    } else {
        warnings.push(format!(
            "line {line_no}: unsupported clipboard option {value:?}"
        ));
    }
}

fn parse_let_line(
    rest: &str,
    line_no: usize,
    config: &mut VimConfig,
    leader_raw: &mut Option<String>,
    warnings: &mut Vec<String>,
) {
    let Some((lhs, rhs)) = rest.split_once('=') else {
        warnings.push(format!(
            "line {line_no}: unsupported let directive {rest:?}"
        ));
        return;
    };
    let var = lhs.trim();
    if var != "mapleader" && var != "g:mapleader" {
        warnings.push(format!("line {line_no}: unsupported let variable {var:?}"));
        return;
    }
    let Some(unquoted) = parse_vim_string_prefix(rhs.trim()) else {
        warnings.push(format!("line {line_no}: invalid mapleader value {rhs:?}"));
        return;
    };
    match parse_key_sequence(&unquoted, config.leader) {
        Ok(keys) if keys.len() == 1 => {
            config.leader = keys[0];
            *leader_raw = Some(unquoted);
        }
        _ => {
            warnings.push(format!(
                "line {line_no}: invalid mapleader key {unquoted:?}"
            ));
        }
    }
}

fn parse_vim_string_prefix(raw: &str) -> Option<String> {
    let mut chars = raw.char_indices();
    let (_, quote) = chars.next()?;
    if quote == '\'' {
        let mut out = String::new();
        while let Some((idx, c)) = chars.next() {
            if c == '\'' {
                if raw[idx + 1..].starts_with('\'') {
                    chars.next();
                    out.push('\'');
                } else {
                    let tail = raw[idx + 1..].trim();
                    if tail.is_empty() || tail.starts_with('"') {
                        return Some(out);
                    }
                    return None;
                }
            } else {
                out.push(c);
            }
        }
        return None;
    }
    if quote == '"' {
        let mut out = String::new();
        while let Some((idx, c)) = chars.next() {
            if c == '\\' {
                match chars.next()?.1 {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    't' => out.push('\t'),
                    'n' => out.push('\n'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else if c == '"' {
                let tail = raw[idx + 1..].trim();
                if tail.is_empty() || tail.starts_with('"') {
                    return Some(out);
                }
                return None;
            } else {
                out.push(c);
            }
        }
        return None;
    }
    None
}

fn parse_map_line(
    mode: MapMode,
    rest: &str,
    line_no: usize,
    raw_maps: &mut HashMap<MapMode, Vec<RawMapEntry>>,
    warnings: &mut Vec<String>,
) {
    let mut remaining = rest.trim_start();
    loop {
        let (word, after) = split_first_word(remaining);
        let lower = word.to_ascii_lowercase();
        match lower.as_str() {
            "<silent>" | "<nowait>" | "<unique>" | "<buffer>" => {
                remaining = after;
            }
            "<expr>" | "<script>" => {
                warnings.push(format!("line {line_no}: unsupported mapping flag {word:?}"));
                return;
            }
            _ => break,
        }
    }
    let (lhs, rhs) = split_first_word(remaining);
    let rhs = rhs.trim();
    if lhs.is_empty() || rhs.is_empty() {
        warnings.push(format!("line {line_no}: incomplete mapping {rest:?}"));
        return;
    }
    raw_maps.entry(mode).or_default().push(RawMapEntry {
        line: line_no,
        lhs: lhs.to_owned(),
        rhs: rhs.to_owned(),
    });
}

fn render_canonical_toml(
    config: &VimConfig,
    leader_raw: Option<&str>,
    maps: &HashMap<MapMode, Vec<(String, String)>>,
) -> String {
    let mut out = String::new();
    out.push_str("[vim]\n");
    let leader_str = match leader_raw {
        Some(raw) => raw.to_owned(),
        None => format_leader_key(config.leader),
    };
    out.push_str(&format!("leader = {}\n", toml_quote(&leader_str)));
    let clipboard_str = match config.clipboard {
        ClipboardMode::Separate => "separate",
        ClipboardMode::UnnamedPlus => "unnamedplus",
    };
    out.push_str(&format!("clipboard = \"{clipboard_str}\"\n"));
    out.push_str(&format!("ignorecase = {}\n", config.ignorecase));
    out.push_str(&format!("smartcase = {}\n", config.smartcase));
    out.push_str(&format!("number = {}\n", config.number));
    out.push_str(&format!("relativenumber = {}\n", config.relativenumber));
    out.push_str(&format!("timeout_ms = {}\n", config.timeout_ms));

    for (mode, section) in [
        (MapMode::Normal, "vim.maps.normal"),
        (MapMode::Insert, "vim.maps.insert"),
        (MapMode::Visual, "vim.maps.visual"),
        (MapMode::OperatorPending, "vim.maps.operator_pending"),
    ] {
        if let Some(entries) = maps.get(&mode)
            && !entries.is_empty()
        {
            out.push_str(&format!("\n[{section}]\n"));
            for (lhs, rhs) in entries {
                out.push_str(&format!("{} = {}\n", toml_quote(lhs), toml_quote(rhs)));
            }
        }
    }

    out
}

fn format_leader_key(key: Key) -> String {
    if key.code() == KeyCode::Char(' ') && key.modifiers() == crate::key::Modifiers::NONE {
        " ".to_owned()
    } else {
        key.to_string()
    }
}

fn toml_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}
