use std::collections::HashMap;

use thiserror::Error;

use crate::command::{CommandCatalogue, CommandName, CommandNameError};
use crate::key::{Key, KeyCode, KeyError, Modifiers};
use crate::mode::MapMode;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ClipboardMode {
    #[default]
    Separate,
    UnnamedPlus,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapTarget {
    Keys(Vec<Key>),
    Command(CommandName),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyMapping {
    pub lhs: Vec<Key>,
    pub rhs: MapTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VimConfig {
    pub enabled: bool,
    pub leader: Key,
    pub clipboard: ClipboardMode,
    pub ignorecase: bool,
    pub smartcase: bool,
    pub clear_search_on_esc: bool,
    pub number: bool,
    pub relativenumber: bool,
    pub timeout_ms: u64,
    pub which_key_delay_ms: u64,
    pub maps: HashMap<MapMode, Vec<KeyMapping>>,
}

impl Default for VimConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            leader: Key::char(' ').unwrap_or_else(|_| {
                Key::new(KeyCode::Esc, Modifiers::NONE).unwrap_or_else(|_| unreachable!())
            }),
            clipboard: ClipboardMode::Separate,
            ignorecase: true,
            smartcase: true,
            clear_search_on_esc: false,
            number: false,
            relativenumber: false,
            timeout_ms: 500,
            which_key_delay_ms: 300,
            maps: HashMap::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ConfigError {
    #[error("line {line}: {message}")]
    Parse { line: usize, message: String },
    #[error("invalid key notation {0:?}")]
    InvalidKeyNotation(String),
    #[error(transparent)]
    Key(#[from] KeyError),
    #[error(transparent)]
    CommandName(#[from] CommandNameError),
    #[error("unknown command {0:?}")]
    UnknownCommand(String),
    #[error("invalid clipboard mode {0:?}: expected \"separate\" or \"unnamedplus\"")]
    InvalidClipboard(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfigLoad {
    pub config: VimConfig,
    pub warnings: Vec<String>,
}

pub fn parse_key_sequence(input: &str, leader: Key) -> Result<Vec<Key>, ConfigError> {
    let mut keys = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '<' {
            let mut token = String::new();
            let mut closed = false;
            for next in chars.by_ref() {
                if next == '>' {
                    closed = true;
                    break;
                }
                token.push(next);
            }
            if !closed || token.is_empty() {
                return Err(ConfigError::InvalidKeyNotation(format!("<{token}")));
            }
            if token.eq_ignore_ascii_case("leader") {
                keys.push(leader);
            } else {
                keys.push(parse_angle_key(&token)?);
            }
        } else {
            keys.push(Key::char(c)?);
        }
    }
    Ok(keys)
}

fn parse_angle_key(token: &str) -> Result<Key, ConfigError> {
    let mut rest = token;
    let mut mods = Modifiers::NONE;
    loop {
        if let Some(after) = rest.strip_prefix("C-").or_else(|| rest.strip_prefix("c-")) {
            mods.ctrl = true;
            rest = after;
        } else if let Some(after) = rest
            .strip_prefix("M-")
            .or_else(|| rest.strip_prefix("m-"))
            .or_else(|| rest.strip_prefix("A-"))
            .or_else(|| rest.strip_prefix("a-"))
        {
            mods.alt = true;
            rest = after;
        } else if let Some(after) = rest.strip_prefix("S-").or_else(|| rest.strip_prefix("s-")) {
            mods.shift = true;
            rest = after;
        } else {
            break;
        }
    }
    let code = match rest.to_ascii_lowercase().as_str() {
        "esc" => KeyCode::Esc,
        "cr" | "enter" | "return" => KeyCode::Enter,
        "tab" => KeyCode::Tab,
        "bs" | "backspace" => KeyCode::Backspace,
        "del" | "delete" => KeyCode::Delete,
        "space" => KeyCode::Char(' '),
        "lt" => KeyCode::Char('<'),
        "bslash" => KeyCode::Char('\\'),
        "bar" => KeyCode::Char('|'),
        "up" => KeyCode::Up,
        "down" => KeyCode::Down,
        "left" => KeyCode::Left,
        "right" => KeyCode::Right,
        "home" => KeyCode::Home,
        "end" => KeyCode::End,
        "pageup" => KeyCode::PageUp,
        "pagedown" => KeyCode::PageDown,
        other => {
            if let Some(num) = other.strip_prefix('f')
                && let Ok(n) = num.parse::<u8>()
            {
                KeyCode::Function(n)
            } else {
                let mut iter = rest.chars();
                match (iter.next(), iter.next()) {
                    (Some(ch), None) => KeyCode::Char(ch),
                    _ => return Err(ConfigError::InvalidKeyNotation(format!("<{token}>"))),
                }
            }
        }
    };
    Ok(Key::new(code, mods)?)
}

impl VimConfig {
    pub fn parse_toml(
        src: &str,
        catalogue: Option<&dyn CommandCatalogue>,
    ) -> Result<ConfigLoad, ConfigError> {
        let mut config = VimConfig::default();
        let mut warnings = Vec::new();
        let mut raw_maps: Vec<(MapMode, usize, String, String)> = Vec::new();

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Section {
            Other,
            Vim,
            Maps(MapMode),
        }

        let mut section = Section::Other;
        for (idx, raw_line) in src.lines().enumerate() {
            let line_no = idx + 1;
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                let name = line[1..line.len() - 1].trim();
                section = match name {
                    "vim" => Section::Vim,
                    "vim.maps.normal" => Section::Maps(MapMode::Normal),
                    "vim.maps.insert" => Section::Maps(MapMode::Insert),
                    "vim.maps.visual" => Section::Maps(MapMode::Visual),
                    "vim.maps.operator_pending" => Section::Maps(MapMode::OperatorPending),
                    _ => Section::Other,
                };
                continue;
            }
            if section == Section::Other {
                continue;
            }
            let Some((raw_key, raw_val)) = split_toml_kv(line) else {
                return Err(ConfigError::Parse {
                    line: line_no,
                    message: "expected key = value".to_owned(),
                });
            };
            let key = unquote_toml_key(raw_key.trim(), line_no)?;
            let val = raw_val.trim();
            match section {
                Section::Other => {}
                Section::Vim => match key.as_str() {
                    "enabled" => config.enabled = parse_bool(val, line_no)?,
                    "leader" => {
                        let s = parse_string(val, line_no)?;
                        let parsed = parse_key_sequence(&s, config.leader)?;
                        if parsed.len() != 1 {
                            return Err(ConfigError::InvalidKeyNotation(s));
                        }
                        config.leader = parsed[0];
                    }
                    "clipboard" => {
                        let s = parse_string(val, line_no)?;
                        config.clipboard = match s.as_str() {
                            "separate" => ClipboardMode::Separate,
                            "unnamedplus" => ClipboardMode::UnnamedPlus,
                            _ => return Err(ConfigError::InvalidClipboard(s)),
                        };
                    }
                    "ignorecase" => config.ignorecase = parse_bool(val, line_no)?,
                    "smartcase" => config.smartcase = parse_bool(val, line_no)?,
                    "clear_search_on_esc" => config.clear_search_on_esc = parse_bool(val, line_no)?,
                    "number" => config.number = parse_bool(val, line_no)?,
                    "relativenumber" => config.relativenumber = parse_bool(val, line_no)?,
                    "timeout_ms" => config.timeout_ms = parse_u64(val, line_no)?,
                    "which_key_delay_ms" => config.which_key_delay_ms = parse_u64(val, line_no)?,
                    other => {
                        warnings.push(format!("line {line_no}: unknown [vim] option {other:?}"));
                    }
                },
                Section::Maps(map_mode) => {
                    let rhs = parse_string(val, line_no)?;
                    raw_maps.push((map_mode, line_no, key, rhs));
                }
            }
        }

        for (map_mode, line_no, lhs_str, rhs_str) in raw_maps {
            let lhs = parse_key_sequence(&lhs_str, config.leader)?;
            if lhs.is_empty() {
                return Err(ConfigError::Parse {
                    line: line_no,
                    message: "empty mapping LHS".to_owned(),
                });
            }
            let rhs = if let Ok(cmd) = CommandName::new(&rhs_str) {
                if let Some(cat) = catalogue
                    && cat.label(&cmd).is_none()
                {
                    return Err(ConfigError::UnknownCommand(rhs_str));
                }
                MapTarget::Command(cmd)
            } else {
                MapTarget::Keys(parse_key_sequence(&rhs_str, config.leader)?)
            };
            let list = config.maps.entry(map_mode).or_default();
            if let Some(existing) = list.iter_mut().find(|m| m.lhs == lhs) {
                warnings.push(format!(
                    "line {line_no}: duplicate mapping for {lhs_str:?} in {map_mode:?}; last wins"
                ));
                existing.rhs = rhs;
            } else {
                list.push(KeyMapping { lhs, rhs });
            }
        }

        Ok(ConfigLoad { config, warnings })
    }
}

fn split_toml_kv(line: &str) -> Option<(&str, &str)> {
    let mut in_quotes = false;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match c {
            '\\' if in_quotes => escaped = true,
            '"' => in_quotes = !in_quotes,
            '=' if !in_quotes => return Some((&line[..i], &line[i + 1..])),
            _ => {}
        }
    }
    None
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_quotes = false;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match c {
            '\\' if in_quotes => escaped = true,
            '"' => in_quotes = !in_quotes,
            '#' if !in_quotes => return &line[..i],
            _ => {}
        }
    }
    line
}

fn unquote_toml_key(raw: &str, line: usize) -> Result<String, ConfigError> {
    if raw.starts_with('"') {
        parse_string(raw, line)
    } else if raw.is_empty() {
        Err(ConfigError::Parse {
            line,
            message: "empty key".to_owned(),
        })
    } else {
        Ok(raw.to_owned())
    }
}

fn parse_string(raw: &str, line: usize) -> Result<String, ConfigError> {
    if !raw.starts_with('"') || !raw.ends_with('"') || raw.len() < 2 {
        return Err(ConfigError::Parse {
            line,
            message: format!("expected quoted string, got {raw:?}"),
        });
    }
    let inner = &raw[1..raw.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => {
                    return Err(ConfigError::Parse {
                        line,
                        message: "trailing backslash in string".to_owned(),
                    });
                }
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn parse_bool(raw: &str, line: usize) -> Result<bool, ConfigError> {
    match raw {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(ConfigError::Parse {
            line,
            message: format!("expected boolean, got {raw:?}"),
        }),
    }
}

fn parse_u64(raw: &str, line: usize) -> Result<u64, ConfigError> {
    raw.parse::<u64>().map_err(|_| ConfigError::Parse {
        line,
        message: format!("expected unsigned integer, got {raw:?}"),
    })
}
