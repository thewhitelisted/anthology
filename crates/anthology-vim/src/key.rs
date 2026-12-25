use std::fmt;

use thiserror::Error;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum KeyCode {
    Char(char),
    Esc,
    Enter,
    Tab,
    Backspace,
    Delete,
    Up,
    Down,
    Left,
    Right,
    Home,
    End,
    PageUp,
    PageDown,
    Function(u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Modifiers {
    pub ctrl: bool,
    pub alt: bool,
    pub shift: bool,
}

impl Modifiers {
    pub const NONE: Modifiers = Modifiers {
        ctrl: false,
        alt: false,
        shift: false,
    };
    pub const CTRL: Modifiers = Modifiers {
        ctrl: true,
        alt: false,
        shift: false,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum KeyError {
    #[error(
        "shift is already part of {0:?}: send the shifted character without the shift modifier"
    )]
    ShiftOnCharacter(char),
    #[error(
        "{0:?} is a control character: send the named key (Enter, Tab, Esc, Backspace) instead"
    )]
    ControlCharacter(char),
    #[error("ctrl with {0:?}: send the lowercase letter, Vim does not tell them apart")]
    UppercaseWithCtrl(char),
    #[error("F{0} is not a function key: they run from F1 to F24")]
    FunctionKey(u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Key {
    code: KeyCode,
    modifiers: Modifiers,
}

impl Key {
    pub fn new(code: KeyCode, modifiers: Modifiers) -> Result<Key, KeyError> {
        match code {
            KeyCode::Char(c) if c.is_control() => return Err(KeyError::ControlCharacter(c)),
            KeyCode::Char(c) if modifiers.shift => return Err(KeyError::ShiftOnCharacter(c)),
            KeyCode::Char(c) if modifiers.ctrl && c.is_ascii_uppercase() => {
                return Err(KeyError::UppercaseWithCtrl(c));
            }
            KeyCode::Function(n) if !(1..=24).contains(&n) => {
                return Err(KeyError::FunctionKey(n));
            }
            _ => {}
        }
        Ok(Key { code, modifiers })
    }

    pub fn char(c: char) -> Result<Key, KeyError> {
        Key::new(KeyCode::Char(c), Modifiers::NONE)
    }

    pub fn code(&self) -> KeyCode {
        self.code
    }

    pub fn modifiers(&self) -> Modifiers {
        self.modifiers
    }
}

fn char_name(c: char) -> Option<&'static str> {
    match c {
        ' ' => Some("Space"),
        '<' => Some("lt"),
        '\\' => Some("Bslash"),
        '|' => Some("Bar"),
        _ => None,
    }
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Modifiers { ctrl, alt, shift } = self.modifiers;
        let name = match self.code {
            KeyCode::Char(c) => match (char_name(c), ctrl || alt) {
                (None, false) => return write!(f, "{c}"),
                (Some(name), _) => name.to_owned(),
                (None, true) => c.to_string(),
            },
            KeyCode::Esc => "Esc".to_owned(),
            KeyCode::Enter => "CR".to_owned(),
            KeyCode::Tab => "Tab".to_owned(),
            KeyCode::Backspace => "BS".to_owned(),
            KeyCode::Delete => "Del".to_owned(),
            KeyCode::Up => "Up".to_owned(),
            KeyCode::Down => "Down".to_owned(),
            KeyCode::Left => "Left".to_owned(),
            KeyCode::Right => "Right".to_owned(),
            KeyCode::Home => "Home".to_owned(),
            KeyCode::End => "End".to_owned(),
            KeyCode::PageUp => "PageUp".to_owned(),
            KeyCode::PageDown => "PageDown".to_owned(),
            KeyCode::Function(n) => format!("F{n}"),
        };
        let prefix: String = [(ctrl, "C-"), (alt, "M-"), (shift, "S-")]
            .iter()
            .filter(|(on, _)| *on)
            .map(|(_, text)| *text)
            .collect();
        write!(f, "<{prefix}{name}>")
    }
}
