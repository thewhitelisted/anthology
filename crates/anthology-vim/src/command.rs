use std::fmt;
use std::num::NonZeroUsize;

use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CommandName(String);

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error(
    "{0:?} is not a command name: use two or more dot-separated parts, each a lowercase ASCII letter followed by lowercase letters, digits or underscores, like \"agenda.toggle\""
)]
pub struct CommandNameError(pub String);

fn is_part(part: &str) -> bool {
    let mut chars = part.chars();
    chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

impl CommandName {
    pub fn new(name: &str) -> Result<CommandName, CommandNameError> {
        let parts: Vec<&str> = name.split('.').collect();
        if parts.len() < 2 || !parts.iter().all(|part| is_part(part)) {
            return Err(CommandNameError(name.to_owned()));
        }
        Ok(CommandName(name.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for CommandName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

pub trait CommandCatalogue {
    fn label(&self, name: &CommandName) -> Option<String>;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    pub name: CommandName,
    pub count: Option<NonZeroUsize>,
}
