use crate::config::ClipboardMode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterName {
    /// Unnamed register `""`.
    Unnamed,
    /// System clipboard register `"+` / `"*`.
    SystemClipboard,
    /// Black-hole register `"_`.
    BlackHole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterContent {
    pub text: String,
    pub linewise: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegisterStore {
    unnamed: Option<RegisterContent>,
    system: Option<RegisterContent>,
}

impl RegisterStore {
    pub fn write(
        &mut self,
        target: Option<RegisterName>,
        content: RegisterContent,
        clipboard: ClipboardMode,
    ) {
        match target {
            Some(RegisterName::BlackHole) => {}
            Some(RegisterName::SystemClipboard) => {
                self.system = Some(content);
            }
            Some(RegisterName::Unnamed) => {
                if clipboard == ClipboardMode::UnnamedPlus {
                    self.system = Some(content.clone());
                }
                self.unnamed = Some(content);
            }
            None => {
                if clipboard == ClipboardMode::UnnamedPlus {
                    self.system = Some(content.clone());
                }
                self.unnamed = Some(content);
            }
        }
    }

    pub fn read(
        &self,
        target: Option<RegisterName>,
        clipboard: ClipboardMode,
    ) -> Option<&RegisterContent> {
        match target {
            Some(RegisterName::BlackHole) => None,
            Some(RegisterName::SystemClipboard) => self.system.as_ref(),
            Some(RegisterName::Unnamed) => self.unnamed.as_ref(),
            None => match clipboard {
                ClipboardMode::Separate => self.unnamed.as_ref(),
                ClipboardMode::UnnamedPlus => self.system.as_ref().or(self.unnamed.as_ref()),
            },
        }
    }

    pub fn unnamed(&self) -> Option<&RegisterContent> {
        self.unnamed.as_ref()
    }

    pub fn system(&self) -> Option<&RegisterContent> {
        self.system.as_ref()
    }

    pub fn set_system(&mut self, content: RegisterContent) {
        self.system = Some(content);
    }
}
