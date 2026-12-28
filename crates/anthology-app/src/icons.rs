use std::borrow::Cow;

use gpui::{AssetSource, Hsla, Result, SharedString, Svg, prelude::*, px, svg};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Icon {
    Sidebar,
    Folder,
    FileText,
    File,
    ChevronRight,
    ChevronDown,
    Agenda,
    Link,
    History,
    GitCommit,
    Lock,
    AlertTriangle,
    Search,
    Command,
    Cloud,
    Sliders,
    Close,
    Check,
    Calendar,
    Flag,
    Repeat,
}

impl Icon {
    pub const ALL: &[Self] = &[
        Self::Sidebar,
        Self::Folder,
        Self::FileText,
        Self::File,
        Self::ChevronRight,
        Self::ChevronDown,
        Self::Agenda,
        Self::Link,
        Self::History,
        Self::GitCommit,
        Self::Lock,
        Self::AlertTriangle,
        Self::Search,
        Self::Command,
        Self::Cloud,
        Self::Sliders,
        Self::Close,
        Self::Check,
        Self::Calendar,
        Self::Flag,
        Self::Repeat,
    ];

    pub const fn path(self) -> &'static str {
        match self {
            Self::Sidebar => "icons/sidebar.svg",
            Self::Folder => "icons/folder.svg",
            Self::FileText => "icons/file-text.svg",
            Self::File => "icons/file.svg",
            Self::ChevronRight => "icons/chevron-right.svg",
            Self::ChevronDown => "icons/chevron-down.svg",
            Self::Agenda => "icons/agenda.svg",
            Self::Link => "icons/link.svg",
            Self::History => "icons/history.svg",
            Self::GitCommit => "icons/git-commit.svg",
            Self::Lock => "icons/lock.svg",
            Self::AlertTriangle => "icons/alert-triangle.svg",
            Self::Search => "icons/search.svg",
            Self::Command => "icons/command.svg",
            Self::Cloud => "icons/cloud.svg",
            Self::Sliders => "icons/sliders.svg",
            Self::Close => "icons/x.svg",
            Self::Check => "icons/check.svg",
            Self::Calendar => "icons/calendar.svg",
            Self::Flag => "icons/flag.svg",
            Self::Repeat => "icons/repeat.svg",
        }
    }

    pub const fn bytes(self) -> &'static [u8] {
        match self {
            Self::Sidebar => include_bytes!("../assets/icons/sidebar.svg"),
            Self::Folder => include_bytes!("../assets/icons/folder.svg"),
            Self::FileText => include_bytes!("../assets/icons/file-text.svg"),
            Self::File => include_bytes!("../assets/icons/file.svg"),
            Self::ChevronRight => include_bytes!("../assets/icons/chevron-right.svg"),
            Self::ChevronDown => include_bytes!("../assets/icons/chevron-down.svg"),
            Self::Agenda => include_bytes!("../assets/icons/agenda.svg"),
            Self::Link => include_bytes!("../assets/icons/link.svg"),
            Self::History => include_bytes!("../assets/icons/history.svg"),
            Self::GitCommit => include_bytes!("../assets/icons/git-commit.svg"),
            Self::Lock => include_bytes!("../assets/icons/lock.svg"),
            Self::AlertTriangle => include_bytes!("../assets/icons/alert-triangle.svg"),
            Self::Search => include_bytes!("../assets/icons/search.svg"),
            Self::Command => include_bytes!("../assets/icons/command.svg"),
            Self::Cloud => include_bytes!("../assets/icons/cloud.svg"),
            Self::Sliders => include_bytes!("../assets/icons/sliders.svg"),
            Self::Close => include_bytes!("../assets/icons/x.svg"),
            Self::Check => include_bytes!("../assets/icons/check.svg"),
            Self::Calendar => include_bytes!("../assets/icons/calendar.svg"),
            Self::Flag => include_bytes!("../assets/icons/flag.svg"),
            Self::Repeat => include_bytes!("../assets/icons/repeat.svg"),
        }
    }

    pub fn render(self, size: f32, color: Hsla) -> Svg {
        svg()
            .path(self.path())
            .size(px(size))
            .flex_none()
            .text_color(color)
    }
}

pub struct IconAssets;

impl AssetSource for IconAssets {
    fn load(&self, path: &str) -> Result<Option<Cow<'static, [u8]>>> {
        for &icon in Icon::ALL {
            if icon.path() == path {
                return Ok(Some(Cow::Borrowed(icon.bytes())));
            }
        }
        Ok(None)
    }

    fn list(&self, _path: &str) -> Result<Vec<SharedString>> {
        Ok(Icon::ALL
            .iter()
            .map(|icon| SharedString::from(icon.path()))
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_icon_asset_loads_as_svg() {
        let assets = IconAssets;
        for &icon in Icon::ALL {
            let loaded = assets
                .load(icon.path())
                .expect("asset lookup succeeds")
                .expect("icon asset is embedded");
            let text = std::str::from_utf8(&loaded).expect("icon svg is valid utf-8");
            assert!(text.contains("<svg"), "{} missing <svg", icon.path());
            assert!(text.contains("</svg>"), "{} missing </svg>", icon.path());
        }
        assert!(
            assets
                .load("icons/does-not-exist.svg")
                .expect("ok")
                .is_none()
        );
    }
}
