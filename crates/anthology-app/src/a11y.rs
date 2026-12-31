use std::env;
use std::time::Duration;

use gpui::{AnyView, App, Context, Render, SharedString, Window, div, prelude::*, px};

use crate::theme::EditorTheme;

pub const REDUCED_MOTION_ENV: &str = "ANTHOLOGY_REDUCED_MOTION";

pub const LABEL_SHOW_SIDEBAR: &str = "Show sidebar (\u{2303}\u{2318}S)";
pub const LABEL_HIDE_SIDEBAR: &str = "Hide sidebar (\u{2303}\u{2318}S)";
pub const LABEL_CLOSE_TAB: &str = "Close tab (\u{2318}W)";
pub const LABEL_CLOSE_DIRTY_TAB: &str = "Unsaved changes \u{2014} click to close tab (\u{2318}W)";
pub const LABEL_TAB_DOWNLOADING: &str = "Downloading from iCloud";
pub const LABEL_READ_ONLY_NON_UTF8: &str = "Read-only: file is not valid UTF-8";
pub const LABEL_TOGGLE_AGENDA: &str = "Toggle Agenda (\u{2318}J)";
pub const LABEL_TOGGLE_BACKLINKS: &str = "Toggle Backlinks (\u{2325}\u{2318}B)";
pub const LABEL_TOGGLE_VERSIONS: &str = "Toggle Previous Versions (\u{2325}\u{2318}H)";
pub const LABEL_AGENDA_CHECKBOX: &str = "Mark task done";
pub const LABEL_AGENDA_REPEAT: &str = "Repeating task";
pub const LABEL_DISMISS_NOTICE: &str = "Dismiss notice";
pub const LABEL_CLOSE_VERSIONS_PANEL: &str = "Close Previous Versions";
pub const LABEL_REMOVE_MISSING_VAULT: &str = "Remove missing vault from recents";

pub fn agenda_ignored_token_label(token: Option<&str>) -> String {
    match token {
        Some(tok) if !tok.is_empty() => format!("Ignored token: {tok}. Open the line"),
        _ => "Ignored token: invalid task metadata. Open the line".to_owned(),
    }
}

pub fn agenda_section_flagged_label(count: usize) -> String {
    if count == 1 {
        "1 task with ignored token. Open a flagged line to inspect".to_owned()
    } else {
        format!("{count} tasks with ignored tokens. Open a flagged line to inspect")
    }
}

pub fn parse_reduced_motion_value(raw: &str) -> Option<bool> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "1" | "true" | "yes" | "on" => Some(true),
        "0" | "false" | "no" | "off" => Some(false),
        _ => None,
    }
}

pub fn resolve_reduced_motion(
    env_override: Option<&str>,
    system_pref: impl FnOnce() -> bool,
) -> bool {
    if let Some(raw) = env_override
        && let Some(parsed) = parse_reduced_motion_value(raw)
    {
        return parsed;
    }
    system_pref()
}

pub fn prefers_reduced_motion() -> bool {
    let env_val = env::var(REDUCED_MOTION_ENV).ok();
    resolve_reduced_motion(env_val.as_deref(), system_prefers_reduced_motion)
}

#[cfg(target_os = "macos")]
fn system_prefers_reduced_motion() -> bool {
    let Ok(output) = std::process::Command::new("/usr/bin/defaults")
        .args(["read", "com.apple.universalaccess", "reduceMotion"])
        .output()
    else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    parse_reduced_motion_value(&stdout).unwrap_or(false)
}

#[cfg(not(target_os = "macos"))]
fn system_prefers_reduced_motion() -> bool {
    false
}

pub fn modal_animation_duration(reduced_motion: bool, normal_ms: u64) -> Duration {
    if reduced_motion {
        Duration::ZERO
    } else {
        Duration::from_millis(normal_ms)
    }
}

pub struct A11yTooltip {
    text: SharedString,
    theme: EditorTheme,
}

impl Render for A11yTooltip {
    fn render(&mut self, _window: &mut Window, _cx: &mut Context<Self>) -> impl IntoElement {
        div()
            .debug_selector(|| "a11y-tooltip".to_owned())
            .max_w(px(420.0))
            .px(px(8.0))
            .py(px(4.0))
            .rounded(px(5.0))
            .bg(self.theme.surface)
            .border_1()
            .border_color(self.theme.border_strong)
            .shadow_md()
            .font_family(self.theme.ui_font_family)
            .text_size(px(11.5))
            .text_color(self.theme.text)
            .child(self.text.clone())
    }
}

pub fn a11y_tooltip(
    label: impl Into<SharedString>,
    theme: EditorTheme,
) -> impl Fn(&mut Window, &mut App) -> AnyView + 'static {
    let text = label.into();
    move |_window, cx| {
        let text = text.clone();
        let theme = theme.clone();
        cx.new(move |_| A11yTooltip { text, theme }).into()
    }
}
