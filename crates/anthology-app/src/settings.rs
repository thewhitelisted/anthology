use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

pub const SETTINGS_VERSION: u32 = 1;
pub const SETTINGS_FILE_NAME: &str = "settings.json";
pub const DEFAULT_BODY_FONT_SIZE: f32 = 17.0;
pub const MIN_BODY_FONT_SIZE: f32 = 12.0;
pub const MAX_BODY_FONT_SIZE: f32 = 28.0;
pub const FONT_ZOOM_STEP: f32 = 1.0;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ThemePreference {
    #[default]
    System,
    Light,
    Dark,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LineNumbersMode {
    #[default]
    Off,
    Absolute,
    Relative,
}

fn default_settings_version() -> u32 {
    SETTINGS_VERSION
}

fn default_body_font_size() -> f32 {
    DEFAULT_BODY_FONT_SIZE
}

fn default_show_outline() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AppSettings {
    #[serde(default = "default_settings_version")]
    pub version: u32,
    #[serde(default)]
    pub theme: ThemePreference,
    #[serde(default = "default_body_font_size")]
    pub body_font_size: f32,
    #[serde(default)]
    pub vim_enabled: bool,
    #[serde(default)]
    pub line_numbers: LineNumbersMode,
    #[serde(default = "default_show_outline")]
    pub show_outline: bool,
}

impl Default for AppSettings {
    fn default() -> Self {
        Self {
            version: SETTINGS_VERSION,
            theme: ThemePreference::System,
            body_font_size: DEFAULT_BODY_FONT_SIZE,
            vim_enabled: false,
            line_numbers: LineNumbersMode::Off,
            show_outline: true,
        }
    }
}

impl AppSettings {
    pub fn clamp_font_size(size: f32) -> f32 {
        if !size.is_finite() {
            return DEFAULT_BODY_FONT_SIZE;
        }
        size.clamp(MIN_BODY_FONT_SIZE, MAX_BODY_FONT_SIZE)
    }

    pub fn set_body_font_size(&mut self, size: f32) -> bool {
        let clamped = Self::clamp_font_size(size);
        if (self.body_font_size - clamped).abs() < f32::EPSILON {
            return false;
        }
        self.body_font_size = clamped;
        true
    }

    pub fn zoom_in(&mut self) -> bool {
        self.set_body_font_size(self.body_font_size + FONT_ZOOM_STEP)
    }

    pub fn zoom_out(&mut self) -> bool {
        self.set_body_font_size(self.body_font_size - FONT_ZOOM_STEP)
    }

    pub fn reset_zoom(&mut self) -> bool {
        self.set_body_font_size(DEFAULT_BODY_FONT_SIZE)
    }

    pub fn load(path: &Path) -> Self {
        let Ok(bytes) = fs::read(path) else {
            return Self::default();
        };
        let Ok(mut settings) = serde_json::from_slice::<Self>(&bytes) else {
            return Self::default();
        };
        settings.version = SETTINGS_VERSION;
        settings.body_font_size = Self::clamp_font_size(settings.body_font_size);
        settings
    }

    pub fn save(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let mut normalized = self.clone();
        normalized.version = SETTINGS_VERSION;
        normalized.body_font_size = Self::clamp_font_size(normalized.body_font_size);
        let json = serde_json::to_vec_pretty(&normalized)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
        let mut tmp_name = path
            .file_name()
            .map(|name| name.to_os_string())
            .unwrap_or_else(|| SETTINGS_FILE_NAME.into());
        tmp_name.push(".tmp");
        let tmp_path = path.with_file_name(tmp_name);
        fs::write(&tmp_path, json)?;
        fs::rename(&tmp_path, path)
    }
}

pub fn settings_path_for_home(home: &Path) -> PathBuf {
    home.join("Library")
        .join("Application Support")
        .join("Anthology")
        .join(SETTINGS_FILE_NAME)
}

pub fn default_settings_path() -> Option<PathBuf> {
    let home = env::var_os("HOME")?;
    Some(settings_path_for_home(Path::new(&home)))
}
