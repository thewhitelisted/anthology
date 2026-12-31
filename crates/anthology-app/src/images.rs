use std::collections::HashMap;
use std::fs;
use std::io::Cursor;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::SystemTime;

use gpui::{ClipboardEntry, ClipboardItem, ImageFormat as GpuiImageFormat, RenderImage};
use image::{ImageFormat, ImageReader};

pub const IMAGE_MAX_HEIGHT: f32 = 480.0;
pub const IMAGE_MARGIN_Y: f32 = 10.0;
pub const IMAGE_CORNER_RADIUS: f32 = 6.0;
pub const IMAGE_PLACEHOLDER_HEIGHT: f32 = 44.0;
pub const IMAGE_LOADING_HEIGHT: f32 = 44.0;
pub const ATTACHMENTS_DIR: &str = "attachments";
const MAX_DECODED_IMAGES: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImageResolveError {
    NotFound,
    OutsideVault,
    UnsupportedFormat,
    RemoteUrl,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ImageRequestKey {
    pub note_dir: Option<PathBuf>,
    pub vault_root: Option<PathBuf>,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ImageFileKey {
    path: PathBuf,
    mtime: Option<SystemTime>,
    len: u64,
}

#[derive(Clone)]
struct DecodedEntry {
    image: Arc<RenderImage>,
    width: u32,
    height: u32,
    last_used: u64,
}

#[derive(Clone)]
pub enum ImageLookup {
    Loading,
    Ready {
        image: Arc<RenderImage>,
        width: u32,
        height: u32,
    },
    NotFound {
        target: String,
    },
    Failed {
        target: String,
    },
}

#[derive(Default)]
struct ImageCacheInner {
    decoded: HashMap<ImageFileKey, DecodedEntry>,
    resolved: HashMap<ImageRequestKey, ImageLookup>,
    pending: Vec<ImageRequestKey>,
    clock: u64,
    generation: u64,
}

impl ImageCacheInner {
    fn next_tick(&mut self) -> u64 {
        self.clock = self.clock.wrapping_add(1);
        self.clock
    }

    fn evict_lru_half(&mut self) {
        if self.decoded.len() < MAX_DECODED_IMAGES {
            return;
        }
        let mut timestamps: Vec<u64> = self.decoded.values().map(|e| e.last_used).collect();
        if timestamps.is_empty() {
            return;
        }
        let cut = timestamps.len() / 2;
        let (_, &mut cutoff, _) = timestamps.select_nth_unstable(cut);
        self.decoded.retain(|_, entry| entry.last_used > cutoff);
        if self.decoded.len() >= MAX_DECODED_IMAGES {
            self.decoded.clear();
        }
    }
}

pub struct ImageCache {
    inner: Mutex<ImageCacheInner>,
}

impl Default for ImageCache {
    fn default() -> Self {
        Self::new()
    }
}

impl ImageCache {
    pub fn new() -> Self {
        Self {
            inner: Mutex::new(ImageCacheInner::default()),
        }
    }

    pub fn generation(&self) -> u64 {
        self.inner.lock().map_or(0, |guard| guard.generation)
    }

    pub fn decoded_count(&self) -> usize {
        self.inner.lock().map_or(0, |guard| guard.decoded.len())
    }

    pub fn invalidate_resolved(&self) {
        if let Ok(mut guard) = self.inner.lock() {
            guard.resolved.clear();
            guard.pending.clear();
            guard.generation = guard.generation.wrapping_add(1);
        }
    }

    pub fn lookup_or_queue(
        &self,
        note_path: Option<&Path>,
        vault_root: Option<&Path>,
        target: &str,
    ) -> ImageLookup {
        let key = ImageRequestKey {
            note_dir: note_path.and_then(Path::parent).map(Path::to_path_buf),
            vault_root: vault_root.map(Path::to_path_buf),
            target: target.to_owned(),
        };
        let Ok(mut guard) = self.inner.lock() else {
            return ImageLookup::Failed {
                target: target.to_owned(),
            };
        };
        if let Some(state) = guard.resolved.get(&key) {
            return state.clone();
        }
        guard.resolved.insert(key.clone(), ImageLookup::Loading);
        guard.pending.push(key);
        ImageLookup::Loading
    }

    pub fn take_pending(&self) -> Vec<ImageRequestKey> {
        let Ok(mut guard) = self.inner.lock() else {
            return Vec::new();
        };
        std::mem::take(&mut guard.pending)
    }

    pub fn load_request(&self, key: &ImageRequestKey) {
        let state = match resolve_image_path_from_dir(
            &key.target,
            key.note_dir.as_deref(),
            key.vault_root.as_deref(),
        ) {
            Ok(path) => self.load_resolved_file(&key.target, &path),
            Err(ImageResolveError::NotFound | ImageResolveError::OutsideVault) => {
                ImageLookup::NotFound {
                    target: key.target.clone(),
                }
            }
            Err(ImageResolveError::UnsupportedFormat | ImageResolveError::RemoteUrl) => {
                ImageLookup::Failed {
                    target: key.target.clone(),
                }
            }
        };
        if let Ok(mut guard) = self.inner.lock() {
            guard.resolved.insert(key.clone(), state);
            guard.generation = guard.generation.wrapping_add(1);
        }
    }

    fn load_resolved_file(&self, target: &str, resolved_path: &Path) -> ImageLookup {
        let Ok(meta) = fs::metadata(resolved_path) else {
            return ImageLookup::NotFound {
                target: target.to_owned(),
            };
        };
        let file_key = ImageFileKey {
            path: resolved_path.to_path_buf(),
            mtime: meta.modified().ok(),
            len: meta.len(),
        };
        if let Ok(mut guard) = self.inner.lock() {
            let tick = guard.next_tick();
            if let Some(entry) = guard.decoded.get_mut(&file_key) {
                entry.last_used = tick;
                return ImageLookup::Ready {
                    image: entry.image.clone(),
                    width: entry.width,
                    height: entry.height,
                };
            }
        }
        let Ok(bytes) = fs::read(resolved_path) else {
            return ImageLookup::Failed {
                target: target.to_owned(),
            };
        };
        let ext = resolved_path.extension().and_then(|e| e.to_str());
        let Ok((image, width, height)) = decode_image_bytes(&bytes, ext) else {
            return ImageLookup::Failed {
                target: target.to_owned(),
            };
        };
        if let Ok(mut guard) = self.inner.lock() {
            let tick = guard.next_tick();
            if guard.decoded.len() >= MAX_DECODED_IMAGES {
                guard.evict_lru_half();
            }
            guard.decoded.insert(
                file_key,
                DecodedEntry {
                    image: image.clone(),
                    width,
                    height,
                    last_used: tick,
                },
            );
        }
        ImageLookup::Ready {
            image,
            width,
            height,
        }
    }
}

pub fn is_supported_image_extension(path: &Path) -> bool {
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
        return false;
    };
    matches!(
        ext.to_ascii_lowercase().as_str(),
        "png" | "jpg" | "jpeg" | "webp" | "gif"
    )
}

pub fn decode_percent_path(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2]))
        {
            out.push((hi << 4) | lo);
            i += 3;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| raw.to_owned())
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn encode_markdown_path(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            ' ' => out.push_str("%20"),
            '(' => out.push_str("%28"),
            ')' => out.push_str("%29"),
            other => out.push(other),
        }
    }
    out
}

fn is_remote_target(target: &str) -> bool {
    let lower = target.to_ascii_lowercase();
    lower.contains("://") || lower.starts_with("data:") || lower.starts_with("mailto:")
}

fn lexical_escapes_root(rel: &Path) -> bool {
    let mut depth: i32 = 0;
    for comp in rel.components() {
        match comp {
            Component::ParentDir => {
                depth -= 1;
                if depth < 0 {
                    return true;
                }
            }
            Component::Normal(_) => depth += 1,
            Component::CurDir => {}
            Component::RootDir | Component::Prefix(_) => return true,
        }
    }
    false
}

pub fn resolve_image_path(
    raw_target: &str,
    note_path: Option<&Path>,
    vault_root: Option<&Path>,
) -> Result<PathBuf, ImageResolveError> {
    let note_dir = note_path.and_then(Path::parent);
    resolve_image_path_from_dir(raw_target, note_dir, vault_root)
}

pub fn resolve_image_path_from_dir(
    raw_target: &str,
    note_dir: Option<&Path>,
    vault_root: Option<&Path>,
) -> Result<PathBuf, ImageResolveError> {
    let trimmed = raw_target.trim();
    let stripped = trimmed
        .strip_prefix('<')
        .and_then(|s| s.strip_suffix('>'))
        .unwrap_or(trimmed)
        .trim();
    if stripped.is_empty() {
        return Err(ImageResolveError::NotFound);
    }
    if is_remote_target(stripped) {
        return Err(ImageResolveError::RemoteUrl);
    }

    let decoded = decode_percent_path(stripped);
    let rel_path = Path::new(&decoded);
    if !is_supported_image_extension(rel_path) {
        return Err(ImageResolveError::UnsupportedFormat);
    }

    let boundary = vault_root.or(note_dir).ok_or(ImageResolveError::NotFound)?;
    let canonical_boundary = fs::canonicalize(boundary).map_err(|_| ImageResolveError::NotFound)?;

    if rel_path.is_absolute() {
        let canonical = fs::canonicalize(rel_path).map_err(|_| ImageResolveError::OutsideVault)?;
        if canonical.starts_with(&canonical_boundary) && canonical.is_file() {
            return Ok(canonical);
        }
        return Err(ImageResolveError::OutsideVault);
    }

    let mut candidates = Vec::with_capacity(2);
    if let Some(dir) = note_dir {
        candidates.push(dir.join(rel_path));
    }
    if let Some(root) = vault_root
        && note_dir != Some(root)
    {
        candidates.push(root.join(rel_path));
    }

    let mut saw_escape = false;
    for candidate in candidates {
        if let Ok(canonical) = fs::canonicalize(&candidate) {
            if !canonical.starts_with(&canonical_boundary) {
                saw_escape = true;
                continue;
            }
            if canonical.is_file() {
                return Ok(canonical);
            }
        } else if let Ok(rel_to_boundary) = candidate.strip_prefix(boundary)
            && lexical_escapes_root(rel_to_boundary)
        {
            saw_escape = true;
        }
    }

    if saw_escape || lexical_escapes_root(rel_path) {
        Err(ImageResolveError::OutsideVault)
    } else {
        Err(ImageResolveError::NotFound)
    }
}

pub fn image_display_size(
    natural_width: u32,
    natural_height: u32,
    max_width: f32,
    max_height: f32,
) -> (f32, f32) {
    let clamped_max_w = if max_width.is_finite() && max_width > 1.0 {
        max_width
    } else {
        240.0
    };
    let clamped_max_h = if max_height.is_finite() && max_height > 1.0 {
        max_height
    } else {
        IMAGE_MAX_HEIGHT
    };
    if natural_width == 0 || natural_height == 0 {
        return (clamped_max_w.min(240.0), IMAGE_PLACEHOLDER_HEIGHT);
    }
    let w = natural_width as f32;
    let h = natural_height as f32;
    let scale_w = if w > clamped_max_w {
        clamped_max_w / w
    } else {
        1.0
    };
    let scale_h = if h > clamped_max_h {
        clamped_max_h / h
    } else {
        1.0
    };
    let scale = scale_w.min(scale_h);
    ((w * scale).max(1.0), (h * scale).max(1.0))
}

pub fn decode_image_bytes(
    bytes: &[u8],
    ext: Option<&str>,
) -> Result<(Arc<RenderImage>, u32, u32), String> {
    let format = ext.and_then(image_format_from_ext);
    let reader = match format {
        Some(fmt) => ImageReader::with_format(Cursor::new(bytes), fmt),
        None => ImageReader::new(Cursor::new(bytes))
            .with_guessed_format()
            .map_err(|e| e.to_string())?,
    };
    let dynamic = reader.decode().map_err(|e| e.to_string())?;
    let mut rgba = dynamic.to_rgba8();
    let (width, height) = rgba.dimensions();
    if width == 0 || height == 0 {
        return Err("image has zero dimensions".to_owned());
    }
    for pixel in rgba.as_chunks_mut::<4>().0 {
        pixel.swap(0, 2);
    }
    let frame = image::Frame::new(rgba);
    Ok((Arc::new(RenderImage::new(vec![frame])), width, height))
}

fn image_format_from_ext(ext: &str) -> Option<ImageFormat> {
    match ext.to_ascii_lowercase().as_str() {
        "png" => Some(ImageFormat::Png),
        "jpg" | "jpeg" => Some(ImageFormat::Jpeg),
        "webp" => Some(ImageFormat::WebP),
        "gif" => Some(ImageFormat::Gif),
        "bmp" => Some(ImageFormat::Bmp),
        "tif" | "tiff" => Some(ImageFormat::Tiff),
        _ => None,
    }
}

fn image_format_from_gpui(fmt: GpuiImageFormat) -> Option<ImageFormat> {
    match fmt {
        GpuiImageFormat::Png => Some(ImageFormat::Png),
        GpuiImageFormat::Jpeg => Some(ImageFormat::Jpeg),
        GpuiImageFormat::Webp => Some(ImageFormat::WebP),
        GpuiImageFormat::Gif => Some(ImageFormat::Gif),
        GpuiImageFormat::Bmp => Some(ImageFormat::Bmp),
        GpuiImageFormat::Tiff => Some(ImageFormat::Tiff),
        GpuiImageFormat::Svg => None,
    }
}

pub fn clipboard_image(item: &ClipboardItem) -> Option<gpui::Image> {
    item.entries().iter().find_map(|entry| match entry {
        ClipboardEntry::Image(img) if !img.bytes.is_empty() => Some(img.clone()),
        _ => None,
    })
}

pub fn encode_clipboard_image_as_png(image: &gpui::Image) -> Result<Vec<u8>, String> {
    if image.format == GpuiImageFormat::Png
        && image::load_from_memory_with_format(&image.bytes, ImageFormat::Png).is_ok()
    {
        return Ok(image.bytes.clone());
    }
    let dynamic = match image_format_from_gpui(image.format) {
        Some(fmt) => image::load_from_memory_with_format(&image.bytes, fmt),
        None => image::load_from_memory(&image.bytes),
    }
    .map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    dynamic
        .write_to(&mut Cursor::new(&mut out), ImageFormat::Png)
        .map_err(|e| e.to_string())?;
    Ok(out)
}

pub fn note_slug(note_path: Option<&Path>) -> String {
    let raw = note_path
        .and_then(Path::file_stem)
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let mut slug = String::new();
    let mut prev_dash = false;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            slug.push(ch.to_ascii_lowercase());
            prev_dash = false;
        } else if !prev_dash && !slug.is_empty() {
            slug.push('-');
            prev_dash = true;
        }
    }
    while slug.ends_with('-') {
        slug.pop();
    }
    if slug.is_empty() {
        "image".to_owned()
    } else {
        slug
    }
}

pub fn unique_attachment_path(attachments_dir: &Path, stem: &str, ext: &str) -> PathBuf {
    let clean_stem = if stem.trim().is_empty() {
        "image"
    } else {
        stem.trim()
    };
    let clean_ext = ext.trim_start_matches('.').to_ascii_lowercase();
    let first = attachments_dir.join(format!("{clean_stem}.{clean_ext}"));
    if !first.exists() {
        return first;
    }
    for n in 2usize.. {
        let candidate = attachments_dir.join(format!("{clean_stem}-{n}.{clean_ext}"));
        if !candidate.exists() {
            return candidate;
        }
    }
    first
}

pub fn save_clipboard_image(
    vault_root: &Path,
    note_path: Option<&Path>,
    image: &gpui::Image,
    timestamp: &str,
) -> Result<String, String> {
    let png_bytes = encode_clipboard_image_as_png(image)?;
    let attachments_dir = vault_root.join(ATTACHMENTS_DIR);
    fs::create_dir_all(&attachments_dir).map_err(|e| e.to_string())?;
    let slug = note_slug(note_path);
    let stem = format!("{slug}-{timestamp}");
    let dest = unique_attachment_path(&attachments_dir, &stem, "png");
    fs::write(&dest, png_bytes).map_err(|e| e.to_string())?;
    let file_name = dest
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| "invalid attachment filename".to_owned())?;
    Ok(format!(
        "![]({ATTACHMENTS_DIR}/{})",
        encode_markdown_path(file_name)
    ))
}

pub fn import_dropped_images(vault_root: &Path, paths: &[PathBuf]) -> Result<Vec<String>, String> {
    let image_paths: Vec<&PathBuf> = paths
        .iter()
        .filter(|p| p.is_file() && is_supported_image_extension(p))
        .collect();
    if image_paths.is_empty() {
        return Ok(Vec::new());
    }
    let attachments_dir = vault_root.join(ATTACHMENTS_DIR);
    fs::create_dir_all(&attachments_dir).map_err(|e| e.to_string())?;
    let mut inserted = Vec::with_capacity(image_paths.len());
    for src in image_paths {
        let stem = src
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.trim().is_empty())
            .unwrap_or("image");
        let ext = src.extension().and_then(|e| e.to_str()).unwrap_or("png");
        let dest = unique_attachment_path(&attachments_dir, stem, ext);
        fs::copy(src, &dest).map_err(|e| e.to_string())?;
        let file_name = dest
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| "invalid attachment filename".to_owned())?;
        inserted.push(format!(
            "![{stem}]({ATTACHMENTS_DIR}/{})",
            encode_markdown_path(file_name)
        ));
    }
    Ok(inserted)
}

pub fn image_placeholder_label(lookup: &ImageLookup) -> String {
    match lookup {
        ImageLookup::Loading => "Loading image…".to_owned(),
        ImageLookup::NotFound { target } => format!("Image not found: {target}"),
        ImageLookup::Failed { .. } => "Unable to load image".to_owned(),
        ImageLookup::Ready { .. } => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use image::{ImageBuffer, Rgba};
    use tempfile::tempdir;

    fn sample_png_bytes(width: u32, height: u32) -> Vec<u8> {
        let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
            ImageBuffer::from_pixel(width, height, Rgba([10, 120, 220, 255]));
        let mut bytes = Vec::new();
        image::DynamicImage::ImageRgba8(img)
            .write_to(&mut Cursor::new(&mut bytes), ImageFormat::Png)
            .expect("encode png");
        bytes
    }

    #[test]
    fn decode_percent_path_decodes_spaces_and_preserves_invalid() {
        assert_eq!(
            decode_percent_path("attachments/my%20photo%201.png"),
            "attachments/my photo 1.png"
        );
        assert_eq!(decode_percent_path("100%25_done.png"), "100%_done.png");
        assert_eq!(decode_percent_path("bad%ZZname.png"), "bad%ZZname.png");
    }

    #[test]
    fn resolve_image_path_supports_note_relative_vault_relative_and_percent_spaces() {
        let tmp = tempdir().expect("tempdir");
        let vault = tmp.path().join("vault");
        let notes_dir = vault.join("notes");
        let attach_dir = vault.join("attachments");
        fs::create_dir_all(&notes_dir).expect("mkdir notes");
        fs::create_dir_all(&attach_dir).expect("mkdir attach");

        let note = notes_dir.join("daily.md");
        fs::write(&note, "# Daily").expect("write note");
        let local_img = notes_dir.join("local pic.png");
        fs::write(&local_img, sample_png_bytes(4, 4)).expect("write local");
        let vault_img = attach_dir.join("diagram 1.webp");
        fs::write(&vault_img, sample_png_bytes(4, 4)).expect("write vault");

        let resolved_local =
            resolve_image_path("local%20pic.png", Some(&note), Some(&vault)).expect("local");
        assert_eq!(
            resolved_local,
            fs::canonicalize(&local_img).expect("canon local")
        );

        let resolved_vault =
            resolve_image_path("attachments/diagram%201.webp", Some(&note), Some(&vault))
                .expect("vault");
        assert_eq!(
            resolved_vault,
            fs::canonicalize(&vault_img).expect("canon vault")
        );
    }

    #[test]
    fn resolve_image_path_rejects_vault_escape_and_remote_urls() {
        let tmp = tempdir().expect("tempdir");
        let vault = tmp.path().join("vault");
        fs::create_dir_all(&vault).expect("mkdir vault");
        let secret = tmp.path().join("secret.png");
        fs::write(&secret, sample_png_bytes(2, 2)).expect("write secret");
        let note = vault.join("note.md");
        fs::write(&note, "hi").expect("write note");

        assert_eq!(
            resolve_image_path("../secret.png", Some(&note), Some(&vault)),
            Err(ImageResolveError::OutsideVault)
        );
        assert_eq!(
            resolve_image_path(
                secret.to_str().expect("utf8 path"),
                Some(&note),
                Some(&vault),
            ),
            Err(ImageResolveError::OutsideVault)
        );
        assert_eq!(
            resolve_image_path("https://example.com/a.png", Some(&note), Some(&vault)),
            Err(ImageResolveError::RemoteUrl)
        );
        assert_eq!(
            resolve_image_path("notes.txt", Some(&note), Some(&vault)),
            Err(ImageResolveError::UnsupportedFormat)
        );
    }

    #[test]
    fn image_display_size_preserves_aspect_ratio_and_clamps() {
        assert_eq!(image_display_size(200, 100, 680.0, 480.0), (200.0, 100.0));
        assert_eq!(image_display_size(1360, 680, 680.0, 480.0), (680.0, 340.0));
        assert_eq!(image_display_size(400, 960, 680.0, 480.0), (200.0, 480.0));
        assert_eq!(image_display_size(2000, 2000, 680.0, 480.0), (480.0, 480.0));
    }

    #[test]
    fn unique_attachment_path_and_save_clipboard_image_dedup() {
        let tmp = tempdir().expect("tempdir");
        let vault = tmp.path();
        let note = vault.join("My Daily Note.md");
        let png = sample_png_bytes(8, 6);
        let clip = gpui::Image::from_bytes(GpuiImageFormat::Png, png);

        let first =
            save_clipboard_image(vault, Some(&note), &clip, "20261231-120000").expect("first save");
        assert_eq!(first, "![](attachments/my-daily-note-20261231-120000.png)");
        assert!(
            vault
                .join("attachments/my-daily-note-20261231-120000.png")
                .is_file()
        );

        let second = save_clipboard_image(vault, Some(&note), &clip, "20261231-120000")
            .expect("second save");
        assert_eq!(
            second,
            "![](attachments/my-daily-note-20261231-120000-2.png)"
        );
        assert!(
            vault
                .join("attachments/my-daily-note-20261231-120000-2.png")
                .is_file()
        );
    }

    #[test]
    fn import_dropped_images_copies_and_dedups_supported_files_only() {
        let tmp = tempdir().expect("tempdir");
        let vault = tmp.path().join("vault");
        let external = tmp.path().join("desktop");
        fs::create_dir_all(&vault).expect("mkdir vault");
        fs::create_dir_all(&external).expect("mkdir external");

        let img_src = external.join("screen shot.png");
        fs::write(&img_src, sample_png_bytes(6, 4)).expect("write img");
        let txt_src = external.join("notes.txt");
        fs::write(&txt_src, "ignore me").expect("write txt");

        let first =
            import_dropped_images(&vault, &[img_src.clone(), txt_src.clone()]).expect("first drop");
        assert_eq!(first, vec!["![screen shot](attachments/screen%20shot.png)"]);
        assert!(vault.join("attachments/screen shot.png").is_file());

        let second = import_dropped_images(&vault, &[img_src]).expect("second drop");
        assert_eq!(
            second,
            vec!["![screen shot](attachments/screen%20shot-2.png)"]
        );
        assert!(vault.join("attachments/screen shot-2.png").is_file());
    }

    #[test]
    fn image_cache_decodes_and_reuses_by_file_key() {
        let tmp = tempdir().expect("tempdir");
        let vault = tmp.path();
        let img_path = vault.join("pic.png");
        fs::write(&img_path, sample_png_bytes(16, 10)).expect("write png");

        let cache = ImageCache::new();
        assert!(matches!(
            cache.lookup_or_queue(None, Some(vault), "pic.png"),
            ImageLookup::Loading
        ));
        let pending = cache.take_pending();
        assert_eq!(pending.len(), 1);
        cache.load_request(&pending[0]);

        match cache.lookup_or_queue(None, Some(vault), "pic.png") {
            ImageLookup::Ready { width, height, .. } => {
                assert_eq!((width, height), (16, 10));
            }
            _ => panic!("expected ready image"),
        }
        assert_eq!(cache.decoded_count(), 1);

        cache.invalidate_resolved();
        assert!(matches!(
            cache.lookup_or_queue(None, Some(vault), "pic.png"),
            ImageLookup::Loading
        ));
        let pending2 = cache.take_pending();
        cache.load_request(&pending2[0]);
        assert_eq!(cache.decoded_count(), 1);
    }
}
