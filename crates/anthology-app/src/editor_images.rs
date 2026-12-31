use std::path::Path;
use std::sync::Arc;

use gpui::{
    BorderStyle, Bounds, ClipboardItem, Corners, Hsla, PaintQuad, Pixels, Point, RenderImage,
    ShapedLine, point, px, quad, size,
};

use crate::clock::local_now;
use crate::images::{
    IMAGE_CORNER_RADIUS, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT, ImageCache, ImageLookup,
    clipboard_image, image_display_size, image_placeholder_label, save_clipboard_image,
};
use crate::links_ui::format_url_link;
use crate::shaper::GpuiTextShaper;
use crate::theme::EditorTheme;

pub(crate) struct PaintedImage {
    pub(crate) bounds: Bounds<Pixels>,
    pub(crate) corner_radii: Corners<Pixels>,
    pub(crate) image: Arc<RenderImage>,
    pub(crate) border: PaintQuad,
}

pub(crate) struct PaintedImagePlaceholder {
    pub(crate) background: PaintQuad,
    pub(crate) label_origin: Point<Pixels>,
    pub(crate) label_height: Pixels,
    pub(crate) label: Arc<ShapedLine>,
}

pub(crate) enum PrepaintedImageRun {
    Image(PaintedImage),
    Placeholder(PaintedImagePlaceholder),
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prepaint_inline_image(
    image_cache: &ImageCache,
    note_path: Option<&Path>,
    vault_root: Option<&Path>,
    target: &str,
    shaper: &GpuiTextShaper,
    theme: &EditorTheme,
    content_left: Pixels,
    bounds_top: Pixels,
    run_x: f32,
    run_width: f32,
    max_width: f32,
    line_top: f32,
    line_height: f32,
) -> PrepaintedImageRun {
    let lookup = image_cache.lookup_or_queue(note_path, vault_root, target);
    match lookup {
        ImageLookup::Ready {
            image,
            width: nat_w,
            height: nat_h,
        } => {
            let avail_h = (line_height - IMAGE_MARGIN_Y * 2.0).max(16.0);
            let (disp_w, disp_h) = image_display_size(
                nat_w,
                nat_h,
                run_width.min(max_width),
                avail_h.min(IMAGE_MAX_HEIGHT),
            );
            let img_bounds = Bounds::new(
                point(
                    content_left + px(run_x),
                    bounds_top + px(line_top + IMAGE_MARGIN_Y),
                ),
                size(px(disp_w), px(disp_h)),
            );
            let border = quad(
                img_bounds,
                px(IMAGE_CORNER_RADIUS),
                Hsla::transparent_black(),
                px(1.0),
                theme.border,
                BorderStyle::Solid,
            );
            PrepaintedImageRun::Image(PaintedImage {
                bounds: img_bounds,
                corner_radii: Corners::all(px(IMAGE_CORNER_RADIUS)),
                image,
                border,
            })
        }
        other => {
            let msg = image_placeholder_label(&other);
            let label = shaper.shape_code_label(&msg);
            let card_h = (line_height - IMAGE_MARGIN_Y * 2.0).max(28.0);
            let card_w = run_width.min(max_width).max(160.0);
            let card_bounds = Bounds::new(
                point(
                    content_left + px(run_x),
                    bounds_top + px(line_top + IMAGE_MARGIN_Y),
                ),
                size(px(card_w), px(card_h)),
            );
            let background = quad(
                card_bounds,
                px(IMAGE_CORNER_RADIUS),
                theme.surface_2,
                px(1.0),
                theme.border,
                BorderStyle::Solid,
            );
            PrepaintedImageRun::Placeholder(PaintedImagePlaceholder {
                background,
                label_origin: point(
                    content_left + px(run_x + 12.0),
                    bounds_top + px(line_top + IMAGE_MARGIN_Y),
                ),
                label_height: px(card_h),
                label,
            })
        }
    }
}

pub(crate) fn save_clipboard_image_markdown(
    item: &ClipboardItem,
    vault_root: &Path,
    note_path: Option<&Path>,
) -> Option<String> {
    let clip_img = clipboard_image(item)?;
    let now = local_now();
    let timestamp = format!(
        "{:04}{:02}{:02}-{:02}{:02}{:02}",
        now.year(),
        now.month(),
        now.day(),
        now.hour(),
        now.minute(),
        now.second()
    );
    save_clipboard_image(vault_root, note_path, &clip_img, &timestamp).ok()
}

pub(crate) fn paste_url_over_selection(selected: &str, clipboard: &str) -> Option<String> {
    if selected.is_empty() || selected.contains('\n') || selected.contains('\r') {
        return None;
    }
    let trimmed = clipboard.trim();
    if !(trimmed.starts_with("http://") || trimmed.starts_with("https://"))
        || trimmed.chars().any(char::is_whitespace)
    {
        return None;
    }
    let sel_trimmed = selected.trim();
    if sel_trimmed.starts_with("http://") || sel_trimmed.starts_with("https://") {
        return None;
    }
    Some(format_url_link(trimmed, Some(selected)))
}
