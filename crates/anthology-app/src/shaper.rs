use std::collections::HashMap;
use std::ops::Range;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use anthology_layout::{
    BoxKind, BoxSize, InlineBoxKind, LineMetrics, MathErrorInfo, MathMeasure, RunStyle, TextShaper,
};
use anthology_math::MathFontStyle;
use anthology_parse::TaskState;
use gpui::{Hsla, Pixels, ShapedLine, SharedString, TextRun, UnderlineStyle, WindowTextSystem, px};
use jiff::civil::Date;

use crate::images::{
    IMAGE_LOADING_HEIGHT, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT, IMAGE_PLACEHOLDER_HEIGHT, ImageCache,
    ImageLookup, image_display_size, image_placeholder_label,
};
use crate::math_cache::{
    DISPLAY_MATH_SPACE_ABOVE, DISPLAY_MATH_SPACE_BELOW, INLINE_MATH_PAD_X, MATH_DISPLAY_SCALE,
    MATH_INLINE_SCALE, MathRenderCache,
};
use crate::pill::{PILL_ICON_GAP, PILL_ICON_SIZE, PillLabel, pill_label, pill_state};
use crate::theme::{EditorTheme, PillLook, TaskTone};

const TAB_SPACES: &str = "    ";
const BOX_PADDING_X: f32 = 12.0;
pub const PILL_FONT_SIZE: f32 = 11.5;
pub const PILL_PADDING_X: f32 = 6.0;
pub const PILL_MARGIN_X: f32 = 2.0;
const COMPACT_BOX_HEIGHT: f32 = 21.5;
const MAX_SHAPED_LINE_CACHE_ENTRIES: usize = 2048;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ShapedKind {
    Styled {
        style: RunStyle,
        tone: TaskTone,
        is_dark: bool,
        body_font_size_bits: u32,
    },
    PillToken {
        tone: TaskTone,
        is_dark: bool,
        body_font_size_bits: u32,
    },
    PillText {
        color_bits: u32,
        is_dark: bool,
        body_font_size_bits: u32,
    },
    MathGlyph {
        font_size_bits: u32,
        style: MathFontStyle,
        color_bits: u32,
    },
    GutterNumber {
        active: bool,
        is_dark: bool,
    },
    CodeLabel {
        is_dark: bool,
    },
    CodeLine {
        is_dark: bool,
    },
}

struct ShapedLineEntry {
    shaped: Arc<ShapedLine>,
    last_used: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShapedLineCacheStats {
    pub hits: u64,
    pub misses: u64,
    pub entries: usize,
}

#[derive(Default)]
struct ShapedLineCacheInner {
    entries: HashMap<ShapedKind, HashMap<String, ShapedLineEntry>>,
    count: usize,
    clock: u64,
    hits: u64,
    misses: u64,
}

impl ShapedLineCacheInner {
    fn next_tick(&mut self) -> u64 {
        self.clock = self.clock.wrapping_add(1);
        self.clock
    }

    fn evict_lru_half(&mut self) {
        if self.count < MAX_SHAPED_LINE_CACHE_ENTRIES {
            return;
        }
        let mut timestamps: Vec<u64> = Vec::with_capacity(self.count);
        for bucket in self.entries.values() {
            for entry in bucket.values() {
                timestamps.push(entry.last_used);
            }
        }
        if timestamps.is_empty() {
            return;
        }
        let cut_index = timestamps.len() / 2;
        let (_, &mut cutoff, _) = timestamps.select_nth_unstable(cut_index);
        let mut remaining = 0usize;
        self.entries.retain(|_, bucket| {
            bucket.retain(|_, entry| entry.last_used > cutoff);
            remaining += bucket.len();
            !bucket.is_empty()
        });
        self.count = remaining;
        if self.count >= MAX_SHAPED_LINE_CACHE_ENTRIES {
            self.entries.clear();
            self.count = 0;
        }
    }
}

pub struct ShapedLineCache {
    inner: Mutex<ShapedLineCacheInner>,
}

impl Default for ShapedLineCache {
    fn default() -> Self {
        Self::new()
    }
}

impl ShapedLineCache {
    pub fn new() -> Self {
        Self {
            inner: Mutex::new(ShapedLineCacheInner::default()),
        }
    }

    fn get_or_shape(
        &self,
        kind: ShapedKind,
        text: &str,
        build: impl FnOnce() -> ShapedLine,
    ) -> Arc<ShapedLine> {
        if let Ok(mut guard) = self.inner.lock() {
            let tick = guard.next_tick();
            if let Some(entry) = guard.entries.get_mut(&kind).and_then(|b| b.get_mut(text)) {
                entry.last_used = tick;
                let res = entry.shaped.clone();
                guard.hits += 1;
                return res;
            }
        }
        let shaped = Arc::new(build());
        if let Ok(mut guard) = self.inner.lock() {
            guard.misses += 1;
            let tick = guard.next_tick();
            if guard.count >= MAX_SHAPED_LINE_CACHE_ENTRIES {
                guard.evict_lru_half();
            }
            let bucket = guard.entries.entry(kind).or_default();
            let existed = bucket
                .insert(
                    text.to_owned(),
                    ShapedLineEntry {
                        shaped: shaped.clone(),
                        last_used: tick,
                    },
                )
                .is_some();
            if !existed {
                guard.count += 1;
            }
        }
        shaped
    }

    pub fn stats(&self) -> ShapedLineCacheStats {
        self.inner.lock().map_or(
            ShapedLineCacheStats {
                hits: 0,
                misses: 0,
                entries: 0,
            },
            |guard| ShapedLineCacheStats {
                hits: guard.hits,
                misses: guard.misses,
                entries: guard.count,
            },
        )
    }

    pub fn clear(&self) {
        if let Ok(mut guard) = self.inner.lock() {
            guard.entries.clear();
            guard.count = 0;
        }
    }
}

fn pack_hsla(color: Hsla) -> u32 {
    let rgba = color.to_rgb();
    let r = (rgba.r.clamp(0.0, 1.0) * 255.0).round() as u32;
    let g = (rgba.g.clamp(0.0, 1.0) * 255.0).round() as u32;
    let b = (rgba.b.clamp(0.0, 1.0) * 255.0).round() as u32;
    let a = (rgba.a.clamp(0.0, 1.0) * 255.0).round() as u32;
    (r << 24) | (g << 16) | (b << 8) | a
}

pub struct GpuiTextShaper {
    text_system: Arc<WindowTextSystem>,
    theme: EditorTheme,
    today: Date,
    math_cache: Arc<MathRenderCache>,
    line_cache: Arc<ShapedLineCache>,
    image_cache: Option<Arc<ImageCache>>,
    note_path: Option<PathBuf>,
    vault_root: Option<PathBuf>,
    max_image_width: f32,
}

pub struct ShapedPill {
    pub label: PillLabel,
    pub look: PillLook,
    pub text: Arc<ShapedLine>,
}

impl GpuiTextShaper {
    pub fn new(text_system: Arc<WindowTextSystem>, theme: EditorTheme, today: Date) -> Self {
        Self::with_caches(
            text_system,
            theme,
            today,
            Arc::new(MathRenderCache::new()),
            Arc::new(ShapedLineCache::new()),
        )
    }

    pub fn with_math_cache(
        text_system: Arc<WindowTextSystem>,
        theme: EditorTheme,
        today: Date,
        math_cache: Arc<MathRenderCache>,
    ) -> Self {
        Self::with_caches(
            text_system,
            theme,
            today,
            math_cache,
            Arc::new(ShapedLineCache::new()),
        )
    }

    pub fn with_caches(
        text_system: Arc<WindowTextSystem>,
        theme: EditorTheme,
        today: Date,
        math_cache: Arc<MathRenderCache>,
        line_cache: Arc<ShapedLineCache>,
    ) -> Self {
        Self {
            text_system,
            theme,
            today,
            math_cache,
            line_cache,
            image_cache: None,
            note_path: None,
            vault_root: None,
            max_image_width: 680.0,
        }
    }

    pub fn with_image_context(
        mut self,
        image_cache: Arc<ImageCache>,
        note_path: Option<PathBuf>,
        vault_root: Option<PathBuf>,
        max_image_width: f32,
    ) -> Self {
        self.image_cache = Some(image_cache);
        self.note_path = note_path;
        self.vault_root = vault_root;
        if max_image_width.is_finite() && max_image_width > 0.0 {
            self.max_image_width = max_image_width;
        }
        self
    }

    pub fn math_cache(&self) -> &Arc<MathRenderCache> {
        &self.math_cache
    }

    pub fn line_cache(&self) -> &Arc<ShapedLineCache> {
        &self.line_cache
    }

    pub fn math_font_size(&self, display: bool) -> f32 {
        let scale = if display {
            MATH_DISPLAY_SCALE
        } else {
            MATH_INLINE_SCALE
        };
        self.theme.body_font_size * scale
    }

    pub fn shape_math_glyph(
        &self,
        text: &str,
        font_size: f32,
        style: MathFontStyle,
        color: Hsla,
    ) -> Arc<ShapedLine> {
        let kind = ShapedKind::MathGlyph {
            font_size_bits: font_size.to_bits(),
            style,
            color_bits: pack_hsla(color),
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let run = TextRun {
                len: safe_text.len(),
                font: self.theme.math_font(style),
                color,
                background_color: None,
                underline: None,
                strikethrough: None,
            };
            let runs = if safe_text.is_empty() {
                Vec::new()
            } else {
                vec![run]
            };
            self.text_system
                .shape_line(SharedString::from(safe_text), px(font_size), &runs, None)
        })
    }

    pub fn theme(&self) -> &EditorTheme {
        &self.theme
    }

    pub fn shape_styled_text(&self, text: &str, style: RunStyle) -> Arc<ShapedLine> {
        self.shape_styled_text_with_tone(text, style, TaskTone::Active)
    }

    pub fn shape_gutter_number(&self, text: &str, active: bool) -> Arc<ShapedLine> {
        let kind = ShapedKind::GutterNumber {
            active,
            is_dark: self.theme.is_dark,
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let color = if active {
                self.theme.text
            } else {
                self.theme.syntax
            };
            let run = TextRun {
                len: safe_text.len(),
                font: self.theme.font_for_style(RunStyle::SyntaxRevealed),
                color,
                background_color: None,
                underline: None,
                strikethrough: None,
            };
            let runs = if safe_text.is_empty() {
                Vec::new()
            } else {
                vec![run]
            };
            self.text_system
                .shape_line(SharedString::from(safe_text), px(12.0), &runs, None)
        })
    }

    pub fn shape_code_label(&self, text: &str) -> Arc<ShapedLine> {
        let kind = ShapedKind::CodeLabel {
            is_dark: self.theme.is_dark,
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let run = TextRun {
                len: safe_text.len(),
                font: gpui::font(self.theme.ui_font_family),
                color: self.theme.text_muted,
                background_color: None,
                underline: None,
                strikethrough: None,
            };
            let runs = if safe_text.is_empty() {
                Vec::new()
            } else {
                vec![run]
            };
            self.text_system
                .shape_line(SharedString::from(safe_text), px(11.5), &runs, None)
        })
    }

    pub fn shape_code_line(&self, text: &str) -> Arc<ShapedLine> {
        let kind = ShapedKind::CodeLine {
            is_dark: self.theme.is_dark,
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let font = self.theme.font_for_style(RunStyle::Code);
            let font_size = px(13.0);
            let spans = highlight_code_spans(&safe_text, &self.theme);
            let runs: Vec<TextRun> = spans
                .into_iter()
                .filter(|(range, _)| !range.is_empty())
                .map(|(range, color)| TextRun {
                    len: range.len(),
                    font: font.clone(),
                    color,
                    background_color: None,
                    underline: None,
                    strikethrough: None,
                })
                .collect();
            self.text_system
                .shape_line(SharedString::from(safe_text), font_size, &runs, None)
        })
    }

    pub fn shape_styled_text_with_tone(
        &self,
        text: &str,
        style: RunStyle,
        tone: TaskTone,
    ) -> Arc<ShapedLine> {
        let kind = ShapedKind::Styled {
            style,
            tone,
            is_dark: self.theme.is_dark,
            body_font_size_bits: self.theme.body_font_size.to_bits(),
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let font_size = self.theme.font_size_for_style(style);
            let color = self.theme.text_color(style, tone);
            let background_color = matches!(style, RunStyle::Code).then_some(self.theme.code_bg);
            let underline = self
                .theme
                .text_underline(style, tone)
                .map(|line| UnderlineStyle {
                    color: Some(line.color),
                    thickness: px(1.0),
                    wavy: line.wavy,
                });
            let run = TextRun {
                len: safe_text.len(),
                font: self.theme.font_for_style(style),
                color,
                background_color,
                underline,
                strikethrough: None,
            };
            let runs = if safe_text.is_empty() {
                Vec::new()
            } else {
                vec![run]
            };
            self.text_system
                .shape_line(SharedString::from(safe_text), font_size, &runs, None)
        })
    }

    pub fn shape_box_label(&self, kind: &BoxKind) -> Arc<ShapedLine> {
        let label = box_label_text(kind.as_shaper_kind());
        let style = box_label_style(kind.as_shaper_kind());
        self.shape_styled_text(&label, style)
    }

    pub fn shape_pill(&self, token: &str, tone: TaskTone) -> ShapedPill {
        let label = pill_label(token, self.today);
        let look = self.theme.pill_look(pill_state(token, self.today, tone));
        let text = self.shape_pill_text(&label.text, look.text);
        ShapedPill { label, look, text }
    }

    fn shape_pill_text(&self, text: &str, color: Hsla) -> Arc<ShapedLine> {
        let kind = ShapedKind::PillText {
            color_bits: pack_hsla(color),
            is_dark: self.theme.is_dark,
            body_font_size_bits: self.theme.body_font_size.to_bits(),
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            self.shape_pill_font_spans(safe_text.clone(), &[(0..safe_text.len(), color)])
        })
    }

    pub fn shape_pill_token(&self, text: &str, tone: TaskTone) -> Arc<ShapedLine> {
        let kind = ShapedKind::PillToken {
            tone,
            is_dark: self.theme.is_dark,
            body_font_size_bits: self.theme.body_font_size.to_bits(),
        };
        self.line_cache.get_or_shape(kind, text, || {
            let safe_text = sanitize_single_line(text);
            let struck = self.theme.struck_text_color(tone);
            let spans: Vec<(Range<usize>, Hsla)> = pill_token_parts(&safe_text)
                .into_iter()
                .map(|(range, part)| {
                    (
                        range,
                        struck.unwrap_or_else(|| self.theme.pill_part_color(part)),
                    )
                })
                .collect();
            self.shape_pill_font_spans(safe_text, &spans)
        })
    }

    fn shape_pill_font_spans(&self, text: String, spans: &[(Range<usize>, Hsla)]) -> ShapedLine {
        let runs: Vec<TextRun> = spans
            .iter()
            .filter(|(range, _)| !range.is_empty())
            .map(|(range, color)| TextRun {
                len: range.len(),
                font: self.theme.font_for_style(RunStyle::PillToken),
                color: *color,
                background_color: None,
                underline: None,
                strikethrough: None,
            })
            .collect();
        self.text_system.shape_line(
            SharedString::from(text),
            self.theme.font_size_for_style(RunStyle::PillToken),
            &runs,
            None,
        )
    }

    fn measure_single_line(&self, text: &str, style: RunStyle) -> f32 {
        if text.is_empty() {
            return 0.0;
        }
        let shaped = self.shape_styled_text(text, style);
        sanitize_non_negative(f32::from(shaped.width))
    }
}

impl TextShaper for GpuiTextShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match cluster {
            "" | "\n" | "\r\n" => 0.0,
            "\t" => self.measure_single_line(TAB_SPACES, style),
            _ => self.measure_single_line(cluster, style),
        }
    }

    fn line_metrics(&self, style: RunStyle) -> LineMetrics {
        let height = self.theme.line_height_for_style(style);
        LineMetrics::new(height, height * 0.8, height * 0.2)
    }

    fn measure_math(&self, tex: &str, display: bool) -> MathMeasure {
        let font_size = self.math_font_size(display);
        match self
            .math_cache
            .render(tex, display, font_size, self.theme.text)
        {
            Ok(rendered) => {
                if display {
                    let h = rendered.height + DISPLAY_MATH_SPACE_ABOVE + DISPLAY_MATH_SPACE_BELOW;
                    MathMeasure::Box(BoxSize::new(
                        rendered.width + INLINE_MATH_PAD_X * 2.0,
                        h.max(self.theme.body_line_height * 1.6),
                    ))
                } else {
                    MathMeasure::Box(BoxSize::new(
                        rendered.width + INLINE_MATH_PAD_X * 2.0,
                        rendered.height.max(self.theme.body_line_height),
                    ))
                }
            }
            Err(err) => MathMeasure::Error(MathErrorInfo {
                message: err.message,
                tex_range: err.span,
            }),
        }
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        let label = box_label_text(kind);
        let style = box_label_style(kind);
        let text_w = self.measure_single_line(&label, style);
        let base_h = self.theme.body_line_height;
        match kind {
            InlineBoxKind::InlineMath { .. } => {
                BoxSize::new((text_w + BOX_PADDING_X).max(24.0), base_h)
            }
            InlineBoxKind::DisplayMath { .. } => {
                BoxSize::new((text_w + BOX_PADDING_X * 2.0).max(80.0), base_h * 1.9)
            }
            InlineBoxKind::Frontmatter { .. } => {
                BoxSize::new((text_w + BOX_PADDING_X * 1.5).max(120.0), base_h)
            }
            InlineBoxKind::Checkbox { .. } => {
                let marker_w = self.measure_single_line("- [ ]", RunStyle::SyntaxRevealed);
                BoxSize::new(marker_w.max(24.0), COMPACT_BOX_HEIGHT)
            }
            InlineBoxKind::TaskPill { text } => pill_box_size(text, self.today, |label| {
                f32::from(self.shape_pill_text(label, self.theme.pill_text).width)
            }),
            InlineBoxKind::Image { target, .. } => {
                let max_w = self.max_image_width.max(120.0);
                let Some(cache) = self.image_cache.as_ref() else {
                    return BoxSize::new(
                        max_w.min(280.0),
                        IMAGE_PLACEHOLDER_HEIGHT + IMAGE_MARGIN_Y * 2.0,
                    );
                };
                match cache.lookup_or_queue(
                    self.note_path.as_deref(),
                    self.vault_root.as_deref(),
                    target,
                ) {
                    ImageLookup::Ready { width, height, .. } => {
                        let (display_w, display_h) =
                            image_display_size(width, height, max_w, IMAGE_MAX_HEIGHT);
                        BoxSize::new(display_w, display_h + IMAGE_MARGIN_Y * 2.0)
                    }
                    lookup @ ImageLookup::Loading => {
                        let label = image_placeholder_label(&lookup);
                        let label_w = f32::from(self.shape_code_label(&label).width);
                        let card_w = (label_w + 28.0).clamp(180.0, max_w);
                        BoxSize::new(card_w, IMAGE_LOADING_HEIGHT + IMAGE_MARGIN_Y * 2.0)
                    }
                    lookup @ (ImageLookup::NotFound { .. } | ImageLookup::Failed { .. }) => {
                        let label = image_placeholder_label(&lookup);
                        let label_w = f32::from(self.shape_code_label(&label).width);
                        let card_w = (label_w + 28.0).clamp(200.0, max_w);
                        BoxSize::new(card_w, IMAGE_PLACEHOLDER_HEIGHT + IMAGE_MARGIN_Y * 2.0)
                    }
                }
            }
        }
    }

    fn shape_run(&self, text: &str, style: RunStyle, grapheme_offsets: &[usize]) -> Vec<f32> {
        if grapheme_offsets.is_empty() {
            return Vec::new();
        }
        if text.is_empty() {
            return vec![0.0; grapheme_offsets.len()];
        }
        if text.contains('\t') || text.contains('\n') || text.contains('\r') {
            let mut xs = Vec::with_capacity(grapheme_offsets.len());
            let mut cur = 0.0_f32;
            xs.push(cur);
            for pair in grapheme_offsets.windows(2) {
                let cluster = text.get(pair[0]..pair[1]).unwrap_or("");
                cur += sanitize_non_negative(self.measure_grapheme(cluster, style));
                xs.push(cur);
            }
            return xs;
        }

        let shaped = self.shape_styled_text(text, style);
        let mut xs = Vec::with_capacity(grapheme_offsets.len());
        let mut cur = 0.0_f32;
        for &offset in grapheme_offsets {
            let clamped = offset.min(text.len());
            let raw = f32::from(shaped.x_for_index(clamped));
            let next = if raw.is_finite() && raw >= cur {
                raw
            } else {
                cur
            };
            cur = next;
            xs.push(cur);
        }
        xs
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PillGeometry {
    pub box_x: f32,
    pub box_w: f32,
    pub label_x: f32,
}

pub fn pill_label_width(label: &PillLabel, text_w: f32) -> f32 {
    let icon_w = if label.icon.is_some() {
        PILL_ICON_SIZE + PILL_ICON_GAP
    } else {
        0.0
    };
    icon_w + sanitize_non_negative(text_w)
}

pub fn pill_box_width(token: &str, today: Date, measure_text: impl Fn(&str) -> f32) -> f32 {
    let label = pill_label(token, today);
    let text_w = measure_text(&label.text);
    pill_footprint_width(pill_label_width(&label, text_w))
}

pub fn pill_box_size(token: &str, today: Date, measure_text: impl Fn(&str) -> f32) -> BoxSize {
    BoxSize::new(
        pill_box_width(token, today, measure_text),
        COMPACT_BOX_HEIGHT,
    )
    .with_ink_inset(PILL_MARGIN_X)
}

pub fn pill_footprint_width(label_w: f32) -> f32 {
    sanitize_non_negative(label_w) + (PILL_PADDING_X + PILL_MARGIN_X) * 2.0
}

pub fn pill_geometry(slot_x: f32, slot_w: f32) -> PillGeometry {
    let box_x = slot_x + PILL_MARGIN_X;
    PillGeometry {
        box_x,
        box_w: (sanitize_non_negative(slot_w) - PILL_MARGIN_X * 2.0).max(0.0),
        label_x: box_x + PILL_PADDING_X,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PillPart {
    Syntax,
    Value,
    HighPriority,
    Tag,
}

pub fn pill_token_parts(text: &str) -> Vec<(Range<usize>, PillPart)> {
    if text.starts_with('#') {
        return vec![(0..text.len(), PillPart::Tag)];
    }
    if text.starts_with("!high") {
        return vec![(0..text.len(), PillPart::HighPriority)];
    }
    if text.starts_with('@')
        && let Some(open) = text.find('(')
        && text.ends_with(')')
        && open + 2 < text.len()
    {
        let close = text.len() - 1;
        return vec![
            (0..open + 1, PillPart::Syntax),
            (open + 1..close, PillPart::Value),
            (close..text.len(), PillPart::Syntax),
        ];
    }
    vec![(0..text.len(), PillPart::Syntax)]
}

pub fn box_label_text(kind: InlineBoxKind<'_>) -> String {
    match kind {
        InlineBoxKind::InlineMath { tex } => {
            let trimmed = tex.trim();
            if trimmed.is_empty() {
                "math".to_owned()
            } else {
                trimmed.replace(['\n', '\r'], " ")
            }
        }
        InlineBoxKind::DisplayMath { tex } => {
            let trimmed = tex.trim();
            if trimmed.is_empty() {
                "display math".to_owned()
            } else {
                trimmed.replace(['\n', '\r'], " ")
            }
        }
        InlineBoxKind::Frontmatter { tags, aliases } => {
            format!("\u{203A} Properties \u{00B7} {tags} tags \u{00B7} {aliases} aliases")
        }
        InlineBoxKind::Checkbox { state } => match state {
            TaskState::Open => "[ ]".to_owned(),
            TaskState::Done => "[x]".to_owned(),
            TaskState::Cancelled => "[-]".to_owned(),
        },
        InlineBoxKind::TaskPill { text } => text.to_owned(),
        InlineBoxKind::Image { alt, target } => {
            if alt.trim().is_empty() {
                target.to_owned()
            } else {
                alt.to_owned()
            }
        }
    }
}

fn box_label_style(kind: InlineBoxKind<'_>) -> RunStyle {
    match kind {
        InlineBoxKind::InlineMath { .. } | InlineBoxKind::DisplayMath { .. } => {
            RunStyle::MathSource
        }
        InlineBoxKind::Frontmatter { .. }
        | InlineBoxKind::Checkbox { .. }
        | InlineBoxKind::TaskPill { .. }
        | InlineBoxKind::Image { .. } => RunStyle::CollapsedSummary,
    }
}

fn sanitize_single_line(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '\t' => out.push_str(TAB_SPACES),
            '\n' | '\r' => {}
            _ => out.push(ch),
        }
    }
    out
}

fn sanitize_non_negative(value: f32) -> f32 {
    if value.is_finite() && value >= 0.0 {
        value
    } else {
        0.0
    }
}

pub fn pixels_to_f32(value: Pixels) -> f32 {
    f32::from(value)
}

const CODE_KEYWORDS: &[&str] = &[
    "as",
    "assert",
    "async",
    "await",
    "break",
    "catch",
    "class",
    "const",
    "continue",
    "crate",
    "def",
    "default",
    "elif",
    "else",
    "enum",
    "export",
    "false",
    "fn",
    "for",
    "from",
    "function",
    "if",
    "impl",
    "import",
    "in",
    "let",
    "loop",
    "match",
    "mod",
    "move",
    "mut",
    "None",
    "not",
    "null",
    "Ok",
    "or",
    "pub",
    "ref",
    "return",
    "self",
    "Self",
    "Some",
    "struct",
    "trait",
    "true",
    "True",
    "False",
    "try",
    "type",
    "undefined",
    "use",
    "var",
    "where",
    "while",
    "with",
    "yield",
    "and",
    "Err",
];

fn highlight_code_spans(line: &str, theme: &EditorTheme) -> Vec<(Range<usize>, Hsla)> {
    let bytes = line.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut spans: Vec<(Range<usize>, Hsla)> = Vec::new();
    let default_color = theme.text_secondary;

    let push_span = |spans: &mut Vec<(Range<usize>, Hsla)>, range: Range<usize>, color: Hsla| {
        if range.is_empty() {
            return;
        }
        if let Some((prev_range, prev_color)) = spans.last_mut()
            && *prev_color == color
            && prev_range.end == range.start
        {
            prev_range.end = range.end;
            return;
        }
        spans.push((range, color));
    };

    while i < len {
        let b = bytes[i];
        if b == b'#' || (b == b'/' && i + 1 < len && bytes[i + 1] == b'/') {
            push_span(&mut spans, i..len, theme.code_com);
            break;
        }
        if b == b'"' || b == b'\'' {
            let quote = b;
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            push_span(&mut spans, start..i, theme.code_str);
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.' || bytes[i] == b'_')
            {
                i += 1;
            }
            push_span(&mut spans, start..i, theme.code_num);
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &line[start..i];
            let next_is_call = i < len && bytes[i] == b'(';
            let color = if CODE_KEYWORDS.contains(&word) {
                theme.code_kw
            } else if next_is_call {
                theme.code_fn
            } else {
                default_color
            };
            push_span(&mut spans, start..i, color);
            continue;
        }
        let ch_len = line[i..].chars().next().map_or(1, char::len_utf8);
        push_span(&mut spans, i..(i + ch_len), default_color);
        i += ch_len;
    }

    spans
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_pill_box_spans_its_slot_minus_margins_with_the_label_at_uniform_padding() {
        for (slot_x, label_w) in [(0.0, 0.0), (10.0, 18.5), (37.25, 24.0), (100.0, 96.75)] {
            let slot_w = pill_footprint_width(label_w);
            let g = pill_geometry(slot_x, slot_w);
            assert_eq!(g.box_x, slot_x + PILL_MARGIN_X);
            assert_eq!(g.box_x + g.box_w, slot_x + slot_w - PILL_MARGIN_X);
            assert_eq!(g.label_x - g.box_x, PILL_PADDING_X);
            assert_eq!(g.box_x + g.box_w - (g.label_x + label_w), PILL_PADDING_X);
        }
    }

    #[test]
    fn pill_token_parts_colour_key_syntax_value_priority_and_tag() {
        assert_eq!(
            pill_token_parts("@due(2026-12-05)"),
            [
                (0..5, PillPart::Syntax),
                (5..15, PillPart::Value),
                (15..16, PillPart::Syntax)
            ]
        );
        assert_eq!(pill_token_parts("!high"), [(0..5, PillPart::HighPriority)]);
        assert_eq!(pill_token_parts("!med"), [(0..4, PillPart::Syntax)]);
        assert_eq!(pill_token_parts("#a"), [(0..2, PillPart::Tag)]);
        assert_eq!(pill_token_parts("@every()"), [(0..8, PillPart::Syntax)]);
        for token in [
            "@due(2026-12-05)",
            "!high",
            "!med",
            "#a",
            "@every(2w)",
            "@x",
        ] {
            let parts = pill_token_parts(token);
            assert_eq!(parts.first().map(|p| p.0.start), Some(0));
            assert_eq!(parts.last().map(|p| p.0.end), Some(token.len()));
            assert!(parts.windows(2).all(|w| w[0].0.end == w[1].0.start));
        }
    }
}
