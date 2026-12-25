use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use anthology_math::{MathError, MathStyle, RenderedMath, hash_tex, render_math};
use gpui::Hsla;

pub const MATH_INLINE_SCALE: f32 = 1.02;
pub const MATH_DISPLAY_SCALE: f32 = 0.97;
pub const DISPLAY_MATH_SPACE_ABOVE: f32 = 14.0;
pub const DISPLAY_MATH_SPACE_BELOW: f32 = 18.0;
pub const INLINE_MATH_PAD_X: f32 = 4.0;
const MAX_CACHE_ENTRIES: usize = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct MathCacheKey {
    tex_hash: u64,
    display: bool,
    font_size_bits: u32,
    color_bits: u32,
}

type CacheValue = Result<Arc<RenderedMath>, MathError>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MathCacheStats {
    pub hits: u64,
    pub misses: u64,
    pub entries: usize,
}

#[derive(Default)]
struct CacheInner {
    buckets: HashMap<MathCacheKey, Vec<(String, CacheValue)>>,
    entry_count: usize,
    hits: u64,
    misses: u64,
}

pub struct MathRenderCache {
    inner: Mutex<CacheInner>,
}

impl Default for MathRenderCache {
    fn default() -> Self {
        Self::new()
    }
}

impl MathRenderCache {
    pub fn new() -> Self {
        Self {
            inner: Mutex::new(CacheInner::default()),
        }
    }

    pub fn render(
        &self,
        tex: &str,
        display: bool,
        font_size: f32,
        color: Hsla,
    ) -> Result<Arc<RenderedMath>, MathError> {
        let key = MathCacheKey {
            tex_hash: hash_tex(tex),
            display,
            font_size_bits: font_size.to_bits(),
            color_bits: pack_hsla(color),
        };

        if let Ok(mut guard) = self.inner.lock()
            && let Some(entries) = guard.buckets.get(&key)
            && let Some((_, cached)) = entries.iter().find(|(k, _)| k == tex)
        {
            let res = cached.clone();
            guard.hits += 1;
            return res;
        }

        let style = if display {
            MathStyle::Display
        } else {
            MathStyle::Inline
        };
        let computed = render_math(tex, style, font_size).map(Arc::new);

        if let Ok(mut guard) = self.inner.lock() {
            guard.misses += 1;
            if guard.entry_count >= MAX_CACHE_ENTRIES {
                guard.buckets.clear();
                guard.entry_count = 0;
            }
            guard
                .buckets
                .entry(key)
                .or_default()
                .push((tex.to_owned(), computed.clone()));
            guard.entry_count += 1;
        }
        computed
    }

    pub fn stats(&self) -> MathCacheStats {
        self.inner.lock().map_or(
            MathCacheStats {
                hits: 0,
                misses: 0,
                entries: 0,
            },
            |guard| MathCacheStats {
                hits: guard.hits,
                misses: guard.misses,
                entries: guard.entry_count,
            },
        )
    }

    pub fn clear(&self) {
        if let Ok(mut guard) = self.inner.lock() {
            guard.buckets.clear();
            guard.entry_count = 0;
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
