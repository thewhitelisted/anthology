use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use anthology_math::{MathError, MathStyle, RenderedMath, hash_tex, render_math};
use gpui::Hsla;

use crate::fonts::math_fonts;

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

struct CacheEntry {
    tex: String,
    value: CacheValue,
    last_used: u64,
}

#[derive(Default)]
struct CacheInner {
    buckets: HashMap<MathCacheKey, Vec<CacheEntry>>,
    entry_count: usize,
    clock: u64,
    hits: u64,
    misses: u64,
}

impl CacheInner {
    fn next_tick(&mut self) -> u64 {
        self.clock = self.clock.wrapping_add(1);
        self.clock
    }

    fn evict_lru_half(&mut self) {
        if self.entry_count < MAX_CACHE_ENTRIES {
            return;
        }
        let mut timestamps: Vec<u64> = self
            .buckets
            .values()
            .flat_map(|entries| entries.iter().map(|entry| entry.last_used))
            .collect();
        if timestamps.is_empty() {
            self.entry_count = 0;
            return;
        }
        let cut_index = timestamps.len() / 2;
        let (_, &mut cutoff, _) = timestamps.select_nth_unstable(cut_index);
        let mut remaining = 0usize;
        self.buckets.retain(|_, entries| {
            entries.retain(|entry| entry.last_used > cutoff);
            remaining += entries.len();
            !entries.is_empty()
        });
        if remaining >= MAX_CACHE_ENTRIES {
            self.buckets.clear();
            remaining = 0;
        }
        self.entry_count = remaining;
    }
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

        if let Ok(mut guard) = self.inner.lock() {
            let tick = guard.next_tick();
            if let Some(entries) = guard.buckets.get_mut(&key)
                && let Some(entry) = entries.iter_mut().find(|entry| entry.tex == tex)
            {
                entry.last_used = tick;
                let res = entry.value.clone();
                guard.hits += 1;
                return res;
            }
        }

        let style = if display {
            MathStyle::Display
        } else {
            MathStyle::Inline
        };
        let computed = render_math(tex, style, font_size, math_fonts()).map(Arc::new);

        if let Ok(mut guard) = self.inner.lock() {
            guard.misses += 1;
            let tick = guard.next_tick();
            if let Some(entries) = guard.buckets.get_mut(&key)
                && let Some(entry) = entries.iter_mut().find(|entry| entry.tex == tex)
            {
                entry.value = computed.clone();
                entry.last_used = tick;
                return computed;
            }
            if guard.entry_count >= MAX_CACHE_ENTRIES {
                guard.evict_lru_half();
            }
            guard.buckets.entry(key).or_default().push(CacheEntry {
                tex: tex.to_owned(),
                value: computed.clone(),
                last_used: tick,
            });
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
