use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::ops::Range;

use anthology_parse::{Block, BlockKind, Document, Inline};
use anthology_text::Content;

use crate::layout::{
    CaretStop, Layout, LayoutConfig, VisualLine, VisualLineLayout, layout_line_range,
};
use crate::reveal::{CursorState, RevealState, compute_reveal, span_line_bounds};
use crate::runs::{DocumentDecorations, InlineRun, LineBlockStyle, MathErrorSpan, TokenClassifier};
use crate::shaper::{RunStyle, TextShaper, sanitize_positive};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct BlockCacheKey {
    content_hash: u64,
    ast_hash: u64,
    reveal_hash: u64,
    max_width_bits: Option<u32>,
    classify_addr: usize,
    is_gap: bool,
    at_eof: bool,
}

#[derive(Debug, Clone)]
struct CachedRelativeLine {
    rel_start: usize,
    rel_end: usize,
    rel_logical_line: usize,
    runs: Vec<InlineRun>,
    stops: Vec<CaretStop>,
    width: f32,
    height: f32,
    is_collapsed: bool,
    block_style: LineBlockStyle,
    strike: Option<(f32, f32)>,
}

#[derive(Debug, Clone)]
struct CachedMetrics {
    lines: Vec<CachedRelativeLine>,
    math_errors: Vec<MathErrorSpan>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CachedBlock {
    pub byte_range: Range<usize>,
    pub logical_lines: Range<usize>,
    pub visual_lines: Range<usize>,
    pub y_start: f32,
    pub height: f32,
    pub line_heights: Vec<f32>,
    pub line_ranges: Vec<VisualLine>,
    key: BlockCacheKey,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CacheSyncStats {
    pub hits: usize,
    pub misses: usize,
}

#[derive(Debug, Clone, Default)]
pub struct BlockHeightCache {
    entries: Vec<CachedBlock>,
    cache: HashMap<BlockCacheKey, CachedMetrics>,
    total_height: f32,
    total_visual_lines: usize,
    last_stats: CacheSyncStats,
}

struct Segment {
    logical_lines: Range<usize>,
    byte_range: Range<usize>,
    blocks: Vec<Block>,
}

impl BlockHeightCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn sync<S: TextShaper>(
        &mut self,
        text: &Content,
        document: &Document,
        cursor: CursorState,
        shaper: &S,
        config: LayoutConfig,
        classify: TokenClassifier,
    ) -> CacheSyncStats {
        let reveal = compute_reveal(text, document, cursor);
        let max_width = config.max_width.filter(|w| w.is_finite() && *w > 0.0);
        let max_width_bits = max_width.map(f32::to_bits);
        let classify_addr = classify as usize;
        let segments = partition_segments(text, document);

        let mut next_entries = Vec::with_capacity(segments.len());
        let mut next_cache = HashMap::with_capacity(segments.len());
        let mut stats = CacheSyncStats::default();
        let mut y = 0.0_f32;
        let mut visual_index = 0usize;
        let text_len = text.len_bytes();

        for seg in segments {
            let key = build_key(
                text,
                &seg,
                &reveal,
                max_width_bits,
                classify_addr,
                seg.byte_range.end == text_len,
            );
            let metrics = if let Some(hit) = self.cache.get(&key) {
                stats.hits += 1;
                hit.clone()
            } else {
                stats.misses += 1;
                compute_segment_metrics(text, &seg, &reveal, shaper, max_width, classify)
            };
            next_cache.insert(key, metrics.clone());

            let y_start = y;
            let visual_start = visual_index;
            let mut line_heights = Vec::with_capacity(metrics.lines.len());
            let mut line_ranges = Vec::with_capacity(metrics.lines.len());
            for line in &metrics.lines {
                y += line.height;
                line_heights.push(line.height);
                line_ranges.push(VisualLine::new(
                    seg.byte_range.start + line.rel_start,
                    seg.byte_range.start + line.rel_end,
                ));
                visual_index += 1;
            }
            next_entries.push(CachedBlock {
                byte_range: seg.byte_range,
                logical_lines: seg.logical_lines,
                visual_lines: visual_start..visual_index,
                y_start,
                height: y - y_start,
                line_heights,
                line_ranges,
                key,
            });
        }

        if next_entries.is_empty() {
            let base_height =
                sanitize_positive(shaper.line_metrics(RunStyle::BODY).line_height, 1.0);
            let key = BlockCacheKey {
                content_hash: 0,
                ast_hash: 0,
                reveal_hash: 0,
                max_width_bits,
                classify_addr,
                is_gap: true,
                at_eof: true,
            };
            next_entries.push(CachedBlock {
                byte_range: 0..0,
                logical_lines: 0..1,
                visual_lines: 0..1,
                y_start: 0.0,
                height: base_height,
                line_heights: vec![base_height],
                line_ranges: vec![VisualLine::new(0, 0)],
                key,
            });
            y = base_height;
            visual_index = 1;
        }

        self.entries = next_entries;
        self.cache = next_cache;
        self.total_height = y;
        self.total_visual_lines = visual_index;
        self.last_stats = stats;
        stats
    }

    pub fn sync_layout<S: TextShaper>(
        &mut self,
        text: &Content,
        document: &Document,
        cursor: CursorState,
        shaper: &S,
        config: LayoutConfig,
        classify: TokenClassifier,
    ) -> Layout {
        let reveal = compute_reveal(text, document, cursor);
        let max_width = config.max_width.filter(|w| w.is_finite() && *w > 0.0);
        let max_width_bits = max_width.map(f32::to_bits);
        let classify_addr = classify as usize;
        let segments = partition_segments(text, document);

        let mut next_entries = Vec::with_capacity(segments.len());
        let mut next_cache = HashMap::with_capacity(segments.len());
        let mut stats = CacheSyncStats::default();
        let mut y = 0.0_f32;
        let mut visual_index = 0usize;
        let text_len = text.len_bytes();
        let mut lines: Vec<VisualLineLayout> = Vec::with_capacity(self.total_visual_lines);
        let mut math_errors: Vec<MathErrorSpan> = Vec::new();

        for seg in segments {
            let key = build_key(
                text,
                &seg,
                &reveal,
                max_width_bits,
                classify_addr,
                seg.byte_range.end == text_len,
            );
            let metrics = if let Some(hit) = self.cache.get(&key) {
                stats.hits += 1;
                hit.clone()
            } else {
                stats.misses += 1;
                compute_segment_metrics(text, &seg, &reveal, shaper, max_width, classify)
            };
            next_cache.insert(key, metrics.clone());

            let base = seg.byte_range.start;
            let logical_base = seg.logical_lines.start;
            let y_start = y;
            let visual_start = visual_index;
            let mut line_heights = Vec::with_capacity(metrics.lines.len());
            let mut line_ranges = Vec::with_capacity(metrics.lines.len());

            for err in &metrics.math_errors {
                math_errors.push(MathErrorSpan {
                    span: (base + err.span.start)..(base + err.span.end),
                    error_range: (base + err.error_range.start)..(base + err.error_range.end),
                    message: err.message.clone(),
                    display: err.display,
                });
            }

            for line in &metrics.lines {
                let line_y = y;
                y += line.height;
                let range = VisualLine::new(base + line.rel_start, base + line.rel_end);
                line_heights.push(line.height);
                line_ranges.push(range);
                let runs = line
                    .runs
                    .iter()
                    .map(|run| InlineRun {
                        range: (base + run.range.start)..(base + run.range.end),
                        kind: run.kind.clone(),
                        x: run.x,
                        width: run.width,
                    })
                    .collect();
                let stops = line
                    .stops
                    .iter()
                    .map(|stop| CaretStop {
                        offset: base + stop.offset,
                        x: stop.x,
                    })
                    .collect();
                lines.push(VisualLineLayout {
                    range,
                    logical_line: logical_base + line.rel_logical_line,
                    runs,
                    stops,
                    y: line_y,
                    width: line.width,
                    height: line.height,
                    is_collapsed: line.is_collapsed,
                    block_style: line.block_style,
                    strike: line.strike,
                });
                visual_index += 1;
            }
            next_entries.push(CachedBlock {
                byte_range: seg.byte_range,
                logical_lines: seg.logical_lines,
                visual_lines: visual_start..visual_index,
                y_start,
                height: y - y_start,
                line_heights,
                line_ranges,
                key,
            });
        }

        if next_entries.is_empty() {
            let base_height =
                sanitize_positive(shaper.line_metrics(RunStyle::BODY).line_height, 1.0);
            let key = BlockCacheKey {
                content_hash: 0,
                ast_hash: 0,
                reveal_hash: 0,
                max_width_bits,
                classify_addr,
                is_gap: true,
                at_eof: true,
            };
            next_entries.push(CachedBlock {
                byte_range: 0..0,
                logical_lines: 0..1,
                visual_lines: 0..1,
                y_start: 0.0,
                height: base_height,
                line_heights: vec![base_height],
                line_ranges: vec![VisualLine::new(0, 0)],
                key,
            });
            lines.push(VisualLineLayout {
                range: VisualLine::new(0, 0),
                logical_line: 0,
                runs: Vec::new(),
                stops: vec![CaretStop { offset: 0, x: 0.0 }],
                y: 0.0,
                width: 0.0,
                height: base_height,
                is_collapsed: false,
                block_style: LineBlockStyle::default(),
                strike: None,
            });
            y = base_height;
            visual_index = 1;
        }

        if let Some(last) = lines.last_mut()
            && !last.is_collapsed
            && last.stops.last().map(|s| s.offset) != Some(last.range.end)
        {
            last.stops.push(CaretStop {
                offset: last.range.end,
                x: last.width,
            });
        }

        self.entries = next_entries;
        self.cache = next_cache;
        self.total_height = y;
        self.total_visual_lines = visual_index;
        self.last_stats = stats;

        Layout::from_parts(lines, reveal, math_errors, config.viewport_height, y)
    }

    pub fn invalidate_all(&mut self) {
        self.cache.clear();
    }

    pub fn invalidate_range(&mut self, byte_range: Range<usize>) {
        for entry in &self.entries {
            if entry.byte_range.start < byte_range.end && byte_range.start < entry.byte_range.end {
                self.cache.remove(&entry.key);
            }
        }
    }

    pub fn entries(&self) -> &[CachedBlock] {
        &self.entries
    }

    pub fn block_count(&self) -> usize {
        self.entries.len()
    }

    pub fn total_height(&self) -> f32 {
        self.total_height
    }

    pub fn total_visual_lines(&self) -> usize {
        self.total_visual_lines
    }

    pub fn last_stats(&self) -> CacheSyncStats {
        self.last_stats
    }

    pub fn block_at_y(&self, y: f32) -> Option<&CachedBlock> {
        if self.entries.is_empty() {
            return None;
        }
        if y.is_nan() || y <= 0.0 {
            return self.entries.first();
        }
        if y.is_infinite() {
            return self.entries.last();
        }
        let idx = self
            .entries
            .partition_point(|b| b.y_start + b.height <= y)
            .min(self.entries.len() - 1);
        Some(&self.entries[idx])
    }

    pub fn block_at_offset(&self, offset: usize) -> Option<&CachedBlock> {
        if self.entries.is_empty() {
            return None;
        }
        let idx = self
            .entries
            .partition_point(|b| b.byte_range.end <= offset)
            .min(self.entries.len() - 1);
        Some(&self.entries[idx])
    }

    pub fn visual_line_at_y(&self, y: f32) -> Option<(usize, VisualLine, f32, f32)> {
        let block = self.block_at_y(y)?;
        let mut line_y = block.y_start;
        for (i, (&height, &range)) in block
            .line_heights
            .iter()
            .zip(&block.line_ranges)
            .enumerate()
        {
            if y < line_y + height || i + 1 == block.line_heights.len() {
                return Some((block.visual_lines.start + i, range, line_y, height));
            }
            line_y += height;
        }
        None
    }

    pub fn y_of_offset(&self, offset: usize) -> Option<f32> {
        let block = self.block_at_offset(offset)?;
        let mut line_y = block.y_start;
        for (&height, &range) in block.line_heights.iter().zip(&block.line_ranges) {
            if offset < range.end {
                return Some(line_y);
            }
            line_y += height;
        }
        block
            .line_heights
            .last()
            .map(|h| (line_y - h).max(block.y_start))
    }

    pub fn visible_blocks(&self, scroll_y: f32, viewport_height: f32) -> &[CachedBlock] {
        if self.entries.is_empty() {
            return &[];
        }
        let top = if scroll_y.is_finite() {
            scroll_y.max(0.0)
        } else {
            0.0
        };
        let height = if viewport_height.is_finite() {
            viewport_height.max(0.0)
        } else {
            0.0
        };
        let bottom = top + height;
        let first = self
            .entries
            .partition_point(|b| b.y_start + b.height <= top)
            .min(self.entries.len() - 1);
        let end = self
            .entries
            .partition_point(|b| b.y_start < bottom)
            .max(first + 1)
            .min(self.entries.len());
        &self.entries[first..end]
    }
}

fn partition_segments(text: &Content, document: &Document) -> Vec<Segment> {
    let line_count = text.line_count();
    let mut grouped: Vec<(Range<usize>, Vec<Block>)> = Vec::new();
    for block in document.blocks() {
        let Some((first_line, last_line)) = span_line_bounds(text, block.span()) else {
            continue;
        };
        let line_range = first_line..(last_line + 1).min(line_count);
        if line_range.is_empty() {
            continue;
        }
        if let Some((prev_range, prev_blocks)) = grouped.last_mut()
            && line_range.start < prev_range.end
        {
            prev_range.end = prev_range.end.max(line_range.end);
            prev_blocks.push(block);
        } else {
            grouped.push((line_range, vec![block]));
        }
    }

    let mut segments = Vec::new();
    let mut cursor_line = 0usize;
    for (line_range, blocks) in grouped {
        if cursor_line < line_range.start {
            segments.push(make_segment(
                text,
                cursor_line..line_range.start,
                Vec::new(),
            ));
        }
        cursor_line = line_range.end;
        segments.push(make_segment(text, line_range, blocks));
    }
    if cursor_line < line_count {
        segments.push(make_segment(text, cursor_line..line_count, Vec::new()));
    }
    segments
}

fn make_segment(text: &Content, logical_lines: Range<usize>, blocks: Vec<Block>) -> Segment {
    let start = text.line_range(logical_lines.start).map_or(0, |r| r.start);
    let end = logical_lines
        .end
        .checked_sub(1)
        .and_then(|last| text.line_range(last).ok())
        .map_or(start, |r| r.end);
    Segment {
        logical_lines,
        byte_range: start..end,
        blocks,
    }
}

fn compute_segment_metrics<S: TextShaper>(
    text: &Content,
    seg: &Segment,
    reveal: &RevealState,
    shaper: &S,
    max_width: Option<f32>,
    classify: TokenClassifier,
) -> CachedMetrics {
    let decorations =
        DocumentDecorations::build_for_blocks(text, seg.blocks.clone(), reveal, shaper, classify);
    let mut visual_lines: Vec<VisualLineLayout> = Vec::new();
    layout_line_range(
        text,
        &decorations,
        reveal,
        shaper,
        max_width,
        seg.logical_lines.clone(),
        &mut visual_lines,
    );
    let base = seg.byte_range.start;
    let logical_base = seg.logical_lines.start;
    let math_errors = decorations
        .math_errors
        .into_iter()
        .map(|err| MathErrorSpan {
            span: err.span.start.saturating_sub(base)..err.span.end.saturating_sub(base),
            error_range: err.error_range.start.saturating_sub(base)
                ..err.error_range.end.saturating_sub(base),
            message: err.message,
            display: err.display,
        })
        .collect();
    let lines = visual_lines
        .into_iter()
        .map(|vl| CachedRelativeLine {
            rel_start: vl.range.start.saturating_sub(base),
            rel_end: vl.range.end.saturating_sub(base),
            rel_logical_line: vl.logical_line.saturating_sub(logical_base),
            runs: vl
                .runs
                .into_iter()
                .map(|run| InlineRun {
                    range: run.range.start.saturating_sub(base)..run.range.end.saturating_sub(base),
                    kind: run.kind,
                    x: run.x,
                    width: run.width,
                })
                .collect(),
            stops: vl
                .stops
                .into_iter()
                .map(|stop| CaretStop {
                    offset: stop.offset.saturating_sub(base),
                    x: stop.x,
                })
                .collect(),
            width: vl.width,
            height: vl.height,
            is_collapsed: vl.is_collapsed,
            block_style: vl.block_style,
            strike: vl.strike,
        })
        .collect();
    CachedMetrics { lines, math_errors }
}

struct FnvHasher(u64);

impl FnvHasher {
    const fn new() -> Self {
        Self(0xcbf29ce484222325)
    }
}

impl Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 ^= u64::from(b);
            self.0 = self.0.wrapping_mul(0x100000001b3);
        }
    }
}

fn build_key(
    text: &Content,
    seg: &Segment,
    reveal: &RevealState,
    max_width_bits: Option<u32>,
    classify_addr: usize,
    at_eof: bool,
) -> BlockCacheKey {
    let mut content_hasher = FnvHasher::new();
    let slice = text.slice(seg.byte_range.clone()).unwrap_or_default();
    slice.hash(&mut content_hasher);
    seg.logical_lines.len().hash(&mut content_hasher);

    let mut ast_hasher = FnvHasher::new();
    let base = seg.byte_range.start;
    seg.blocks.len().hash(&mut ast_hasher);
    for block in &seg.blocks {
        block.len().hash(&mut ast_hasher);
        for node in block.nodes() {
            node.span.start.saturating_sub(base).hash(&mut ast_hasher);
            node.span.end.saturating_sub(base).hash(&mut ast_hasher);
            hash_block_kind(&node.kind, base, &mut ast_hasher);
            node.inlines.len().hash(&mut ast_hasher);
            for inline in &node.inlines {
                hash_inline(inline, base, &mut ast_hasher);
            }
        }
    }

    let mut reveal_hasher = FnvHasher::new();
    let first_line = seg.logical_lines.start;
    for line in reveal.touched_lines_in(seg.logical_lines.clone()) {
        (line - first_line).hash(&mut reveal_hasher);
    }
    0xffu8.hash(&mut reveal_hasher);
    for span in reveal.revealed_blocks() {
        if span.start < seg.byte_range.end && seg.byte_range.start < span.end {
            span.start.saturating_sub(base).hash(&mut reveal_hasher);
            span.end.saturating_sub(base).hash(&mut reveal_hasher);
        }
    }
    0xfeu8.hash(&mut reveal_hasher);
    for span in reveal.revealed_inlines() {
        if span.start < seg.byte_range.end && seg.byte_range.start < span.end {
            span.start.saturating_sub(base).hash(&mut reveal_hasher);
            span.end.saturating_sub(base).hash(&mut reveal_hasher);
        }
    }

    BlockCacheKey {
        content_hash: content_hasher.finish(),
        ast_hash: ast_hasher.finish(),
        reveal_hash: reveal_hasher.finish(),
        max_width_bits,
        classify_addr,
        is_gap: seg.blocks.is_empty(),
        at_eof,
    }
}

fn hash_block_kind(kind: &BlockKind, base: usize, h: &mut impl Hasher) {
    std::mem::discriminant(kind).hash(h);
    match kind {
        BlockKind::Frontmatter(fm) => {
            fm.yaml.start.saturating_sub(base).hash(h);
            fm.yaml.end.saturating_sub(base).hash(h);
            fm.tags.hash(h);
            fm.aliases.hash(h);
        }
        BlockKind::Heading { level, content } => {
            level.hash(h);
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
            content.lines.len().hash(h);
        }
        BlockKind::List { ordered } => ordered.hash(h),
        BlockKind::ListItem(item) => {
            item.depth.hash(h);
            item.marker.start.saturating_sub(base).hash(h);
            item.marker.end.saturating_sub(base).hash(h);
            if let Some(task) = item.task {
                std::mem::discriminant(&task.state).hash(h);
                task.checkbox.start.saturating_sub(base).hash(h);
                task.checkbox.end.saturating_sub(base).hash(h);
            }
        }
        BlockKind::FencedCode { info, content } => {
            if let Some(span) = info {
                span.start.saturating_sub(base).hash(h);
                span.end.saturating_sub(base).hash(h);
            }
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
        }
        BlockKind::IndentedCode { content } => {
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
        }
        BlockKind::DisplayMath { content, closed } => {
            closed.hash(h);
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
        }
        BlockKind::Paragraph
        | BlockKind::BlockQuote
        | BlockKind::ThematicBreak
        | BlockKind::Html
        | BlockKind::LinkDefinitions => {}
    }
}

fn hash_inline(inline: &Inline, base: usize, h: &mut impl Hasher) {
    std::mem::discriminant(inline).hash(h);
    let span = inline.span();
    span.start.saturating_sub(base).hash(h);
    span.end.saturating_sub(base).hash(h);
    match inline {
        Inline::Math {
            display, content, ..
        } => {
            display.hash(h);
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
        }
        Inline::Code { content, .. } => {
            content.span.start.saturating_sub(base).hash(h);
            content.span.end.saturating_sub(base).hash(h);
        }
        Inline::Link { label, image, .. } => {
            image.hash(h);
            label.start.saturating_sub(base).hash(h);
            label.end.saturating_sub(base).hash(h);
        }
        Inline::Emphasis {
            content, marker, ..
        }
        | Inline::Strong {
            content, marker, ..
        } => {
            marker.hash(h);
            content.start.saturating_sub(base).hash(h);
            content.end.saturating_sub(base).hash(h);
        }
        _ => {}
    }
}
