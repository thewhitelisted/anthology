use std::ops::Range;

use anthology_layout::{Layout, VisualLine as LayoutVisualLine};
use anthology_vim::{LayoutQuery, Viewport as VimViewport, VisualLine as VimVisualLine};

pub struct VimLayoutAdapter<'a> {
    layout: &'a Layout,
}

impl<'a> VimLayoutAdapter<'a> {
    pub fn new(layout: &'a Layout) -> Self {
        Self { layout }
    }

    pub fn layout(&self) -> &'a Layout {
        self.layout
    }
}

fn to_vim_line(line: LayoutVisualLine) -> VimVisualLine {
    VimVisualLine {
        start: line.start,
        end: line.end,
    }
}

fn from_vim_line(line: VimVisualLine) -> LayoutVisualLine {
    LayoutVisualLine::new(line.start, line.end)
}

impl LayoutQuery for VimLayoutAdapter<'_> {
    fn visual_line_at(&self, offset: usize) -> VimVisualLine {
        to_vim_line(self.layout.visual_line_at(offset))
    }

    fn visual_line_above(&self, line: VimVisualLine) -> Option<VimVisualLine> {
        self.layout
            .visual_line_above(from_vim_line(line))
            .map(to_vim_line)
    }

    fn visual_line_below(&self, line: VimVisualLine) -> Option<VimVisualLine> {
        self.layout
            .visual_line_below(from_vim_line(line))
            .map(to_vim_line)
    }

    fn x_of(&self, offset: usize) -> f32 {
        self.layout.x_of(offset)
    }

    fn offset_at_x(&self, line: VimVisualLine, x: f32) -> usize {
        self.layout.offset_at_x(from_vim_line(line), x)
    }

    fn viewport(&self) -> VimViewport {
        let vp = self.layout.viewport();
        VimViewport {
            first: to_vim_line(vp.first),
            last: to_vim_line(vp.last),
        }
    }

    fn revealed(&self) -> Vec<Range<usize>> {
        self.layout.revealed()
    }
}
