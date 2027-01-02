use crate::editor_view::CODE_BLOCK_PAD_X;

pub const OUTLINE_MAX_TEXT_W: f32 = 104.0;
pub const OUTLINE_MIN_TEXT_W: f32 = 80.0;
pub const OUTLINE_MIN_SIDE_GAP: f32 = 56.0;
pub const OUTLINE_GUTTER_GAP: f32 = 12.0;
pub const OUTLINE_EDGE_INSET: f32 = 48.0;

#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct OutlineInk {
    pub left: f32,
    pub right_rest: f32,
    pub right_current: f32,
    pub top: f32,
    pub bottom: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OutlineSpace {
    pub margin: f32,
    pub gutter: f32,
    pub height: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OutlinePlace {
    pub left: f32,
    pub top: f32,
}

impl OutlineSpace {
    fn right_limit(&self) -> f32 {
        self.margin - self.gutter - CODE_BLOCK_PAD_X - OUTLINE_GUTTER_GAP
    }

    pub fn text_width(&self) -> Option<f32> {
        if !self.margin.is_finite() || self.height < OUTLINE_EDGE_INSET * 2.0 + 64.0 {
            return None;
        }
        let width = (self.margin - OUTLINE_MIN_SIDE_GAP * 2.0).min(OUTLINE_MAX_TEXT_W);
        let clears_gutter = self.gutter == 0.0 || (self.margin + width) * 0.5 <= self.right_limit();
        (width >= OUTLINE_MIN_TEXT_W && clears_gutter).then_some(width)
    }

    pub fn place(&self, ink: &OutlineInk) -> OutlinePlace {
        let right = (ink.right_rest + ink.right_current) * 0.5;
        let top = (self.height - ink.top - ink.bottom) * 0.5;
        OutlinePlace {
            left: (self.margin - ink.left - right) * 0.5,
            top,
        }
    }

    pub fn hold(&self, held: OutlinePlace, ink: &OutlineInk) -> OutlinePlace {
        let most = (self.right_limit() - ink.right_current).max(0.0);
        OutlinePlace {
            left: held.left.min(most),
            top: held.top,
        }
    }

    pub fn viewport(&self, top: f32, list_height: f32) -> (f32, f32) {
        let lowest = self.height - OUTLINE_EDGE_INSET;
        if top >= OUTLINE_EDGE_INSET && top + list_height <= lowest {
            (top, list_height)
        } else {
            let full = lowest - OUTLINE_EDGE_INSET;
            let height = list_height.min(full);
            let top = top.clamp(OUTLINE_EDGE_INSET, lowest - height);
            (top, height)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn space(margin: f32, gutter: f32, height: f32) -> OutlineSpace {
        OutlineSpace {
            margin,
            gutter,
            height,
        }
    }

    fn ink(right: f32, list_height: f32) -> OutlineInk {
        OutlineInk {
            left: 0.5,
            right_rest: right - 1.0,
            right_current: right,
            top: 6.0,
            bottom: list_height - 7.0,
        }
    }

    #[test]
    fn text_width_follows_the_margin_up_to_a_cap_and_then_hides() {
        let width = |margin| space(margin, 0.0, 600.0).text_width();
        assert_eq!(width(191.9), None);
        assert_eq!(width(192.0), Some(80.0));
        assert_eq!(width(210.0), Some(98.0));
        assert_eq!(width(216.0), Some(104.0));
        assert_eq!(width(900.0), Some(104.0));
        assert_eq!(width(f32::NAN), None);
        assert_eq!(width(f32::INFINITY), None);
        assert_eq!(space(300.0, 0.0, 159.0).text_width(), None);
        assert_eq!(space(239.0, 42.0, 600.0).text_width(), None);
        assert_eq!(space(240.0, 42.0, 600.0).text_width(), Some(104.0));
    }

    #[test]
    fn ink_is_evenly_spaced_on_all_four_sides() {
        for margin in 192..700_u16 {
            let space = space(f32::from(margin), 0.0, 480.0 + f32::from(margin));
            let ink = ink(f32::from(margin % 60) + 40.0, 220.0);
            let place = space.place(&ink);
            let left_gap = place.left + ink.left;
            for right in [ink.right_rest, ink.right_current] {
                let right_gap = space.margin - place.left - right;
                assert!((left_gap - right_gap).abs() <= 1.0);
            }
            let above = place.top + ink.top;
            let below = space.height - place.top - ink.bottom;
            assert!((above - below).abs() < 0.01);
        }
    }

    #[test]
    fn a_list_that_is_too_tall_gets_equal_insets() {
        for list_height in [100.0, 480.0, 503.0, 504.0, 505.0, 520.0, 5000.0] {
            let space = space(210.0, 0.0, 600.0);
            let place = space.place(&ink(90.0, list_height));
            let (top, height) = space.viewport(place.top, list_height);
            assert!(top >= 48.0 && top + height <= 552.0);
            if list_height > 504.0 {
                assert_eq!((top, height), (48.0, 504.0));
            } else {
                assert_eq!(height, list_height);
            }
        }
    }

    #[test]
    fn a_held_list_stays_put_until_it_would_leave_its_space() {
        let space = space(210.0, 0.0, 600.0);
        let held = OutlinePlace {
            left: 70.0,
            top: 200.0,
        };
        assert_eq!(space.hold(held, &ink(98.0, 200.0)), held);
        assert_eq!(space.hold(held, &ink(120.0, 200.0)).left, 64.0);
        assert_eq!(space.viewport(200.0, 300.0), (200.0, 300.0));
        assert_eq!(space.viewport(200.0, 400.0), (152.0, 400.0));
        assert_eq!(space.viewport(200.0, 900.0), (48.0, 504.0));
    }
}
