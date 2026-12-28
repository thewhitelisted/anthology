use std::time::{Duration, Instant};

pub const BLINK_ON: Duration = Duration::from_millis(530);
pub const BLINK_OFF: Duration = Duration::from_millis(530);
pub const INPUT_HOLD: Duration = Duration::from_millis(500);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CaretBlink {
    last_input: Instant,
    focused: bool,
    composing: bool,
    reduced_motion: bool,
}

impl CaretBlink {
    pub fn new(now: Instant) -> Self {
        Self {
            last_input: now,
            focused: true,
            composing: false,
            reduced_motion: false,
        }
    }

    pub fn reduced_motion(&self) -> bool {
        self.reduced_motion
    }

    pub fn set_reduced_motion(&mut self, reduced_motion: bool, now: Instant) {
        if self.reduced_motion && !reduced_motion {
            self.last_input = now;
        }
        self.reduced_motion = reduced_motion;
    }

    pub fn input(&mut self, now: Instant) {
        self.last_input = now;
    }

    pub fn set_focused(&mut self, focused: bool, now: Instant) {
        if focused && !self.focused {
            self.last_input = now;
        }
        self.focused = focused;
    }

    pub fn set_composing(&mut self, composing: bool, now: Instant) {
        if self.composing && !composing {
            self.last_input = now;
        }
        self.composing = composing;
    }

    pub fn visible(&self, now: Instant) -> bool {
        if !self.focused {
            return false;
        }
        if self.composing || self.reduced_motion {
            return true;
        }
        match self.blink_phase(now) {
            None => true,
            Some(phase) => phase >= BLINK_OFF,
        }
    }

    pub fn next_change(&self, now: Instant) -> Option<Duration> {
        if !self.focused || self.composing || self.reduced_motion {
            return None;
        }
        let since = now.saturating_duration_since(self.last_input);
        Some(match self.blink_phase(now) {
            None => INPUT_HOLD - since,
            Some(phase) if phase < BLINK_OFF => BLINK_OFF - phase,
            Some(phase) => BLINK_OFF + BLINK_ON - phase,
        })
    }

    fn blink_phase(&self, now: Instant) -> Option<Duration> {
        let since = now.saturating_duration_since(self.last_input);
        let blinking = since.checked_sub(INPUT_HOLD)?;
        let period = (BLINK_OFF + BLINK_ON).as_nanos();
        let phase = blinking.as_nanos() % period;
        Some(Duration::from_nanos(
            u64::try_from(phase).expect("phase is below one blink period"),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ms(n: u64) -> Duration {
        Duration::from_millis(n)
    }

    #[test]
    fn caret_is_solid_for_the_hold_after_input_then_toggles_off_and_on() {
        let t0 = Instant::now();
        let blink = CaretBlink::new(t0);
        for at in [0, 1, 250, 499] {
            assert!(blink.visible(t0 + ms(at)), "solid at {at} ms");
        }
        for at in [500, 700, 1029] {
            assert!(!blink.visible(t0 + ms(at)), "hidden at {at} ms");
        }
        for at in [1030, 1300, 1559] {
            assert!(blink.visible(t0 + ms(at)), "shown at {at} ms");
        }
        assert!(!blink.visible(t0 + ms(1560)));
        assert!(blink.visible(t0 + ms(2090)));
    }

    #[test]
    fn next_change_lands_exactly_on_each_visibility_flip() {
        let t0 = Instant::now();
        let blink = CaretBlink::new(t0);
        assert_eq!(blink.next_change(t0), Some(ms(500)));
        assert_eq!(blink.next_change(t0 + ms(200)), Some(ms(300)));
        assert_eq!(blink.next_change(t0 + ms(500)), Some(ms(530)));
        assert_eq!(blink.next_change(t0 + ms(1030)), Some(ms(530)));
        assert_eq!(blink.next_change(t0 + ms(1100)), Some(ms(460)));
        let mut at = t0;
        let mut seen = blink.visible(at);
        for _ in 0..6 {
            let step = blink.next_change(at).expect("focused caret blinks");
            let before = at + step - Duration::from_nanos(1);
            assert_eq!(blink.visible(before), seen);
            at += step;
            assert_ne!(blink.visible(at), seen);
            seen = blink.visible(at);
        }
    }

    #[test]
    fn any_input_shows_the_caret_solid_and_restarts_the_cycle() {
        let t0 = Instant::now();
        let mut blink = CaretBlink::new(t0);
        assert!(!blink.visible(t0 + ms(600)));
        blink.input(t0 + ms(600));
        assert!(blink.visible(t0 + ms(600)));
        assert!(blink.visible(t0 + ms(1099)));
        assert!(!blink.visible(t0 + ms(1100)));
        assert_eq!(blink.next_change(t0 + ms(600)), Some(ms(500)));
    }

    #[test]
    fn unfocused_caret_is_hidden_and_needs_no_timer_until_focus_returns_solid() {
        let t0 = Instant::now();
        let mut blink = CaretBlink::new(t0);
        blink.set_focused(false, t0 + ms(100));
        for at in [100, 300, 1200, 5000] {
            assert!(!blink.visible(t0 + ms(at)));
            assert_eq!(blink.next_change(t0 + ms(at)), None);
        }
        blink.input(t0 + ms(5000));
        assert!(!blink.visible(t0 + ms(5000)));
        blink.set_focused(true, t0 + ms(6000));
        assert!(blink.visible(t0 + ms(6000)));
        assert!(blink.visible(t0 + ms(6499)));
        assert!(!blink.visible(t0 + ms(6500)));
    }

    #[test]
    fn caret_stays_solid_during_composition_and_holds_after_it_ends() {
        let t0 = Instant::now();
        let mut blink = CaretBlink::new(t0);
        blink.set_composing(true, t0);
        for at in [0, 600, 1100, 4000] {
            assert!(
                blink.visible(t0 + ms(at)),
                "solid while composing at {at} ms"
            );
            assert_eq!(blink.next_change(t0 + ms(at)), None);
        }
        blink.set_composing(false, t0 + ms(4000));
        assert!(blink.visible(t0 + ms(4499)));
        assert!(!blink.visible(t0 + ms(4500)));
    }

    #[test]
    fn composition_does_not_override_an_unfocused_window() {
        let t0 = Instant::now();
        let mut blink = CaretBlink::new(t0);
        blink.set_composing(true, t0);
        blink.set_focused(false, t0);
        assert!(!blink.visible(t0 + ms(10)));
    }
}
