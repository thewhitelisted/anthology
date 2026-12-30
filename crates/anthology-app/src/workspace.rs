#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pane<T> {
    tabs: Vec<T>,
    active: usize,
}

impl<T> Pane<T> {
    fn empty() -> Self {
        Self {
            tabs: Vec::new(),
            active: 0,
        }
    }

    fn with(tab: T) -> Self {
        Self {
            tabs: vec![tab],
            active: 0,
        }
    }

    pub fn tabs(&self) -> &[T] {
        &self.tabs
    }

    pub fn active_index(&self) -> Option<usize> {
        (!self.tabs.is_empty()).then_some(self.active)
    }

    pub fn active_tab(&self) -> Option<&T> {
        self.tabs.get(self.active)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TabState {
    Clean,
    Unsaved,
    Conflicted,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Closing {
    Tab { pane: usize, index: usize },
    KeepUnsaved { pane: usize, index: usize },
    KeepConflicted { pane: usize, index: usize },
    Window,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Workspace<T> {
    panes: Vec<Pane<T>>,
    focused: usize,
}

impl<T> Default for Workspace<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Workspace<T> {
    pub fn new() -> Self {
        Self {
            panes: vec![Pane::empty()],
            focused: 0,
        }
    }

    pub fn panes(&self) -> &[Pane<T>] {
        &self.panes
    }

    pub fn focused_pane(&self) -> usize {
        self.focused
    }

    pub fn focused_tab(&self) -> Option<&T> {
        self.panes[self.focused].active_tab()
    }

    pub fn open_tab(&mut self, tab: T) {
        let pane = &mut self.panes[self.focused];
        let at = if pane.tabs.is_empty() {
            0
        } else {
            pane.active + 1
        };
        pane.tabs.insert(at, tab);
        pane.active = at;
    }

    pub fn split_right(&mut self, duplicate: impl FnOnce(&T) -> T) -> bool {
        let Some(tab) = self.focused_tab() else {
            return false;
        };
        let copy = duplicate(tab);
        self.panes.insert(self.focused + 1, Pane::with(copy));
        self.focused += 1;
        true
    }

    pub fn focus_pane(&mut self, pane: usize) -> bool {
        if pane >= self.panes.len() {
            return false;
        }
        self.focused = pane;
        true
    }

    pub fn replace_panes(&mut self, panes: Vec<(Vec<T>, usize)>, focused: usize) {
        if panes.is_empty() {
            self.panes = vec![Pane::empty()];
            self.focused = 0;
            return;
        }
        self.panes = panes
            .into_iter()
            .map(|(tabs, active)| {
                let clamped = if tabs.is_empty() {
                    0
                } else {
                    active.min(tabs.len() - 1)
                };
                Pane {
                    tabs,
                    active: clamped,
                }
            })
            .collect();
        self.focused = focused.min(self.panes.len() - 1);
    }

    pub fn activate_tab(&mut self, pane: usize, index: usize) -> bool {
        let Some(target) = self.panes.get_mut(pane) else {
            return false;
        };
        if index >= target.tabs.len() {
            return false;
        }
        target.active = index;
        self.focused = pane;
        true
    }

    pub fn activate_tab_in_focused(&mut self, index: usize) -> bool {
        self.activate_tab(self.focused, index)
    }

    pub fn next_tab(&mut self) -> bool {
        let pane = &mut self.panes[self.focused];
        if pane.tabs.len() <= 1 {
            return false;
        }
        pane.active = (pane.active + 1) % pane.tabs.len();
        true
    }

    pub fn prev_tab(&mut self) -> bool {
        let pane = &mut self.panes[self.focused];
        if pane.tabs.len() <= 1 {
            return false;
        }
        pane.active = if pane.active == 0 {
            pane.tabs.len() - 1
        } else {
            pane.active - 1
        };
        true
    }

    pub fn move_tab(&mut self, pane: usize, from: usize, to: usize) -> bool {
        let Some(target) = self.panes.get_mut(pane) else {
            return false;
        };
        if from >= target.tabs.len() || to >= target.tabs.len() || from == to {
            return false;
        }
        let tab = target.tabs.remove(from);
        target.tabs.insert(to, tab);
        if target.active == from {
            target.active = to;
        } else if from < target.active && target.active <= to {
            target.active -= 1;
        } else if to <= target.active && target.active < from {
            target.active += 1;
        }
        true
    }

    pub fn close_tab(&mut self, pane: usize, index: usize) -> Option<T> {
        let target = self.panes.get_mut(pane)?;
        if index >= target.tabs.len() {
            return None;
        }
        let closed = target.tabs.remove(index);
        if index < target.active || target.active >= target.tabs.len() {
            target.active = target.active.saturating_sub(1);
        }
        if target.tabs.is_empty() && self.panes.len() > 1 {
            self.panes.remove(pane);
            if pane < self.focused || self.focused >= self.panes.len() {
                self.focused = self.focused.saturating_sub(1);
            }
        }
        Some(closed)
    }

    pub fn position_of(&self, matches: impl Fn(&T) -> bool) -> Option<(usize, usize)> {
        self.panes
            .iter()
            .enumerate()
            .find_map(|(p, pane)| pane.tabs.iter().position(&matches).map(|index| (p, index)))
    }

    pub fn closing_tab(
        &self,
        pane: usize,
        index: usize,
        state: impl Fn(&T) -> TabState,
        same_note: impl Fn(&T, &T) -> bool,
    ) -> Option<Closing> {
        let tab = self.panes.get(pane)?.tabs.get(index)?;
        match state(tab) {
            TabState::Clean => return Some(Closing::Tab { pane, index }),
            TabState::Conflicted => return Some(Closing::KeepConflicted { pane, index }),
            TabState::Unsaved => {}
        }
        let held_elsewhere = self.panes.iter().enumerate().any(|(p, other_pane)| {
            other_pane
                .tabs
                .iter()
                .enumerate()
                .any(|(i, other)| (p, i) != (pane, index) && same_note(tab, other))
        });
        Some(if held_elsewhere {
            Closing::Tab { pane, index }
        } else {
            Closing::KeepUnsaved { pane, index }
        })
    }

    pub fn closing_focused(
        &self,
        state: impl Fn(&T) -> TabState,
        same_note: impl Fn(&T, &T) -> bool,
    ) -> Closing {
        let pane = self.focused;
        match self.panes[pane].active_index() {
            Some(index) => self
                .closing_tab(pane, index, state, same_note)
                .expect("the active index of a pane with tabs names one of its tabs"),
            None => Closing::Window,
        }
    }

    pub fn closing_window(&self, state: impl Fn(&T) -> TabState) -> Closing {
        let others = (0..self.panes.len()).filter(|pane| *pane != self.focused);
        std::iter::once(self.focused)
            .chain(others)
            .flat_map(|pane| (0..self.panes[pane].tabs.len()).map(move |index| (pane, index)))
            .map(|(pane, index)| {
                self.closing_tab(pane, index, &state, |_, _| false)
                    .expect("every pane and index enumerated here names a tab")
            })
            .find(|closing| !matches!(closing, Closing::Tab { .. }))
            .unwrap_or(Closing::Window)
    }
}
