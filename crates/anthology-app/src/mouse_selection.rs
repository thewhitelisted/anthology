use std::ops::Range;

use anthology_layout::{BoxKind, InlineRun, Layout, RunKind, VisualLineLayout};
use anthology_text::{Content, SelectUnit, Selection, SelectionKind, VisualKind};
use anthology_vim::Mode;

use crate::command_registry::TaskCommand;
use crate::editor_state::{EditStamp, EditorState, snap_grapheme_back};
use crate::emphasis_word::emphasis_word_at;
use crate::vim_host::VimHost;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Press {
    pub x: f32,
    pub y: f32,
    pub click_count: usize,
    pub shift: bool,
    pub alt: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PressOutcome {
    Task { command: TaskCommand, offset: usize },
    Selected,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Target {
    Grapheme(usize),
    Token(Range<usize>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Gesture {
    unit: SelectUnit,
    origin: Range<usize>,
    selection: Selection,
    stamp: Option<EditStamp>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MouseSelection {
    first: Option<(Target, Option<EditStamp>)>,
    gesture: Option<Gesture>,
}

impl MouseSelection {
    pub fn unit(&self) -> Option<SelectUnit> {
        self.gesture.as_ref().map(|gesture| gesture.unit)
    }

    pub fn press(
        &mut self,
        press: Press,
        state: &mut EditorState,
        vim: &mut VimHost,
        layout: &Layout,
    ) -> PressOutcome {
        if !press.shift
            && let Some(checkbox) = state.checkbox_range_at_point(layout, press.x, press.y)
        {
            self.first = None;
            self.gesture = None;
            vim.leave_visual(state.selection().head, state);
            let command = if press.alt {
                TaskCommand::Cancel
            } else {
                TaskCommand::Toggle
            };
            return PressOutcome::Task {
                command,
                offset: checkbox.start,
            };
        }
        let unit = match press.click_count {
            0 | 1 => None,
            2 => Some(SelectUnit::Word),
            _ => Some(SelectUnit::Line),
        };
        if press.shift {
            self.shift_press(press, unit, state, vim, layout);
            return PressOutcome::Selected;
        }
        let Some(unit) = unit else {
            self.first = Some((
                target_at(state, layout, press.x, press.y),
                state.edit_stamp(),
            ));
            self.gesture = None;
            let at = state.hit_test_point(layout, press.x, press.y);
            if !vim.leave_visual(at, state) {
                state.set_caret(at);
            }
            return PressOutcome::Selected;
        };
        let target = match &self.first {
            Some((target, stamp)) if *stamp == state.edit_stamp() => target.clone(),
            _ => target_at(state, layout, press.x, press.y),
        };
        let Some(origin) = unit_range(state, &target, unit) else {
            return PressOutcome::Selected;
        };
        let kind = match unit {
            SelectUnit::Word => VisualKind::Char,
            SelectUnit::Line => VisualKind::Line,
        };
        let enters_visual = vim.is_enabled()
            && matches!(
                vim.mode(),
                Mode::Normal | Mode::Visual(_) | Mode::OperatorPending
            );
        if enters_visual {
            vim.enter_visual(kind, state);
        }
        let selection = Selection {
            anchor: origin.start,
            head: origin.end,
            kind: SelectionKind::Exclusive,
        };
        self.gesture = Some(Gesture {
            unit,
            origin,
            selection,
            stamp: state.edit_stamp(),
        });
        self.apply(selection, state, vim);
        PressOutcome::Selected
    }

    pub fn drag(
        &mut self,
        x: f32,
        y: f32,
        state: &mut EditorState,
        vim: &VimHost,
        layout: &Layout,
    ) -> bool {
        if !self.gesture_is_current(state) {
            self.gesture = None;
            return false;
        }
        self.extend_gesture(x, y, state, vim, layout);
        true
    }

    fn shift_press(
        &mut self,
        press: Press,
        unit: Option<SelectUnit>,
        state: &mut EditorState,
        vim: &VimHost,
        layout: &Layout,
    ) {
        self.first = None;
        if !self.gesture_is_current(state) {
            self.gesture = None;
            let Some(unit) = unit else {
                let at = state.hit_test_point(layout, press.x, press.y);
                match vim.mode() {
                    Mode::Visual(kind) if vim.is_enabled() => state.set_vim_selection(Selection {
                        anchor: state.selection().anchor,
                        head: at,
                        kind: SelectionKind::Visual(kind),
                    }),
                    _ => state.extend_selection_to(at),
                }
                return;
            };
            let anchor = state.selection().anchor;
            self.gesture = Some(Gesture {
                unit,
                origin: anchor..anchor,
                selection: state.selection(),
                stamp: state.edit_stamp(),
            });
        }
        self.extend_gesture(press.x, press.y, state, vim, layout);
    }

    fn gesture_is_current(&self, state: &EditorState) -> bool {
        self.gesture.as_ref().is_some_and(|gesture| {
            gesture.stamp == state.edit_stamp() && gesture.selection == state.selection()
        })
    }

    fn extend_gesture(
        &mut self,
        x: f32,
        y: f32,
        state: &mut EditorState,
        vim: &VimHost,
        layout: &Layout,
    ) {
        let Some(gesture) = self.gesture.as_ref() else {
            return;
        };
        let target = target_at(state, layout, x, y);
        let Some(reach) = unit_range(state, &target, gesture.unit) else {
            return;
        };
        let spanned = Selection::spanning_units(gesture.origin.clone(), reach);
        self.apply(spanned, state, vim);
    }

    fn apply(&mut self, spanned: Selection, state: &mut EditorState, vim: &VimHost) {
        let visual = match vim.mode() {
            Mode::Visual(kind) if vim.is_enabled() => Some(kind),
            _ => None,
        };
        match (visual, state.content()) {
            (Some(kind), Some(content)) => {
                let selection = visual_selection(content, spanned, kind);
                state.set_vim_selection(selection);
            }
            _ => state.set_selection(spanned.anchor, spanned.head),
        }
        if let Some(gesture) = self.gesture.as_mut() {
            gesture.selection = state.selection();
        }
    }
}

fn visual_selection(content: &Content, spanned: Selection, kind: VisualKind) -> Selection {
    let before = |at: usize| {
        content
            .prev_grapheme_boundary(at)
            .ok()
            .flatten()
            .expect("the far end of a non-empty span is a boundary after offset 0")
    };
    let (anchor, head) = match spanned.head.cmp(&spanned.anchor) {
        std::cmp::Ordering::Greater => (spanned.anchor, before(spanned.head)),
        std::cmp::Ordering::Less => (before(spanned.anchor), spanned.head),
        std::cmp::Ordering::Equal => (spanned.anchor, spanned.head),
    };
    Selection {
        anchor,
        head,
        kind: SelectionKind::Visual(kind),
    }
}

fn unit_range(state: &EditorState, target: &Target, unit: SelectUnit) -> Option<Range<usize>> {
    let content = state.content()?;
    let at = match (target, unit) {
        (Target::Token(token), SelectUnit::Word) => return Some(token.clone()),
        (Target::Token(token), SelectUnit::Line) => token.start,
        (Target::Grapheme(at), _) => *at,
    };
    let at = snap_grapheme_back(content, at);
    let range = match unit {
        SelectUnit::Word => emphasis_word_at(content, state.document(), at),
        SelectUnit::Line => content.unit_at(at, unit),
    };
    Some(range.expect("an offset snapped back onto a grapheme boundary is always accepted"))
}

fn target_at(state: &EditorState, layout: &Layout, x: f32, y: f32) -> Target {
    let line = layout.line_at_y(y);
    let nearest = line
        .runs
        .iter()
        .filter(|run| {
            run.width > 0.0
                && !matches!(
                    run.kind,
                    RunKind::Hidden | RunKind::InlineBox(BoxKind::Checkbox { .. })
                )
        })
        .min_by(|a, b| distance(a, x).total_cmp(&distance(b, x)));
    match nearest.map(|run| (run, &run.kind)) {
        Some((run, RunKind::InlineBox(BoxKind::TaskPill { .. }))) => {
            Target::Token(run.range.clone())
        }
        Some((run, RunKind::Text(_))) => Target::Grapheme(grapheme_in_run(line, run, x)),
        _ => Target::Grapheme(state.hit_test_point(layout, x, y)),
    }
}

fn distance(run: &InlineRun, x: f32) -> f32 {
    if x < run.x {
        run.x - x
    } else if x > run.x + run.width {
        x - run.x - run.width
    } else {
        0.0
    }
}

fn grapheme_in_run(line: &VisualLineLayout, run: &InlineRun, x: f32) -> usize {
    line.stops
        .iter()
        .rev()
        .find(|stop| run.range.contains(&stop.offset) && stop.x <= x)
        .map_or(run.range.start, |stop| stop.offset)
}
