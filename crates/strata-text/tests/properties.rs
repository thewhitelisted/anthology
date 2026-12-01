use std::ops::Range;

use proptest::prelude::*;
use strata_text::{
    AppliedEdit, Edit, InvalidUtf8, LineEnding, Loaded, RangeError, TextBuffer, TransactionError,
};

const BOM: &[u8] = b"\xEF\xBB\xBF";
const INVALID_SEQUENCES: &[&[u8]] = &[b"\xFF", b"\xC0\xAF", b"\xED\xA0\x80", b"\xE2\x82", b"\x80"];
const PIECES: &[&str] = &[
    "a", "b", "é", "👍", "e\u{301}", "\r", "\n", "\r\n", "\u{feff}",
];

#[derive(Debug, Clone, PartialEq, Eq)]
struct ModelState {
    bom: bool,
    line_ending: LineEnding,
    text: String,
}

impl ModelState {
    fn bytes(&self) -> Vec<u8> {
        let prefix: &[u8] = if self.bom { BOM } else { b"" };
        [prefix, self.text.as_bytes()].concat()
    }
}

#[derive(Debug, Clone)]
struct Model {
    current: ModelState,
    undo: Vec<ModelState>,
    redo: Vec<ModelState>,
}

fn model_line_ending(text: &str) -> LineEnding {
    let lines: Vec<&str> = text.split('\n').collect();
    if lines.len() > 1 && lines[0].ends_with('\r') {
        LineEnding::CrLf
    } else {
        LineEnding::Lf
    }
}

fn model_decode(bytes: &[u8]) -> Result<ModelState, InvalidUtf8> {
    let bom = bytes.len() >= 3 && bytes[..3] == *BOM;
    let skipped = if bom { 3 } else { 0 };
    match String::from_utf8(bytes[skipped..].to_vec()) {
        Ok(text) => Ok(ModelState {
            bom,
            line_ending: model_line_ending(&text),
            text,
        }),
        Err(error) => Err(InvalidUtf8 {
            offset: skipped + error.utf8_error().valid_up_to(),
        }),
    }
}

fn model_check(text: &str, range: &Range<usize>) -> Result<(), RangeError> {
    if range.start > range.end {
        Err(RangeError::Reversed {
            start: range.start,
            end: range.end,
        })
    } else if range.end > text.len() {
        Err(RangeError::OutOfBounds {
            offset: range.end,
            len: text.len(),
        })
    } else if !text.is_char_boundary(range.start) {
        Err(RangeError::NotCharBoundary {
            offset: range.start,
        })
    } else if !text.is_char_boundary(range.end) {
        Err(RangeError::NotCharBoundary { offset: range.end })
    } else {
        Ok(())
    }
}

impl Model {
    fn new(state: ModelState) -> Self {
        Model {
            current: state,
            undo: Vec::new(),
            redo: Vec::new(),
        }
    }

    fn edited(&self, edits: &[Edit]) -> Result<String, TransactionError> {
        let mut text = self.current.text.clone();
        for (index, edit) in edits.iter().enumerate() {
            model_check(&text, &edit.range).map_err(|reason| TransactionError { index, reason })?;
            text.replace_range(edit.range.clone(), &edit.text);
        }
        Ok(text)
    }

    fn run(&mut self, operation: &Operation) -> Outcome {
        match operation {
            Operation::Undo => match self.undo.pop() {
                Some(previous) => {
                    self.redo
                        .push(std::mem::replace(&mut self.current, previous));
                    Outcome::Stepped(true)
                }
                None => Outcome::Stepped(false),
            },
            Operation::Redo => match self.redo.pop() {
                Some(next) => {
                    self.undo.push(std::mem::replace(&mut self.current, next));
                    Outcome::Stepped(true)
                }
                None => Outcome::Stepped(false),
            },
            Operation::Step(step) => {
                let before = self.current.clone();
                let (outcome, edited) = self.step(step);
                self.record_unit(before, edited);
                outcome
            }
            Operation::Group(steps) => {
                let before = self.current.clone();
                let mut edited = false;
                let outcomes = steps
                    .iter()
                    .map(|step| {
                        let (outcome, step_edited) = self.step(step);
                        edited |= step_edited;
                        outcome
                    })
                    .collect();
                self.record_unit(before, edited);
                Outcome::Group(outcomes)
            }
        }
    }

    fn record_unit(&mut self, before: ModelState, edited: bool) {
        let format_changed =
            before.bom != self.current.bom || before.line_ending != self.current.line_ending;
        if edited || format_changed {
            self.undo.push(before);
            self.redo.clear();
        }
    }

    fn step(&mut self, step: &Step) -> (Outcome, bool) {
        match step {
            Step::Apply(edits) => match self.edited(edits) {
                Ok(text) => {
                    self.current.text = text;
                    (Outcome::Applied(Ok(())), !edits.is_empty())
                }
                Err(error) => (Outcome::Applied(Err(error)), false),
            },
            Step::InsertNewline(at) => {
                let line_break = self.current.line_ending.as_str();
                match self.edited(&[Edit::new(*at..*at, line_break)]) {
                    Ok(text) => {
                        self.current.text = text;
                        (Outcome::Applied(Ok(())), true)
                    }
                    Err(error) => (Outcome::Applied(Err(error)), false),
                }
            }
            Step::Reload(bytes) => match model_decode(bytes) {
                Ok(state) => {
                    let text_changed = state.text != self.current.text;
                    self.current = state;
                    (Outcome::Reloaded(Ok(())), text_changed)
                }
                Err(error) => (Outcome::Reloaded(Err(error)), false),
            },
        }
    }
}

#[derive(Debug, Clone)]
enum Step {
    Apply(Vec<Edit>),
    InsertNewline(usize),
    Reload(Vec<u8>),
}

#[derive(Debug, Clone)]
enum Operation {
    Step(Step),
    Group(Vec<Step>),
    Undo,
    Redo,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Applied(Result<(), TransactionError>),
    Reloaded(Result<(), InvalidUtf8>),
    Stepped(bool),
    Group(Vec<Outcome>),
}

fn run_buffer_step(buffer: &mut strata_text::Group<'_>, step: &Step) -> Outcome {
    match step {
        Step::Apply(edits) => Outcome::Applied(buffer.apply(edits).map(drop)),
        Step::InsertNewline(at) => Outcome::Applied(buffer.insert_newline(*at).map(drop)),
        Step::Reload(bytes) => Outcome::Reloaded(buffer.reload(bytes).map(drop)),
    }
}

fn run_buffer(buffer: &mut TextBuffer, operation: &Operation) -> Outcome {
    match operation {
        Operation::Undo => Outcome::Stepped(buffer.undo().is_some()),
        Operation::Redo => Outcome::Stepped(buffer.redo().is_some()),
        Operation::Step(step) => buffer.group(|group| run_buffer_step(group, step)),
        Operation::Group(steps) => buffer.group(|group| {
            Outcome::Group(
                steps
                    .iter()
                    .map(|step| run_buffer_step(group, step))
                    .collect(),
            )
        }),
    }
}

fn text_strategy(max_pieces: usize) -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(PIECES), 0..=max_pieces)
        .prop_map(|pieces| pieces.concat())
}

fn file_strategy() -> impl Strategy<Value = Vec<u8>> {
    (any::<bool>(), text_strategy(12)).prop_map(|(bom, text)| {
        let prefix: &[u8] = if bom { BOM } else { b"" };
        [prefix, text.as_bytes()].concat()
    })
}

fn reload_bytes_strategy() -> impl Strategy<Value = Vec<u8>> {
    prop_oneof![
        4 => file_strategy(),
        1 => (file_strategy(), any::<prop::sample::Index>(), prop::sample::select(INVALID_SEQUENCES))
            .prop_map(|(mut bytes, at, invalid)| {
                let at = at.index(bytes.len() + 1);
                bytes.splice(at..at, invalid.iter().copied());
                bytes
            }),
    ]
}

fn edit_strategy() -> impl Strategy<Value = Edit> {
    (
        0usize..40,
        0usize..8,
        prop::bool::weighted(0.05),
        text_strategy(3),
    )
        .prop_map(|(start, width, reversed, text)| {
            let range = if reversed && width > 0 {
                Range {
                    start: start + width,
                    end: start,
                }
            } else {
                start..start + width
            };
            Edit::new(range, text)
        })
}

fn step_strategy() -> impl Strategy<Value = Step> {
    prop_oneof![
        6 => prop::collection::vec(edit_strategy(), 0..4).prop_map(Step::Apply),
        1 => (0usize..40).prop_map(Step::InsertNewline),
        1 => reload_bytes_strategy().prop_map(Step::Reload),
    ]
}

fn operation_strategy() -> impl Strategy<Value = Operation> {
    prop_oneof![
        6 => step_strategy().prop_map(Operation::Step),
        1 => prop::collection::vec(step_strategy(), 0..4).prop_map(Operation::Group),
        3 => Just(Operation::Undo),
        2 => Just(Operation::Redo),
    ]
}

fn editable(bytes: Vec<u8>) -> TextBuffer {
    match TextBuffer::load(bytes) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("strategy produced invalid UTF-8: {read_only:?}"),
    }
}

fn with_bom(text: &str) -> Vec<u8> {
    [BOM, text.as_bytes()].concat()
}

fn assert_matches_model(buffer: &TextBuffer, model: &Model) {
    assert_eq!(buffer.to_bytes(), model.current.bytes());
    assert_eq!(buffer.text(), model.current.text);
    assert_eq!(buffer.has_bom(), model.current.bom);
    assert_eq!(buffer.line_ending(), model.current.line_ending);
    assert_eq!(buffer.can_undo(), !model.undo.is_empty());
    assert_eq!(buffer.can_redo(), !model.redo.is_empty());
}

fn model_common_prefix(old: &str, new: &str) -> usize {
    old.chars()
        .zip(new.chars())
        .take_while(|(a, b)| a == b)
        .map(|(a, _)| a.len_utf8())
        .sum()
}

fn model_common_suffix(old: &str, new: &str, prefix: usize) -> usize {
    let limit = old.len().min(new.len()) - prefix;
    let mut suffix = 0;
    for (a, b) in old.chars().rev().zip(new.chars().rev()) {
        if a != b || suffix + a.len_utf8() > limit {
            break;
        }
        suffix += a.len_utf8();
    }
    suffix
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn buffer_matches_string_reference_model(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 0..30),
    ) {
        let mut buffer = editable(initial.clone());
        let mut model = Model::new(model_decode(&initial).unwrap());
        assert_matches_model(&buffer, &model);
        for operation in &operations {
            let actual = run_buffer(&mut buffer, operation);
            let expected = model.run(operation);
            prop_assert_eq!(actual, expected, "{:?}", operation);
            assert_matches_model(&buffer, &model);
        }
    }

    #[test]
    fn undoing_everything_restores_the_original_bytes(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 0..30),
    ) {
        let mut buffer = editable(initial.clone());
        for operation in &operations {
            run_buffer(&mut buffer, operation);
        }
        while buffer.undo().is_some() {}
        prop_assert_eq!(buffer.to_bytes(), initial);
    }

    #[test]
    fn undo_then_redo_restores_the_state_before_undo(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 1..30),
    ) {
        let mut buffer = editable(initial);
        for operation in &operations {
            run_buffer(&mut buffer, operation);
        }
        let before = (buffer.to_bytes(), buffer.line_ending(), buffer.can_undo());
        if buffer.undo().is_some() {
            buffer.redo().unwrap();
        }
        prop_assert_eq!((buffer.to_bytes(), buffer.line_ending(), buffer.can_undo()), before);
    }

    #[test]
    fn load_then_serialize_is_identity_or_reports_first_invalid_byte(
        bytes in prop_oneof![
            file_strategy(),
            any::<String>().prop_map(String::into_bytes),
            prop::collection::vec(any::<u8>(), 0..64),
        ],
    ) {
        match TextBuffer::load(bytes.clone()) {
            Loaded::Editable(buffer) => prop_assert_eq!(buffer.to_bytes(), bytes),
            Loaded::ReadOnly(read_only) => {
                prop_assert_eq!(read_only.bytes(), &bytes[..]);
                prop_assert_eq!(read_only.error(), model_decode(&bytes).unwrap_err());
            }
        }
    }

    #[test]
    fn reload_then_undo_restores_previous_bytes(
        initial in file_strategy(),
        edits in prop::collection::vec(edit_strategy(), 0..4),
        reloaded in reload_bytes_strategy(),
    ) {
        let mut buffer = editable(initial);
        let _ = buffer.apply(&edits);
        let previous = (buffer.to_bytes(), buffer.line_ending());
        match buffer.reload(&reloaded) {
            Ok(_) => {
                prop_assert_eq!(buffer.to_bytes(), reloaded);
                if buffer.to_bytes() != previous.0 {
                    buffer.undo().unwrap();
                }
            }
            Err(error) => {
                prop_assert_eq!(error, model_decode(&reloaded).unwrap_err());
            }
        }
        prop_assert_eq!((buffer.to_bytes(), buffer.line_ending()), previous);
    }

    #[test]
    fn reload_reports_exactly_the_changed_middle(
        old in text_strategy(12),
        new in text_strategy(12),
    ) {
        let mut buffer = editable(with_bom(&old));
        let applied = buffer.reload(&with_bom(&new)).unwrap();
        if old == new {
            prop_assert!(applied.is_empty());
        } else {
            let prefix = model_common_prefix(&old, &new);
            let suffix = model_common_suffix(&old, &new, prefix);
            prop_assert_eq!(applied, vec![AppliedEdit {
                replaced: prefix..old.len() - suffix,
                inserted: prefix..new.len() - suffix,
            }]);
        }
    }

    #[test]
    fn single_edit_reports_replaced_and_inserted_ranges(
        initial in text_strategy(12),
        edit in edit_strategy(),
    ) {
        let mut buffer = editable(with_bom(&initial));
        if let Ok(applied) = buffer.apply(std::slice::from_ref(&edit)) {
            let inserted = edit.range.start..edit.range.start + edit.text.len();
            prop_assert_eq!(buffer.slice(inserted.clone()), Ok(edit.text.clone()));
            prop_assert_eq!(applied, vec![AppliedEdit { replaced: edit.range, inserted }]);
        }
    }

    #[test]
    fn position_queries_match_naive_line_scan(text in text_strategy(16)) {
        let buffer = editable(with_bom(&text));
        let line_starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(index, _)| index + 1))
            .collect();
        prop_assert_eq!(buffer.line_count(), line_starts.len());
        for (line, &start) in line_starts.iter().enumerate() {
            let end = line_starts.get(line + 1).copied().unwrap_or(text.len());
            prop_assert_eq!(buffer.line_range(line), Ok(start..end));
            let content = text[start..end]
                .strip_suffix('\n')
                .map(|rest| rest.strip_suffix('\r').unwrap_or(rest))
                .unwrap_or(&text[start..end]);
            prop_assert_eq!(buffer.line_content_range(line), Ok(start..start + content.len()));
        }
        for offset in 0..=text.len() + 2 {
            prop_assert_eq!(buffer.is_char_boundary(offset), text.is_char_boundary(offset));
            if text.is_char_boundary(offset) {
                let line = line_starts.iter().rposition(|&start| start <= offset).unwrap();
                let column = offset - line_starts[line];
                prop_assert_eq!(buffer.line_column(offset), Ok((line, column)));
                prop_assert_eq!(buffer.offset(line, column), Ok(offset));
            }
        }
    }
}
