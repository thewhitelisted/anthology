use std::ops::Range;

use proptest::prelude::*;
use strata_text::{
    AppliedEdit, Edit, InvalidUtf8, LineEnding, Loaded, PositionError, RangeError,
    ReplaceRangesError, TextBuffer, TransactionError, strip_bom,
};

const BOM: &[u8] = b"\xEF\xBB\xBF";
const INVALID_SEQUENCES: &[&[u8]] = &[b"\xFF", b"\xC0\xAF", b"\xED\xA0\x80", b"\xE2\x82", b"\x80"];
const PIECES: &[&str] = &[
    "a", "b", "é", "è", "©", "👍", "👎", "e\u{301}", "\r", "\n", "\r\n", "\u{feff}",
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
struct Version {
    state: ModelState,
    id: u64,
}

#[derive(Debug, Clone)]
struct Model {
    current: Version,
    undo: Vec<Version>,
    redo: Vec<Version>,
    versions_created: u64,
    saved_id: u64,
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
            file_offset: skipped + error.utf8_error().valid_up_to(),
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

fn model_replace_ranges(state: &ModelState, edits: &[Edit]) -> Result<String, ReplaceRangesError> {
    let text = state.text.as_str();
    let mut previous_end = 0;
    for (index, edit) in edits.iter().enumerate() {
        model_check(text, &edit.range)
            .map_err(|reason| TransactionError::InvalidEdit { index, reason })?;
        if edit.range.start < previous_end {
            return Err(ReplaceRangesError::Overlapping {
                index,
                start: edit.range.start,
                previous_end,
            });
        }
        previous_end = edit.range.end;
    }
    let mut result = String::new();
    let mut copied_up_to = 0;
    for edit in edits {
        result.push_str(&text[copied_up_to..edit.range.start]);
        result.push_str(&edit.text);
        copied_up_to = edit.range.end;
    }
    result.push_str(&text[copied_up_to..]);
    if !state.bom && result.starts_with('\u{feff}') {
        return Err(ReplaceRangesError::Invalid(
            TransactionError::LeadingBomChar,
        ));
    }
    Ok(result)
}

impl Model {
    fn new(state: ModelState) -> Self {
        Model {
            current: Version { state, id: 0 },
            undo: Vec::new(),
            redo: Vec::new(),
            versions_created: 0,
            saved_id: 0,
        }
    }

    fn is_dirty(&self) -> bool {
        self.current.id != self.saved_id
    }

    fn edited(&self, edits: &[Edit]) -> Result<String, TransactionError> {
        let mut text = self.current.state.text.clone();
        for (index, edit) in edits.iter().enumerate() {
            model_check(&text, &edit.range)
                .map_err(|reason| TransactionError::InvalidEdit { index, reason })?;
            text.replace_range(edit.range.clone(), &edit.text);
        }
        if !self.current.state.bom && text.starts_with('\u{feff}') {
            return Err(TransactionError::LeadingBomChar);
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
            Operation::MarkSaved => {
                self.saved_id = self.current.id;
                Outcome::Stepped(true)
            }
            Operation::Step(step) => {
                let before = self.current.state.clone();
                let outcome = self.step(step);
                self.finish_unit(before);
                outcome
            }
            Operation::Group(steps) => {
                let before = self.current.state.clone();
                let outcomes = steps.iter().map(|step| self.step(step)).collect();
                self.finish_unit(before);
                Outcome::Group(outcomes)
            }
        }
    }

    fn finish_unit(&mut self, before: ModelState) {
        if before.bytes() == self.current.state.bytes() {
            self.current.state = before;
            return;
        }
        self.versions_created += 1;
        let previous = Version {
            state: before,
            id: self.current.id,
        };
        self.current.id = self.versions_created;
        self.undo.push(previous);
        self.redo.clear();
    }

    fn step(&mut self, step: &Step) -> Outcome {
        match step {
            Step::Apply(edits) => Outcome::Applied(self.edited(edits).map(|text| {
                self.current.state.text = text;
            })),
            Step::InsertNewline(at) => {
                let bytes = self.current.state.text.as_bytes();
                if *at > 0 && bytes.get(*at - 1) == Some(&b'\r') && bytes.get(*at) == Some(&b'\n') {
                    return Outcome::Applied(Err(TransactionError::InsideLineBreak {
                        offset: *at,
                    }));
                }
                let line_break = self.current.state.line_ending.as_str();
                Outcome::Applied(self.edited(&[Edit::new(*at..*at, line_break)]).map(|text| {
                    self.current.state.text = text;
                }))
            }
            Step::ReplaceRanges(edits) => Outcome::ReplacedRanges(
                model_replace_ranges(&self.current.state, edits).map(|text| {
                    self.current.state.text = text;
                }),
            ),
            Step::ReloadOwnBytes => self.step(&Step::Reload(self.current.state.bytes())),
            Step::ReloadOwnBytesWithBomToggled => {
                let mut toggled = self.current.state.clone();
                toggled.bom = !toggled.bom;
                self.step(&Step::Reload(toggled.bytes()))
            }
            Step::Reload(bytes) => Outcome::Reloaded(model_decode(bytes).map(|mut reloaded| {
                if reloaded.text == self.current.state.text {
                    reloaded.line_ending = self.current.state.line_ending;
                }
                self.current.state = reloaded;
            })),
        }
    }
}

#[derive(Debug, Clone)]
enum Step {
    Apply(Vec<Edit>),
    InsertNewline(usize),
    ReplaceRanges(Vec<Edit>),
    Reload(Vec<u8>),
    ReloadOwnBytes,
    ReloadOwnBytesWithBomToggled,
}

#[derive(Debug, Clone)]
enum Operation {
    Step(Step),
    Group(Vec<Step>),
    Undo,
    Redo,
    MarkSaved,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Applied(Result<(), TransactionError>),
    ReplacedRanges(Result<(), ReplaceRangesError>),
    Reloaded(Result<(), InvalidUtf8>),
    Stepped(bool),
    Group(Vec<Outcome>),
}

fn run_buffer_step(buffer: &mut strata_text::Group<'_>, step: &Step) -> Outcome {
    match step {
        Step::Apply(edits) => Outcome::Applied(buffer.apply(edits).map(drop)),
        Step::InsertNewline(at) => Outcome::Applied(buffer.insert_newline(*at).map(drop)),
        Step::ReplaceRanges(edits) => {
            Outcome::ReplacedRanges(buffer.replace_ranges(edits).map(drop))
        }
        Step::Reload(bytes) => Outcome::Reloaded(buffer.reload(bytes).map(drop)),
        Step::ReloadOwnBytes => {
            let own_bytes = buffer.to_bytes();
            Outcome::Reloaded(buffer.reload(&own_bytes).map(drop))
        }
        Step::ReloadOwnBytesWithBomToggled => {
            let own_bytes = buffer.to_bytes();
            let (bom_len, text_bytes) = strip_bom(&own_bytes);
            let toggled = if bom_len > 0 {
                text_bytes.to_vec()
            } else {
                [BOM, text_bytes].concat()
            };
            Outcome::Reloaded(buffer.reload(&toggled).map(drop))
        }
    }
}

fn run_buffer(buffer: &mut TextBuffer, operation: &Operation) -> Outcome {
    match operation {
        Operation::Undo => Outcome::Stepped(buffer.undo().is_some()),
        Operation::Redo => Outcome::Stepped(buffer.redo().is_some()),
        Operation::MarkSaved => {
            buffer.mark_saved();
            Outcome::Stepped(true)
        }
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

fn replace_ranges_strategy() -> impl Strategy<Value = Vec<Edit>> {
    (
        prop::collection::vec(edit_strategy(), 0..4),
        prop::bool::weighted(0.8),
    )
        .prop_map(|(mut edits, sorted)| {
            if sorted {
                edits.sort_by_key(|edit| (edit.range.start, edit.range.end));
            }
            edits
        })
}

fn step_strategy() -> impl Strategy<Value = Step> {
    prop_oneof![
        6 => prop::collection::vec(edit_strategy(), 0..4).prop_map(Step::Apply),
        1 => (0usize..40).prop_map(Step::InsertNewline),
        2 => replace_ranges_strategy().prop_map(Step::ReplaceRanges),
        1 => reload_bytes_strategy().prop_map(Step::Reload),
        1 => Just(Step::ReloadOwnBytes),
        1 => Just(Step::ReloadOwnBytesWithBomToggled),
    ]
}

fn operation_strategy() -> impl Strategy<Value = Operation> {
    prop_oneof![
        6 => step_strategy().prop_map(Operation::Step),
        1 => prop::collection::vec(step_strategy(), 0..4).prop_map(Operation::Group),
        3 => Just(Operation::Undo),
        2 => Just(Operation::Redo),
        1 => Just(Operation::MarkSaved),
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
    let state = &model.current.state;
    assert_eq!(buffer.to_bytes(), state.bytes());
    assert_eq!(buffer.text(), state.text);
    assert_eq!(buffer.bom_len(), if state.bom { 3 } else { 0 });
    assert_eq!(buffer.line_ending(), state.line_ending);
    assert_eq!(buffer.can_undo(), !model.undo.is_empty());
    assert_eq!(buffer.can_redo(), !model.redo.is_empty());
    assert_eq!(buffer.is_dirty(), model.is_dirty());
    assert!(state.bom || !state.text.starts_with('\u{feff}'));
    assert!(buffer.bom_len() > 0 || !buffer.text().starts_with('\u{feff}'));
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
    #[test]
    fn buffer_matches_string_reference_model(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 0..30),
    ) {
        let mut buffer = editable(initial.clone());
        let mut model = Model::new(model_decode(&initial).unwrap());
        assert_matches_model(&buffer, &model);
        let mut highest_revision = buffer.revision();
        let mut revision_of_version = std::collections::HashMap::from([(model.current.id, buffer.revision())]);
        for operation in &operations {
            let revision_before = buffer.revision();
            let created_before = model.versions_created;
            let actual = run_buffer(&mut buffer, operation);
            let expected = model.run(operation);
            prop_assert_eq!(actual, expected, "{:?}", operation);
            assert_matches_model(&buffer, &model);
            if model.versions_created > created_before {
                prop_assert!(buffer.revision() > highest_revision, "{:?}", operation);
                highest_revision = buffer.revision();
                revision_of_version.insert(model.current.id, buffer.revision());
            } else if !matches!(operation, Operation::Undo | Operation::Redo) {
                prop_assert_eq!(buffer.revision(), revision_before, "{:?}", operation);
            }
            prop_assert_eq!(revision_of_version.get(&model.current.id), Some(&buffer.revision()));
        }
    }

    #[test]
    fn undoing_everything_restores_the_original_bytes_and_clean_state(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 0..30),
    ) {
        let mut buffer = editable(initial.clone());
        let never_marked_saved = !operations.iter().any(|operation| matches!(operation, Operation::MarkSaved));
        for operation in &operations {
            run_buffer(&mut buffer, operation);
        }
        while buffer.undo().is_some() {}
        prop_assert_eq!(buffer.to_bytes(), initial);
        if never_marked_saved {
            prop_assert!(!buffer.is_dirty());
        }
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
        let snapshot = |buffer: &TextBuffer| (
            buffer.to_bytes(),
            buffer.line_ending(),
            buffer.can_undo(),
            buffer.revision(),
            buffer.is_dirty(),
        );
        let before = snapshot(&buffer);
        if buffer.undo().is_some() {
            buffer.redo().unwrap();
        }
        prop_assert_eq!(snapshot(&buffer), before);
    }

    #[test]
    fn load_then_serialize_is_identity_or_reports_first_invalid_byte(
        bytes in prop_oneof![
            file_strategy(),
            any::<String>().prop_map(String::into_bytes),
            prop::collection::vec(any::<u8>(), 0..64),
        ],
    ) {
        let (bom_len, text_bytes) = strip_bom(&bytes);
        prop_assert_eq!(&bytes[bom_len..], text_bytes);
        match TextBuffer::load(bytes.clone()) {
            Loaded::Editable(buffer) => {
                prop_assert_eq!(buffer.to_bytes(), bytes.clone());
                prop_assert_eq!(buffer.bom_len(), bom_len);
                prop_assert_eq!(buffer.text().into_bytes(), text_bytes.to_vec());
                prop_assert!(!buffer.is_dirty());
            }
            Loaded::ReadOnly(read_only) => {
                prop_assert_eq!(read_only.bytes(), &bytes[..]);
                prop_assert_eq!(read_only.bom_len(), bom_len);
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
        let previous = (buffer.to_bytes(), buffer.line_ending(), buffer.revision());
        match buffer.reload(&reloaded) {
            Ok(_) => {
                prop_assert_eq!(buffer.to_bytes(), reloaded.clone());
                if reloaded != previous.0 {
                    buffer.mark_saved();
                    buffer.undo().unwrap();
                    prop_assert!(buffer.is_dirty());
                }
            }
            Err(error) => {
                prop_assert_eq!(error, model_decode(&reloaded).unwrap_err());
            }
        }
        prop_assert_eq!((buffer.to_bytes(), buffer.line_ending(), buffer.revision()), previous);
    }

    #[test]
    fn reloading_own_bytes_is_a_no_op(
        initial in file_strategy(),
        operations in prop::collection::vec(operation_strategy(), 0..20),
    ) {
        let mut buffer = editable(initial);
        for operation in &operations {
            run_buffer(&mut buffer, operation);
        }
        let before = (buffer.revision(), buffer.is_dirty(), buffer.can_redo(), buffer.line_ending());
        let own_bytes = buffer.to_bytes();
        prop_assert_eq!(buffer.reload(&own_bytes), Ok(vec![]));
        prop_assert_eq!((buffer.revision(), buffer.is_dirty(), buffer.can_redo(), buffer.line_ending()), before);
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
    fn replace_ranges_reports_back_to_front_edits_in_pre_edit_coordinates(
        initial in text_strategy(12),
        edits in replace_ranges_strategy(),
    ) {
        let mut buffer = editable(with_bom(&initial));
        if let Ok(applied) = buffer.replace_ranges(&edits) {
            let expected: Vec<AppliedEdit> = edits
                .iter()
                .rev()
                .map(|edit| AppliedEdit {
                    replaced: edit.range.clone(),
                    inserted: edit.range.start..edit.range.start + edit.text.len(),
                })
                .collect();
            prop_assert_eq!(applied, expected);
            prop_assert_eq!(buffer.can_undo(), buffer.text() != initial);
        }
    }

    #[test]
    fn position_queries_match_naive_line_scan(text in text_strategy(16)) {
        let buffer = editable(with_bom(&text));
        let line_starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(index, _)| index + 1))
            .collect();
        prop_assert_eq!(buffer.line_count(), line_starts.len());
        let mut content_lengths = Vec::new();
        for (line, &start) in line_starts.iter().enumerate() {
            let end = line_starts.get(line + 1).copied().unwrap_or(text.len());
            prop_assert_eq!(buffer.line_range(line), Ok(start..end));
            let content = text[start..end]
                .strip_suffix('\n')
                .map(|rest| rest.strip_suffix('\r').unwrap_or(rest))
                .unwrap_or(&text[start..end]);
            prop_assert_eq!(buffer.line_content_range(line), Ok(start..start + content.len()));
            content_lengths.push(content.len());
        }
        for offset in 0..=text.len() + 2 {
            prop_assert_eq!(buffer.is_char_boundary(offset), text.is_char_boundary(offset));
            if text.is_char_boundary(offset) {
                let inside_crlf = text[..offset].ends_with('\r') && text[offset..].starts_with('\n');
                if inside_crlf {
                    prop_assert_eq!(buffer.line_column(offset), Err(PositionError::InsideLineBreak { offset }));
                } else {
                    let line = line_starts.iter().rposition(|&start| start <= offset).unwrap();
                    let column = offset - line_starts[line];
                    prop_assert_eq!(buffer.line_column(offset), Ok((line, column)));
                    prop_assert_eq!(buffer.offset(line, column), Ok(offset));
                }
            }
        }
        for (line, &content_len) in content_lengths.iter().enumerate() {
            prop_assert_eq!(
                buffer.offset(line, content_len + 1),
                Err(PositionError::ColumnOutOfBounds { line, column: content_len + 1, max: content_len })
            );
        }
    }
}
