use std::ops::Range;

use anthology_text::{
    AppliedEdit, Edit, InvalidUtf8, LineEnding, Loaded, PositionError, RangeError,
    ReplaceRangesError, SessionError, TextBuffer, TransactionError, strip_bom,
};
use proptest::prelude::*;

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
    session: Option<Version>,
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
            session: None,
        }
    }

    fn is_dirty(&self) -> bool {
        self.current.id != self.saved_id
    }

    fn session_changed(&self) -> bool {
        self.session
            .as_ref()
            .is_some_and(|opened| opened.id != self.current.id)
    }

    fn can_undo(&self) -> bool {
        !self.undo.is_empty() || self.session_changed()
    }

    fn can_redo(&self) -> bool {
        !self.redo.is_empty() && !self.session_changed()
    }

    fn commit(&mut self, opened: Version) {
        if opened.id != self.current.id {
            self.undo.push(opened);
            self.redo.clear();
        }
    }

    fn interrupting(&mut self, operation: impl FnOnce(&mut Self) -> Outcome) -> Outcome {
        let Some(opened) = self.session.take() else {
            return operation(self);
        };
        self.commit(opened);
        let outcome = operation(self);
        self.session = Some(self.current.clone());
        outcome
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
            Operation::Undo => self.interrupting(|model| model.run_committed(operation)),
            Operation::Redo => self.interrupting(|model| model.run_committed(operation)),
            Operation::BufferReload(bytes) => match model_decode(bytes) {
                Ok(_) => self.interrupting(|model| {
                    model.run_committed(&Operation::Step(Step::Reload(bytes.clone())))
                }),
                Err(error) => Outcome::Reloaded(Err(error)),
            },
            Operation::OpenSession => Outcome::Session(match self.session {
                Some(_) => Err(SessionError::AlreadyOpen),
                None => {
                    self.session = Some(self.current.clone());
                    Ok(())
                }
            }),
            Operation::CloseSession => Outcome::Session(match self.session.take() {
                Some(opened) => {
                    self.commit(opened);
                    Ok(())
                }
                None => Err(SessionError::NotOpen),
            }),
            _ => self.run_committed(operation),
        }
    }

    fn run_committed(&mut self, operation: &Operation) -> Outcome {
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
            Operation::BufferReload(_) | Operation::OpenSession | Operation::CloseSession => {
                unreachable!("run handles {operation:?} itself")
            }
        }
    }

    fn finish_unit(&mut self, before: ModelState) {
        if before.bytes() == self.current.state.bytes() {
            self.current.state = before;
            return;
        }
        if let Some(opened) = &self.session {
            if opened.state.bytes() == self.current.state.bytes() {
                self.current = opened.clone();
            } else {
                self.versions_created += 1;
                self.current.id = self.versions_created;
            }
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
    BufferReload(Vec<u8>),
    OpenSession,
    CloseSession,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Applied(Result<(), TransactionError>),
    ReplacedRanges(Result<(), ReplaceRangesError>),
    Reloaded(Result<(), InvalidUtf8>),
    Stepped(bool),
    Group(Vec<Outcome>),
    Session(Result<(), SessionError>),
}

fn run_buffer_step(buffer: &mut anthology_text::Group<'_>, step: &Step) -> Outcome {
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
        Operation::BufferReload(bytes) => Outcome::Reloaded(buffer.reload(bytes).map(drop)),
        Operation::OpenSession => Outcome::Session(buffer.open_session()),
        Operation::CloseSession => Outcome::Session(buffer.close_session()),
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
        1 => reload_bytes_strategy().prop_map(Operation::BufferReload),
        2 => Just(Operation::OpenSession),
        2 => Just(Operation::CloseSession),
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
    assert_eq!(buffer.can_undo(), model.can_undo());
    assert_eq!(buffer.can_redo(), model.can_redo());
    assert_eq!(buffer.is_dirty(), model.is_dirty());
    assert_eq!(buffer.is_session_open(), model.session.is_some());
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
    #![proptest_config(test_knobs::cases_replaying_failures(256))]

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
        let mut version_of_revision = std::collections::HashMap::from([(buffer.revision(), model.current.id)]);
        for operation in &operations {
            let revision_before = buffer.revision();
            let created_before = model.versions_created;
            let version_before = model.current.id;
            let actual = run_buffer(&mut buffer, operation);
            let expected = model.run(operation);
            prop_assert_eq!(actual, expected, "{:?}", operation);
            assert_matches_model(&buffer, &model);
            if model.versions_created > created_before {
                prop_assert!(buffer.revision() > highest_revision, "{:?}", operation);
                highest_revision = buffer.revision();
                revision_of_version.insert(model.current.id, buffer.revision());
            } else if model.current.id == version_before {
                prop_assert_eq!(buffer.revision(), revision_before, "{:?}", operation);
            }
            prop_assert_eq!(revision_of_version.get(&model.current.id), Some(&buffer.revision()));
            prop_assert_eq!(*version_of_revision.entry(buffer.revision()).or_insert(model.current.id), model.current.id);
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

fn with_other_line_endings(text: &str) -> String {
    let lf = text.replace("\r\n", "\n");
    if lf == text {
        text.replace('\n', "\r\n")
    } else {
        lf
    }
}

type Visible = (Vec<u8>, LineEnding, u64, bool, bool, bool);

fn visible(buffer: &TextBuffer) -> Visible {
    (
        buffer.to_bytes(),
        buffer.line_ending(),
        buffer.revision(),
        buffer.is_dirty(),
        buffer.can_undo(),
        buffer.can_redo(),
    )
}

fn edits_near_the_start() -> impl Strategy<Value = Step> {
    let edit = (
        0usize..3,
        0usize..5,
        prop::sample::select(&["", "a", "\u{feff}", "\u{feff}a", "a\u{feff}"][..]),
    )
        .prop_map(|(start, width, text)| Edit::new(start..start + width, text));
    (prop::collection::vec(edit, 1..3), any::<bool>()).prop_map(|(edits, at_once)| {
        if at_once {
            Step::ReplaceRanges(edits)
        } else {
            Step::Apply(edits)
        }
    })
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn a_group_that_ends_on_the_bytes_it_started_from_changes_nothing(
        initial in file_strategy(),
        earlier in prop::collection::vec(operation_strategy(), 0..6),
        before_reload in prop::collection::vec(step_strategy(), 0..3),
        after_reload in prop::collection::vec(step_strategy(), 0..3),
    ) {
        let mut buffer = editable(initial);
        for operation in &earlier {
            run_buffer(&mut buffer, operation);
        }
        let before = visible(&buffer);
        let (text, bom_len) = (buffer.text(), buffer.bom_len());
        buffer.group(|group| {
            for step in &before_reload {
                run_buffer_step(group, step);
            }
            let restyled = [&BOM[..bom_len], with_other_line_endings(&text).as_bytes()].concat();
            group.reload(&restyled).expect("valid UTF-8");
            for step in &after_reload {
                run_buffer_step(group, step);
            }
            let whole = 0..group.len_bytes();
            group.apply(&[Edit::new(whole, "")]).expect("the whole text is a valid range");
            group.reload(&BOM[..bom_len]).expect("valid UTF-8");
            group.apply(&[Edit::new(0..0, text.clone())]).expect("a text the buffer held before");
        });
        prop_assert_eq!(visible(&buffer), before.clone());

        buffer.insert_newline(text.len()).expect("the end is never inside a line break");
        prop_assert_eq!(buffer.text(), text + before.1.as_str());
    }

    #[test]
    fn a_reload_that_only_adds_or_removes_the_bom_keeps_the_text_and_the_line_ending(
        bom in any::<bool>(),
        crlf in any::<bool>(),
        rest in text_strategy(6),
    ) {
        let (own, other) = if crlf { ("\r\n", "\n") } else { ("\n", "\r\n") };
        let initial = format!("a{own}{rest}");
        let mut buffer = editable(if bom { with_bom(&initial) } else { initial.clone().into_bytes() });
        buffer.apply(&[Edit::new(0..0, format!("b{other}"))]).expect("a valid edit");
        let before = visible(&buffer);
        let text = format!("b{other}{initial}");
        let toggled = if bom { text.clone().into_bytes() } else { with_bom(&text) };

        prop_assert_eq!(buffer.reload(&toggled), Ok(vec![]));
        prop_assert_eq!(buffer.to_bytes(), toggled);
        prop_assert_eq!(buffer.text(), text);
        prop_assert_eq!(buffer.line_ending().as_str(), own);
        buffer.undo().expect("the BOM change is one undo unit");
        prop_assert_eq!((buffer.to_bytes(), buffer.line_ending(), buffer.revision()), (before.0, before.1, before.2));
    }

    #[test]
    fn an_edit_is_refused_exactly_when_it_would_leave_a_bom_character_first_in_a_text_without_a_bom(
        bom in prop::bool::weighted(0.25),
        rest in prop::sample::select(&["", "\u{feff}", "\u{feff}b", "b\u{feff}", "bc\u{feff}d"][..]),
        steps in prop::collection::vec(edits_near_the_start(), 1..4),
    ) {
        let text = format!("a{rest}");
        let initial = if bom { with_bom(&text) } else { text.into_bytes() };
        let mut buffer = editable(initial.clone());
        let mut model = Model::new(model_decode(&initial).unwrap());
        for step in steps {
            let operation = Operation::Step(step);
            prop_assert_eq!(run_buffer(&mut buffer, &operation), model.run(&operation), "{:?}", operation);
            assert_matches_model(&buffer, &model);
        }
    }
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn a_newline_goes_in_at_every_character_boundary_that_is_not_inside_a_line_break(text in text_strategy(8)) {
        for at in 0..=text.len() + 1 {
            let mut buffer = editable(with_bom(&text));
            let inserted = buffer.insert_newline(at);
            if !text.is_char_boundary(at) {
                prop_assert!(matches!(inserted, Err(TransactionError::InvalidEdit { .. })), "{:?}", inserted);
                prop_assert_eq!(buffer.text(), text.clone());
            } else if text[..at].ends_with('\r') && text[at..].starts_with('\n') {
                prop_assert_eq!(inserted, Err(TransactionError::InsideLineBreak { offset: at }));
                prop_assert_eq!(buffer.text(), text.clone());
            } else {
                prop_assert!(inserted.is_ok(), "{:?}", inserted);
                let expected = [&text[..at], model_line_ending(&text).as_str(), &text[at..]].concat();
                prop_assert_eq!(buffer.text(), expected);
            }
        }
    }
}
