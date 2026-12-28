use std::collections::HashMap;
use std::num::NonZeroUsize;
use std::ops::Range;

use anthology_parse::{Document, Span, parse};
use anthology_text::{
    AppliedEdit, Bias, Edit, Loaded, Selection, TextBuffer, VisualKind, map_offset,
};
use anthology_vim::{
    BufferEffect, CommandCatalogue, CommandName, CommandNameError, Context, Continuation, Effect,
    Engine, Input, Invocation, Key, KeyCode, KeyError, LayoutQuery, Location, MapMode, Mode,
    Modifiers, NoteId, StepOutcome, Viewport, VisualLine,
};
use proptest::prelude::*;

fn key(code: KeyCode, ctrl: bool, alt: bool, shift: bool) -> Result<Key, KeyError> {
    Key::new(code, Modifiers { ctrl, alt, shift })
}

#[test]
fn keys_are_written_in_vim_notation() {
    let cases: &[(KeyCode, bool, bool, bool, &str)] = &[
        (KeyCode::Char('a'), false, false, false, "a"),
        (KeyCode::Char('A'), false, false, false, "A"),
        (KeyCode::Char('$'), false, false, false, "$"),
        (KeyCode::Char('é'), false, false, false, "é"),
        (KeyCode::Char(' '), false, false, false, "<Space>"),
        (KeyCode::Char('<'), false, false, false, "<lt>"),
        (KeyCode::Char('\\'), false, false, false, "<Bslash>"),
        (KeyCode::Char('|'), false, false, false, "<Bar>"),
        (KeyCode::Char('d'), true, false, false, "<C-d>"),
        (KeyCode::Char(' '), true, false, false, "<C-Space>"),
        (KeyCode::Char('['), true, false, false, "<C-[>"),
        (KeyCode::Char('x'), false, true, false, "<M-x>"),
        (KeyCode::Char('X'), false, true, false, "<M-X>"),
        (KeyCode::Char('w'), true, true, false, "<C-M-w>"),
        (KeyCode::Esc, false, false, false, "<Esc>"),
        (KeyCode::Enter, false, false, false, "<CR>"),
        (KeyCode::Tab, false, false, true, "<S-Tab>"),
        (KeyCode::Backspace, false, false, false, "<BS>"),
        (KeyCode::Delete, false, false, false, "<Del>"),
        (KeyCode::Up, true, false, true, "<C-S-Up>"),
        (KeyCode::Down, false, false, false, "<Down>"),
        (KeyCode::Left, false, true, false, "<M-Left>"),
        (KeyCode::Right, false, false, false, "<Right>"),
        (KeyCode::Home, false, false, false, "<Home>"),
        (KeyCode::End, false, false, false, "<End>"),
        (KeyCode::PageUp, false, false, false, "<PageUp>"),
        (KeyCode::PageDown, true, true, true, "<C-M-S-PageDown>"),
        (KeyCode::Function(1), false, false, false, "<F1>"),
        (KeyCode::Function(24), false, false, true, "<S-F24>"),
    ];
    for &(code, ctrl, alt, shift, written) in cases {
        let made = key(code, ctrl, alt, shift).unwrap();
        assert_eq!(made.to_string(), written);
        assert_eq!(made.code(), code);
        assert_eq!(made.modifiers(), Modifiers { ctrl, alt, shift });
    }
    assert_eq!(Key::char('q'), key(KeyCode::Char('q'), false, false, false));
    assert_eq!(Modifiers::NONE, Modifiers::default());
    assert_eq!(
        key(KeyCode::Char('o'), true, false, false),
        Key::new(KeyCode::Char('o'), Modifiers::CTRL)
    );
}

#[test]
fn keys_that_do_not_say_what_was_typed_are_refused() {
    assert_eq!(Key::char('\n'), Err(KeyError::ControlCharacter('\n')));
    assert_eq!(
        Key::char('\u{1b}'),
        Err(KeyError::ControlCharacter('\u{1b}'))
    );
    assert_eq!(
        Key::char('\u{7f}'),
        Err(KeyError::ControlCharacter('\u{7f}'))
    );
    assert_eq!(
        Key::char('\u{85}'),
        Err(KeyError::ControlCharacter('\u{85}'))
    );
    assert_eq!(
        key(KeyCode::Char('a'), false, false, true),
        Err(KeyError::ShiftOnCharacter('a'))
    );
    assert_eq!(
        key(KeyCode::Char('D'), true, false, false),
        Err(KeyError::UppercaseWithCtrl('D'))
    );
    assert!(key(KeyCode::Char('D'), false, true, false).is_ok());
    assert!(key(KeyCode::Char('é'), true, false, false).is_ok());
    assert_eq!(
        key(KeyCode::Function(0), false, false, false),
        Err(KeyError::FunctionKey(0))
    );
    assert_eq!(
        key(KeyCode::Function(25), false, false, false),
        Err(KeyError::FunctionKey(25))
    );
}

fn any_key() -> impl Strategy<Value = Key> {
    let code = prop_oneof![
        4 => any::<char>().prop_map(KeyCode::Char),
        4 => prop::sample::select(&['a', 'A', ' ', '<', '\\', '|', 'l', 't', 'S', '-', '>'][..]).prop_map(KeyCode::Char),
        1 => prop::sample::select(&[
            KeyCode::Esc, KeyCode::Enter, KeyCode::Tab, KeyCode::Backspace, KeyCode::Delete,
            KeyCode::Up, KeyCode::Down, KeyCode::Left, KeyCode::Right, KeyCode::Home,
            KeyCode::End, KeyCode::PageUp, KeyCode::PageDown,
        ][..]),
        1 => (0u8..30).prop_map(KeyCode::Function),
    ];
    (code, any::<bool>(), any::<bool>(), any::<bool>()).prop_filter_map(
        "only keys the constructor accepts",
        |(code, ctrl, alt, shift)| key(code, ctrl, alt, shift).ok(),
    )
}

proptest! {
    #![proptest_config(test_knobs::cases(4096))]

    #[test]
    fn different_keys_are_written_differently(a in any_key(), b in any_key()) {
        prop_assert_eq!(a.to_string() == b.to_string(), a == b, "{} {}", a, b);
    }
}

fn reference_is_command_name(name: &str) -> bool {
    #[derive(PartialEq)]
    enum State {
        PartStart,
        InPart,
    }
    let mut state = State::PartStart;
    let mut dots = 0;
    for c in name.chars() {
        state = match (state, c) {
            (State::PartStart, 'a'..='z') => State::InPart,
            (State::InPart, 'a'..='z' | '0'..='9' | '_') => State::InPart,
            (State::InPart, '.') => {
                dots += 1;
                State::PartStart
            }
            _ => return false,
        };
    }
    state == State::InPart && dots >= 1
}

#[test]
fn command_names_are_dotted_lowercase_identifiers() {
    for good in [
        "agenda.toggle",
        "task.toggle_done",
        "a.b2.c_d",
        "view.scroll_half_down",
    ] {
        let name = CommandName::new(good).unwrap();
        assert_eq!(name.as_str(), good);
        assert_eq!(name.to_string(), good);
    }
    for bad in [
        "",
        "agenda",
        "Agenda.toggle",
        "agenda.",
        ".toggle",
        "agenda..toggle",
        "agenda.2x",
        "agenda.to-ggle",
        "agenda toggle",
        "agenda.toggle ",
        "_a.b",
    ] {
        assert_eq!(
            CommandName::new(bad),
            Err(CommandNameError(bad.to_owned())),
            "{bad:?}"
        );
    }
}

#[test]
fn command_names_match_a_reference_on_every_short_string() {
    let alphabet = ['a', 'z', 'Z', '0', '_', '.', '-'];
    let mut names = vec![String::new()];
    for _ in 0..6 {
        let longer: Vec<String> = names
            .iter()
            .filter(|name| name.len() == names.last().map_or(0, String::len))
            .flat_map(|name| alphabet.iter().map(move |c| format!("{name}{c}")))
            .collect();
        names.extend(longer);
    }
    assert_eq!(names.len(), (0..=6).map(|n| 7usize.pow(n)).sum::<usize>());
    for name in &names {
        assert_eq!(
            CommandName::new(name).is_ok(),
            reference_is_command_name(name),
            "{name:?}"
        );
    }
}

#[test]
fn every_mode_uses_the_keymap_of_its_scope() {
    let cases = [
        (Mode::Normal, Some(MapMode::Normal)),
        (Mode::Insert, Some(MapMode::Insert)),
        (Mode::Replace, Some(MapMode::Insert)),
        (Mode::Visual(VisualKind::Char), Some(MapMode::Visual)),
        (Mode::Visual(VisualKind::Line), Some(MapMode::Visual)),
        (
            Mode::Visual(VisualKind::Block { to_line_end: true }),
            Some(MapMode::Visual),
        ),
        (Mode::OperatorPending, Some(MapMode::OperatorPending)),
        (Mode::Search, None),
        (Mode::CommandLine, None),
    ];
    for (mode, scope) in cases {
        assert_eq!(mode.map_mode(), scope, "{mode:?}");
    }
}

struct Catalogue(HashMap<CommandName, String>);

impl CommandCatalogue for Catalogue {
    fn label(&self, name: &CommandName) -> Option<String> {
        self.0.get(name).cloned()
    }
}

struct OneLine {
    len: usize,
}

impl LayoutQuery for OneLine {
    fn visual_line_at(&self, _: usize) -> VisualLine {
        VisualLine {
            start: 0,
            end: self.len,
        }
    }
    fn visual_line_above(&self, _: VisualLine) -> Option<VisualLine> {
        None
    }
    fn visual_line_below(&self, _: VisualLine) -> Option<VisualLine> {
        None
    }
    fn x_of(&self, offset: usize) -> f32 {
        offset as f32
    }
    fn offset_at_x(&self, _: VisualLine, x: f32) -> usize {
        (x.max(0.0) as usize).min(self.len)
    }
    fn viewport(&self) -> Viewport {
        let line = VisualLine {
            start: 0,
            end: self.len,
        };
        Viewport {
            first: line,
            last: line,
        }
    }
    fn revealed(&self) -> Vec<Range<usize>> {
        Vec::new()
    }
}

#[derive(Default)]
struct Scripted {
    insert: bool,
    pending: Vec<Key>,
    caret: usize,
}

impl Engine for Scripted {
    fn step(mut self, input: Input, context: &Context<'_>) -> StepOutcome<Self> {
        self.caret = context.selection.head;
        let space = Key::char(' ').expect("the scripted engine and host use valid values");
        let t = Key::char('t').expect("the scripted engine and host use valid values");
        let mut consumed = true;
        let effects = match (self.insert, input) {
            (false, Input::Key(key))
                if key
                    == Key::char('i').expect("the scripted engine and host use valid values") =>
            {
                self.insert = true;
                vec![Effect::Buffer(BufferEffect::OpenUndoSession)]
            }
            (true, Input::Text(text)) if !context.read_only => {
                let at = self.caret;
                vec![
                    Effect::Buffer(BufferEffect::Replace(vec![Edit::new(at..at, text.clone())])),
                    Effect::Select(Selection::caret(at + text.len())),
                ]
            }
            (true, Input::Key(key)) if key.code() == KeyCode::Esc => {
                self.insert = false;
                vec![Effect::Buffer(BufferEffect::CloseUndoSession)]
            }
            (false, Input::Key(key)) if key.code() == KeyCode::Esc => {
                consumed = false;
                Vec::new()
            }
            (false, Input::Key(key))
                if key
                    == Key::char('u').expect("the scripted engine and host use valid values") =>
            {
                vec![Effect::Buffer(BufferEffect::Undo)]
            }
            (false, Input::Key(key))
                if key
                    == Key::new(KeyCode::Char('r'), Modifiers::CTRL)
                        .expect("the scripted engine and host use valid values") =>
            {
                vec![Effect::Buffer(BufferEffect::Redo)]
            }
            (false, Input::Key(key))
                if key
                    == Key::char('G').expect("the scripted engine and host use valid values") =>
            {
                vec![
                    Effect::Jump(Location {
                        note: context.note,
                        offset: context.text.len_bytes(),
                    }),
                    Effect::Scroll {
                        first: context.layout.viewport().first,
                    },
                ]
            }
            (false, Input::Key(key)) if key == space || (key == t && !self.pending.is_empty()) => {
                self.pending.push(key);
                if self.pending == [space, t, t] {
                    self.pending.clear();
                    let name = CommandName::new("task.toggle")
                        .expect("the scripted engine and host use valid values");
                    if context.commands.label(&name).is_some() {
                        vec![Effect::Run(Invocation {
                            name,
                            count: NonZeroUsize::new(1),
                        })]
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                }
            }
            (_, Input::Timeout) => {
                self.pending.clear();
                Vec::new()
            }
            _ => Vec::new(),
        };
        StepOutcome {
            engine: self,
            effects,
            consumed,
        }
    }

    fn edited(mut self, applied: &[AppliedEdit]) -> Self {
        self.caret = map_offset(applied, self.caret, Bias::After);
        self
    }

    fn mode(&self) -> Mode {
        if self.insert {
            Mode::Insert
        } else {
            Mode::Normal
        }
    }

    fn pending(&self) -> &[Key] {
        &self.pending
    }

    fn continuations(&self, context: &Context<'_>) -> Vec<Continuation> {
        let toggle =
            CommandName::new("task.toggle").expect("the scripted engine and host use valid values");
        match self.pending.len() {
            1 => vec![Continuation {
                key: Key::char('t').expect("the scripted engine and host use valid values"),
                label: "tasks".to_owned(),
            }],
            2 => context
                .commands
                .label(&toggle)
                .map(|label| Continuation {
                    key: Key::char('t').expect("the scripted engine and host use valid values"),
                    label,
                })
                .into_iter()
                .collect(),
            _ => Vec::new(),
        }
    }
}

struct Host {
    buffer: TextBuffer,
    document: Document,
    selection: Selection,
    catalogue: Catalogue,
    diagnostics: Vec<Span>,
    ran: Vec<Invocation>,
    jumps: Vec<Location>,
    scrolls: Vec<VisualLine>,
    read_only: bool,
    layout: OneLine,
}

impl Host {
    fn new(text: &str, commands: &[(&str, &str)]) -> Host {
        let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
            panic!("test text is valid UTF-8");
        };
        Host {
            document: parse(text),
            buffer,
            selection: Selection::caret(0),
            catalogue: Catalogue(
                commands
                    .iter()
                    .map(|(name, label)| {
                        (
                            CommandName::new(name)
                                .expect("the scripted engine and host use valid values"),
                            (*label).to_owned(),
                        )
                    })
                    .collect(),
            ),
            diagnostics: Vec::new(),
            ran: Vec::new(),
            jumps: Vec::new(),
            scrolls: Vec::new(),
            read_only: false,
            layout: OneLine { len: text.len() },
        }
    }

    fn context(&self) -> Context<'_> {
        Context {
            text: &self.buffer,
            document: &self.document,
            selection: self.selection,
            layout: &self.layout,
            commands: &self.catalogue,
            diagnostics: &self.diagnostics,
            note: NoteId(7),
            read_only: self.read_only,
        }
    }

    fn feed(&mut self, engine: Scripted, input: Input) -> Scripted {
        let StepOutcome {
            mut engine,
            effects,
            ..
        } = engine.step(input, &self.context());
        for effect in effects {
            let applied = match effect {
                Effect::Buffer(BufferEffect::Replace(edits)) => self
                    .buffer
                    .replace_ranges(&edits)
                    .expect("the scripted engine and host use valid values"),
                Effect::Buffer(BufferEffect::OpenUndoSession) => {
                    self.buffer
                        .open_session()
                        .expect("the scripted engine and host use valid values");
                    Vec::new()
                }
                Effect::Buffer(BufferEffect::CloseUndoSession) => {
                    self.buffer
                        .close_session()
                        .expect("the scripted engine and host use valid values");
                    Vec::new()
                }
                Effect::Buffer(BufferEffect::Undo) => self.buffer.undo().unwrap_or_default(),
                Effect::Buffer(BufferEffect::Redo) => self.buffer.redo().unwrap_or_default(),
                Effect::Select(selection) => {
                    selection
                        .ranges(&self.buffer)
                        .expect("the scripted engine and host use valid values");
                    self.selection = selection;
                    Vec::new()
                }
                Effect::Scroll { first } => {
                    self.scrolls.push(first);
                    Vec::new()
                }
                Effect::Jump(location) => {
                    self.jumps.push(location);
                    Vec::new()
                }
                Effect::Run(invocation) => {
                    assert!(self.catalogue.label(&invocation.name).is_some());
                    self.ran.push(invocation);
                    Vec::new()
                }
                Effect::OpenFile { .. } => Vec::new(),
            };
            if !applied.is_empty() {
                self.document = parse(&self.buffer.text());
                self.layout = OneLine {
                    len: self.buffer.len_bytes(),
                };
                engine = engine.edited(&applied);
            }
        }
        engine
    }
}

#[test]
fn one_insert_session_driven_through_effects_is_one_undo_step() {
    let mut host = Host::new("xy", &[]);
    let mut engine = Scripted::default();
    engine = host.feed(engine, Input::Key(Key::char('i').unwrap()));
    assert_eq!(engine.mode(), Mode::Insert);
    for text in ["a", "b", "c"] {
        engine = host.feed(engine, Input::Text(text.to_owned()));
    }
    assert_eq!(host.buffer.text(), "abcxy");
    assert_eq!(host.selection, Selection::caret(3));
    engine = host.feed(
        engine,
        Input::Key(Key::new(KeyCode::Esc, Modifiers::NONE).unwrap()),
    );
    assert_eq!(engine.mode(), Mode::Normal);
    assert!(!host.buffer.is_session_open());
    engine = host.feed(engine, Input::Key(Key::char('u').unwrap()));
    assert_eq!(host.buffer.text(), "xy");
    assert!(!host.buffer.can_undo());
    assert_eq!(engine.caret, 0);
    host.feed(
        engine,
        Input::Key(Key::new(KeyCode::Char('r'), Modifiers::CTRL).unwrap()),
    );
    assert_eq!(host.buffer.text(), "abcxy");
}

#[test]
fn a_read_only_buffer_gets_no_edits() {
    let mut host = Host::new("xy", &[]);
    host.read_only = true;
    let mut engine = host.feed(Scripted::default(), Input::Key(Key::char('i').unwrap()));
    engine = host.feed(engine, Input::Text("a".to_owned()));
    host.feed(
        engine,
        Input::Key(Key::new(KeyCode::Esc, Modifiers::NONE).unwrap()),
    );
    assert_eq!(host.buffer.text(), "xy");
    assert!(!host.buffer.can_undo());
}

#[test]
fn a_leader_sequence_shows_its_pending_keys_and_runs_a_named_command() {
    let mut host = Host::new("- [ ] t\n", &[("task.toggle", "toggle done")]);
    let space = Key::char(' ').unwrap();
    let t = Key::char('t').unwrap();
    let mut engine = host.feed(Scripted::default(), Input::Key(space));
    assert_eq!(engine.pending(), [space]);
    assert_eq!(
        engine.continuations(&host.context()),
        [Continuation {
            key: t,
            label: "tasks".to_owned()
        }]
    );
    engine = host.feed(engine, Input::Key(t));
    assert_eq!(
        engine
            .pending()
            .iter()
            .map(Key::to_string)
            .collect::<String>(),
        "<Space>t"
    );
    assert_eq!(
        engine.continuations(&host.context()),
        [Continuation {
            key: t,
            label: "toggle done".to_owned()
        }]
    );
    engine = host.feed(engine, Input::Key(t));
    assert!(engine.pending().is_empty());
    assert_eq!(
        host.ran,
        [Invocation {
            name: CommandName::new("task.toggle").unwrap(),
            count: NonZeroUsize::new(1)
        }]
    );
    engine = host.feed(engine, Input::Key(space));
    engine = host.feed(engine, Input::Timeout);
    assert!(engine.pending().is_empty());
    assert!(engine.continuations(&host.context()).is_empty());
}

#[test]
fn a_command_missing_from_the_catalogue_is_never_run() {
    let mut host = Host::new("x", &[]);
    let space = Key::char(' ').unwrap();
    let t = Key::char('t').unwrap();
    let mut engine = Scripted::default();
    for key in [space, t, t] {
        engine = host.feed(engine, Input::Key(key));
    }
    assert!(host.ran.is_empty());
    engine = host.feed(engine, Input::Key(space));
    engine = host.feed(engine, Input::Key(t));
    assert!(engine.continuations(&host.context()).is_empty());
}

#[test]
fn jumps_name_the_note_and_scrolls_name_a_visual_line() {
    let mut host = Host::new("abc", &[]);
    host.feed(Scripted::default(), Input::Key(Key::char('G').unwrap()));
    assert_eq!(
        host.jumps,
        [Location {
            note: NoteId(7),
            offset: 3
        }]
    );
    assert_eq!(host.scrolls, [VisualLine { start: 0, end: 3 }]);
}
