use crate::counted::Counted;
use crate::defs::Defs;
use crate::scan::{
    Cursor, Html, MathOpen, atx, closing_fence, html_start, list_marker, math_closer, math_open,
    open_fence, setext, thematic_break_fail,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ListKind {
    Bullet(u8),
    Ordered(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Container {
    Quote,
    List(ListKind),
    Item { width: usize, empty: bool },
}

impl Container {
    fn is_blank_stop(self) -> bool {
        matches!(self, Self::Quote | Self::Item { empty: true, .. })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Leaf {
    None,
    Paragraph(Defs),
    Fence {
        fence: u8,
        len: usize,
        indent: usize,
    },
    Math,
    Html(Html),
    Indented,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct State {
    pub(crate) containers: Counted<Container>,
    pub(crate) blank_stops: Counted<usize>,
    pub(crate) leaf: Leaf,
}

impl Default for State {
    fn default() -> Self {
        Self {
            containers: Counted::default(),
            blank_stops: Counted::default(),
            leaf: Leaf::None,
        }
    }
}

impl State {
    pub(crate) fn is_empty(&self) -> bool {
        self.containers.is_empty() && self.leaf == Leaf::None
    }

    fn push_container(&mut self, c: Container) {
        let idx = self.containers.len();
        self.containers.push(c);
        if c.is_blank_stop() {
            self.blank_stops.push(idx);
        }
    }

    fn pop_container(&mut self) {
        if self.containers.pop().is_some()
            && self.blank_stops.last() == Some(&self.containers.len())
        {
            self.blank_stops.pop();
        }
    }

    fn truncate_containers(&mut self, len: usize) {
        self.containers.truncate(len);
        while self.blank_stops.last().is_some_and(|&k| k >= len) {
            self.blank_stops.pop();
        }
    }

    fn mark_last_item_non_empty(&mut self) {
        let len = self.containers.len();
        if let Some(Container::Item { empty, .. }) = self.containers.last_mut()
            && *empty
        {
            *empty = false;
            if self.blank_stops.last() == Some(&(len - 1)) {
                self.blank_stops.pop();
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Event {
    Close,
    Quote(usize),
    List(usize, bool),
    Item(usize, usize, usize),
    Para(usize, usize),
    ParaLine(usize, usize),
    Setext(u8),
    Atx(usize, u8, usize, usize),
    Rule(usize),
    Fence(usize, Option<(usize, usize)>),
    Code(usize, usize, u8, bool),
    Blank,
    FenceEnd,
    Indented(usize, usize, u8),
    Math(usize),
    MathLine(usize, usize, u8),
    MathEnd(usize),
    Html(usize),
    HtmlEnd,
}

#[cfg(test)]
pub(crate) fn step(state: &State, line: &str) -> (State, Vec<Event>) {
    let mut next = state.clone();
    let mut events = Vec::new();
    advance(&mut next, line, &mut events);
    (next, events)
}

struct Line<'a, 'b> {
    state: &'a mut State,
    out: &'b mut Vec<Event>,
    matched: usize,
    unmatched_open: bool,
}

impl Line<'_, '_> {
    fn close_unmatched(&mut self) {
        if !self.unmatched_open {
            return;
        }
        self.unmatched_open = false;
        if self.state.leaf != Leaf::None {
            self.state.leaf = Leaf::None;
            self.out.push(Event::Close);
        }
        for _ in self.matched..self.state.containers.len() {
            self.out.push(Event::Close);
        }
        self.state.truncate_containers(self.matched);
    }

    fn make_room(&mut self, item: Option<ListKind>) {
        self.close_unmatched();
        if let Some(Container::List(kind)) = self.state.containers.last()
            && Some(*kind) != item
        {
            self.state.pop_container();
            self.out.push(Event::Close);
        }
        self.state.mark_last_item_non_empty();
    }
}

pub(crate) fn advance(state: &mut State, text: &str, out: &mut Vec<Event>) {
    let b = text.as_bytes();
    let mut c = Cursor::new(b);
    let mut matched = 0;
    let mut stop_idx = 0;
    while matched < state.containers.len() {
        if c.pos() == b.len() {
            matched = state
                .blank_stops
                .get(stop_idx)
                .copied()
                .unwrap_or(state.containers.len());
            break;
        }
        if state.blank_stops.get(stop_idx) == Some(&matched) {
            stop_idx += 1;
        }
        let ok = match state.containers[matched] {
            Container::Quote => {
                let (at, _) = c.nonspace();
                if c.indent() <= 3 && b.get(at) == Some(&b'>') {
                    c.skip_to_nonspace();
                    c.advance_bytes(1);
                    if matches!(c.peek(), Some(b' ' | b'\t')) {
                        c.advance_columns(1);
                    }
                    true
                } else {
                    false
                }
            }
            Container::List(_) => true,
            Container::Item { width, empty } => {
                if empty && c.blank() {
                    false
                } else if c.indent() >= width {
                    c.advance_columns(width);
                    true
                } else if c.blank() && !empty {
                    c.skip_to_nonspace();
                    true
                } else {
                    false
                }
            }
        };
        if !ok {
            break;
        }
        matched += 1;
    }
    let all = matched == state.containers.len();
    if all {
        match state.leaf {
            Leaf::Fence { fence, len, indent } => {
                let (at, _) = c.nonspace();
                if c.indent() <= 3 && closing_fence(b, at, fence) >= len {
                    state.leaf = Leaf::None;
                    out.push(Event::FenceEnd);
                    return;
                }
                let shallow_blank = c.blank() && c.indent() < 4;
                let mut strip = indent;
                while strip > 0 && matches!(c.peek(), Some(b' ' | b'\t')) {
                    c.advance_columns(1);
                    strip -= 1;
                }
                out.push(Event::Code(
                    c.content_start(),
                    b.len(),
                    c.leftover(),
                    shallow_blank,
                ));
                return;
            }
            Leaf::Math => {
                let start = c.content_start();
                let leftover = c.leftover();
                match math_closer(b, start) {
                    Some(close) => {
                        state.leaf = Leaf::None;
                        out.push(Event::MathLine(start, close, leftover));
                        out.push(Event::MathEnd(close));
                    }
                    None => out.push(Event::MathLine(start, b.len(), leftover)),
                }
                return;
            }
            Leaf::Html(kind) => {
                if kind.ends_at_blank() && c.blank() {
                    state.leaf = Leaf::None;
                    out.push(Event::Close);
                } else {
                    if kind.ends_on(&b[c.pos()..]) {
                        state.leaf = Leaf::None;
                        out.push(Event::HtmlEnd);
                    }
                    return;
                }
            }
            Leaf::Indented => {
                if c.indent() >= 4 {
                    c.advance_columns(4);
                    out.push(Event::Code(c.content_start(), b.len(), c.leftover(), false));
                    return;
                }
                if c.blank() {
                    out.push(Event::Blank);
                    return;
                }
                state.leaf = Leaf::None;
                out.push(Event::Close);
            }
            Leaf::Paragraph(_) => {
                if c.blank() {
                    state.leaf = Leaf::None;
                    out.push(Event::Close);
                }
            }
            Leaf::None => {}
        }
    }
    let lazy_candidate = !all && matches!(state.leaf, Leaf::Paragraph(_));
    let mut maybe_lazy = matches!(state.leaf, Leaf::Paragraph(_));
    let mut paragraph_tip = all && matches!(state.leaf, Leaf::Paragraph(_));
    let mut line = Line {
        state,
        out,
        matched,
        unmatched_open: true,
    };
    let mut opened = false;
    let mut thematic_fail: [Option<usize>; 3] = [None; 3];
    loop {
        let (at, _) = c.nonspace();
        let indent = c.indent();
        let blank = at == b.len();
        if indent >= 4 {
            if !maybe_lazy && !blank {
                line.make_room(None);
                c.advance_columns(4);
                line.state.leaf = Leaf::Indented;
                line.out
                    .push(Event::Indented(c.content_start(), b.len(), c.leftover()));
                return;
            }
            break;
        }
        if b.get(at) == Some(&b'>') {
            line.make_room(None);
            c.skip_to_nonspace();
            c.advance_bytes(1);
            if matches!(c.peek(), Some(b' ' | b'\t')) {
                c.advance_columns(1);
            }
            line.state.push_container(Container::Quote);
            line.out.push(Event::Quote(at));
            opened = true;
            maybe_lazy = false;
            paragraph_tip = false;
            continue;
        }
        if let Some((level, start, end)) = atx(b, at) {
            line.make_room(None);
            line.out.push(Event::Atx(at, level, start, end));
            return;
        }
        if let Some((fence, len, info)) = open_fence(b, at) {
            line.make_room(None);
            line.state.leaf = Leaf::Fence { fence, len, indent };
            line.out.push(Event::Fence(at, info));
            return;
        }
        if let Some(math) = math_open(b, at) {
            line.make_room(None);
            line.out.push(Event::Math(at));
            match math {
                MathOpen::Closed(close) => {
                    line.out.push(Event::MathLine(at + 2, close, 0));
                    line.out.push(Event::MathEnd(close));
                }
                MathOpen::Open => {
                    line.state.leaf = Leaf::Math;
                    line.out.push(Event::MathLine(at + 2, b.len(), 0));
                }
            }
            return;
        }
        if let Some(kind) = html_start(b, at, !maybe_lazy) {
            line.make_room(None);
            line.out.push(Event::Html(at));
            if kind.ends_on(&b[at..]) {
                line.out.push(Event::HtmlEnd);
            } else {
                line.state.leaf = Leaf::Html(kind);
            }
            return;
        }
        if paragraph_tip
            && let (Some(level), Leaf::Paragraph(defs)) = (setext(b, at), line.state.leaf)
            && defs.has_text()
        {
            line.state.leaf = Leaf::None;
            line.out.push(Event::Setext(level));
            return;
        }
        if let Some(mark_idx) = match b.get(at) {
            Some(b'*') => Some(0),
            Some(b'-') => Some(1),
            Some(b'_') => Some(2),
            _ => None,
        } && thematic_fail[mark_idx].is_none_or(|fail| at > fail)
        {
            match thematic_break_fail(b, at) {
                Ok(()) => {
                    line.make_room(None);
                    line.out.push(Event::Rule(at));
                    return;
                }
                Err(fail) => {
                    if let Some(pos) = fail {
                        thematic_fail[mark_idx] = Some(pos);
                    }
                }
            }
        }
        if let Some(marker) = list_marker(&c, paragraph_tip) {
            line.make_room(Some(marker.kind));
            if line.state.containers.last() != Some(&Container::List(marker.kind)) {
                line.state.push_container(Container::List(marker.kind));
                line.out.push(Event::List(c.pos(), marker.ordered()));
            }
            line.state.push_container(Container::Item {
                width: marker.width,
                empty: true,
            });
            line.out.push(Event::Item(c.pos(), at, at + marker.len));
            c = marker.cursor;
            opened = true;
            maybe_lazy = false;
            paragraph_tip = false;
            continue;
        }
        break;
    }
    let (at, _) = c.nonspace();
    let blank = at == b.len();
    if !opened && lazy_candidate && !blank {
        if let Leaf::Paragraph(defs) = line.state.leaf {
            line.state.leaf = Leaf::Paragraph(defs.feed(&b[at..]));
        }
        line.out.push(Event::ParaLine(at, b.len()));
        return;
    }
    if paragraph_tip && !blank {
        if let Leaf::Paragraph(defs) = line.state.leaf {
            line.state.leaf = Leaf::Paragraph(defs.feed(&b[at..]));
        }
        line.out.push(Event::ParaLine(at, b.len()));
        return;
    }
    line.close_unmatched();
    if blank {
        return;
    }
    line.make_room(None);
    line.state.leaf = Leaf::Paragraph(Defs::Start.feed(&b[at..]));
    line.out.push(Event::Para(at, b.len()));
}

#[cfg(test)]
pub(crate) fn describe(state: &State) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for c in state.containers.iter() {
        match *c {
            Container::Quote => out.push_str("q."),
            Container::List(ListKind::Bullet(b)) => {
                write!(out, "lb{b}.").expect("writing to a String");
            }
            Container::List(ListKind::Ordered(d)) => {
                write!(out, "lo{d}.").expect("writing to a String");
            }
            Container::Item { width, empty } => {
                write!(out, "i{width}{}.", if empty { "e" } else { "f" })
                    .expect("writing to a String");
            }
        }
    }
    let leaf = match state.leaf {
        Leaf::None => "n".to_owned(),
        Leaf::Paragraph(_) => "p".to_owned(),
        Leaf::Fence { fence, len, indent } => format!("f{fence},{len},{indent}"),
        Leaf::Math => "m".to_owned(),
        Leaf::Html(Html::Comment) => "hc".to_owned(),
        Leaf::Html(Html::Block) => "hb".to_owned(),
        Leaf::Html(other) => format!("h{other:?}"),
        Leaf::Indented => "c".to_owned(),
    };
    out.push_str(&leaf);
    out
}

#[cfg(test)]
mod tests {
    use proptest::prelude::Strategy as _;

    use super::{State, describe, step};

    fn after(lines: &[&str]) -> State {
        lines
            .iter()
            .fold(State::default(), |state, line| step(&state, line).0)
    }

    const TRANSITIONS: &[(&[&str], &str, &str)] = &[
        (&[], "", "n"),
        (&[], "a", "p"),
        (&[], "> a", "q.p"),
        (&[], ">", "q.n"),
        (&[], "# h", "n"),
        (&[], "```", "f96,3,0"),
        (&[], "  ~~~~ x", "f126,4,2"),
        (&[], "$$", "m"),
        (&[], "$$ x", "m"),
        (&[], "$$x$$", "n"),
        (&[], "$$x$$ \t", "n"),
        (&[], "$$ x$$$", "m"),
        (&[], "$$$$", "n"),
        (&[], "$$$", "p"),
        (&[], "$$ a $$ b", "p"),
        (&[], "   $$", "m"),
        (&[], "    $$", "c"),
        (&[], ">    $$", "q.m"),
        (&[], ">     $$", "q.c"),
        (&[], "-     $$", "lb45.i2f.c"),
        (&[], "\\$$", "p"),
        (&[], "<div>", "hb"),
        (&[], "<!--", "hc"),
        (&[], "<!-- a -->", "n"),
        (&[], "<a href=\"x\">", "hTag"),
        (&[], "<pre>", "hRaw"),
        (&[], "<pre></style>", "n"),
        (&[], "<?", "hInstruction"),
        (&[], "<!X", "hDeclaration"),
        (&[], "<![CDATA[", "hCdata"),
        (&[], "---", "n"),
        (&[], "===", "p"),
        (&[], "- a", "lb45.i2f.p"),
        (&[], "-", "lb45.i2e.n"),
        (&[], "-     a", "lb45.i2f.c"),
        (&[], "1. a", "lo46.i3f.p"),
        (&[], "    a", "c"),
        (&[], "\ta", "c"),
        (&["a"], "", "n"),
        (&["a"], "b", "p"),
        (&["a"], "===", "n"),
        (&["a"], "---", "n"),
        (&["a"], "    b", "p"),
        (&["a"], "```", "f96,3,0"),
        (&["a"], "$$", "m"),
        (&["a"], "<div>", "hb"),
        (&["a"], "<a href=\"x\">", "p"),
        (&["a"], "<div/>", "hb"),
        (&["a"], "<div/x", "p"),
        (&[], "<div/x", "p"),
        (&[], "<ab/>", "hTag"),
        (&[], "<ab/>x", "p"),
        (&[], "<a :b>", "hTag"),
        (&[], "<a b=>", "p"),
        (&["a"], "01. b", "lo46.i4f.p"),
        (&["a"], "21. b", "p"),
        (&["a"], "# h", "n"),
        (&["a"], "- b", "lb45.i2f.p"),
        (&["a"], "-", "n"),
        (&["a"], "*", "p"),
        (&["a"], "2. b", "p"),
        (&["a"], "1. b", "lo46.i3f.p"),
        (&["a"], "> b", "q.p"),
        (&["[a]: /u"], "===", "p"),
        (&["[a]: /u"], "---", "n"),
        (&["[a]:"], "===", "n"),
        (&["```"], "```", "n"),
        (&["```"], "````", "n"),
        (&["````"], "```", "f96,4,0"),
        (&["```"], "~~~", "f96,3,0"),
        (&["```"], "    ```", "f96,3,0"),
        (&["```"], "x", "f96,3,0"),
        (&["```"], "", "f96,3,0"),
        (&["$$"], "$$", "n"),
        (&["$$"], "x $$", "n"),
        (&["$$"], "$$ x", "m"),
        (&["$$"], "", "m"),
        (&["$$"], "- a", "m"),
        (&["$$"], "+ a", "m"),
        (&["$$"], "* a", "m"),
        (&["$$"], "1. a", "m"),
        (&["$$"], "# a", "m"),
        (&["$$"], "> a", "m"),
        (&["$$"], "===", "m"),
        (&["$$"], "---", "m"),
        (&["$$"], "***", "m"),
        (&["$$"], "___", "m"),
        (&["$$"], "```", "m"),
        (&["$$"], "~~~", "m"),
        (&["$$"], "[a]: /u", "m"),
        (&["$$"], "<div>", "m"),
        (&["$$"], "<!--", "m"),
        (&["$$"], "\\$$", "m"),
        (&["$$"], "x$$$", "m"),
        (&["$$"], "$$$$", "m"),
        (&["$$"], "    $$", "n"),
        (&["<!--"], "-->", "n"),
        (&["<!--"], "", "hc"),
        (&["<div>"], "", "n"),
        (&["<div>"], "x", "hb"),
        (&["    a"], "    b", "c"),
        (&["    a"], "", "c"),
        (&["    a"], "b", "p"),
        (&["> a"], "> b", "q.p"),
        (&["> a"], "b", "q.p"),
        (&["> a"], ">    $$", "q.m"),
        (&["> a"], ">     $$", "q.p"),
        (&["> a"], "", "n"),
        (&["> a"], "> ", "q.n"),
        (&["> ```"], "x", "p"),
        (&["> $$"], "x", "p"),
        (&["> $$"], "> x", "q.m"),
        (&["- a"], "  b", "lb45.i2f.p"),
        (&["- a"], "b", "lb45.i2f.p"),
        (&["- a"], "", "lb45.i2f.n"),
        (&["- a", ""], "  c", "lb45.i2f.p"),
        (&["- a", ""], "c", "p"),
        (&["- a", ""], "     $$", "lb45.i2f.m"),
        (&["- a", ""], "      $$", "lb45.i2f.c"),
        (&["- a"], "- c", "lb45.i2f.p"),
        (&["- a"], "* c", "lb42.i2f.p"),
        (&["-"], "", "lb45.n"),
        (&["-"], "    ", "lb45.n"),
        (&["- a"], "    ", "lb45.i2f.n"),
        (&["-"], "  a", "lb45.i2f.p"),
        (&["- $$"], "x", "p"),
        (&["- $$"], "  x", "lb45.i2f.m"),
    ];

    #[test]
    fn each_state_and_line_class_moves_to_the_tabled_state() {
        for &(setup, line, expected) in TRANSITIONS {
            let before = after(setup);
            let (next, _) = step(&before, line);
            assert_eq!(describe(&next), expected, "{setup:?} then {line:?}");
        }
    }

    #[test]
    fn deep_nesting_is_unbounded() {
        let deep = ">".repeat(200);
        let state = after(&[&deep]);
        assert_eq!(state.containers.len(), 200);
        assert_eq!(state.blank_stops.len(), 200);
        assert_eq!(describe(&state).rsplit('.').next(), Some("n"));
        let (closed, _) = step(&state, "");
        assert!(closed.is_empty());
        assert!(closed.blank_stops.is_empty());
    }

    #[test]
    fn step_is_deterministic_and_does_not_change_its_input() {
        let state = after(&["> - a", ">   ```"]);
        let copy = state.clone();
        assert_eq!(step(&state, "> x"), step(&copy, "> x"));
        assert_eq!(state, copy);
    }

    fn ranges(event: &super::Event) -> Vec<(usize, usize)> {
        use super::Event as E;
        match *event {
            E::Close | E::Setext(_) | E::Blank | E::FenceEnd | E::HtmlEnd => Vec::new(),
            E::Quote(a) | E::List(a, _) | E::Rule(a) | E::Math(a) | E::MathEnd(a) | E::Html(a) => {
                vec![(a, a)]
            }
            E::Item(p, m, q) => vec![(p, p), (m, q)],
            E::Para(a, b)
            | E::ParaLine(a, b)
            | E::Code(a, b, _, _)
            | E::Indented(a, b, _)
            | E::MathLine(a, b, _) => {
                vec![(a, b)]
            }
            E::Atx(a, _, s, e) => vec![(a, a), (a, s), (s, e)],
            E::Fence(a, info) => std::iter::once((a, a)).chain(info).collect(),
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig { cases: crate::differential::cases(), failure_persistence: None, ..proptest::prelude::ProptestConfig::default() })]

        #[test]
        fn every_event_range_is_ordered_and_inside_its_line(
            lines in proptest::collection::vec(
                proptest::collection::vec(proptest::sample::select(crate::differential::FRAGMENTS), 0..6)
                    .prop_map(|parts| parts.concat().replace(['\n', '\r'], "")),
                1..8,
            )
        ) {
            let mut state = State::default();
            for line in &lines {
                let (next, events) = step(&state, line);
                let expected_stops: Vec<usize> = next
                    .containers
                    .iter()
                    .enumerate()
                    .filter_map(|(i, c)| c.is_blank_stop().then_some(i))
                    .collect();
                proptest::prop_assert_eq!(&*next.blank_stops, &*expected_stops);
                for event in &events {
                    for (a, b) in ranges(event) {
                        proptest::prop_assert!(a <= b && b <= line.len(), "{event:?} on {line:?}");
                    }
                }
                state = next;
            }
        }
    }

    #[test]
    fn an_atx_heading_without_content_has_an_empty_content_range() {
        for (line, range) in [
            ("#  ", (3, 3)),
            ("# ", (2, 2)),
            ("#", (1, 1)),
            ("## ##  ", (3, 3)),
        ] {
            let (_, events) = step(&State::default(), line);
            let atx: Vec<(usize, usize)> = events
                .iter()
                .filter_map(|e| match *e {
                    super::Event::Atx(_, _, s, e) => Some((s, e)),
                    _ => None,
                })
                .collect();
            assert_eq!(atx, [range], "{line:?}");
        }
    }

    #[test]
    fn thematic_break_after_earlier_failure_at_nonzero_offset_is_still_recognized() {
        let (_, events) = step(&State::default(), "> - - > - - -");
        assert!(
            events.contains(&super::Event::Rule(8)),
            "expected Rule(8), got {events:?}"
        );
    }
}
