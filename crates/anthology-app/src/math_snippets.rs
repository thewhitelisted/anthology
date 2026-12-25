use std::ops::Range;

use anthology_parse::{BlockKind, Document, Inline};
use anthology_text::{AppliedEdit, Bias, Content, map_offset};

use crate::editor_state::EditorState;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SnippetContext {
    OutsideMathProse,
    InsideMath,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundaryRule {
    LeadingWordBoundary,
    NotInsideTexCommand,
    Any,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MathSnippet {
    pub trigger: &'static str,
    pub context: SnippetContext,
    pub boundary: BoundaryRule,
    pub expansion: &'static str,
    pub stops: &'static [usize],
}

pub const MATH_SNIPPETS: &[MathSnippet] = &[
    MathSnippet {
        trigger: "mk",
        context: SnippetContext::OutsideMathProse,
        boundary: BoundaryRule::LeadingWordBoundary,
        expansion: "$$",
        stops: &[1, 2],
    },
    MathSnippet {
        trigger: "dm",
        context: SnippetContext::OutsideMathProse,
        boundary: BoundaryRule::LeadingWordBoundary,
        expansion: "$$\n\n$$",
        stops: &[3, 6],
    },
    MathSnippet {
        trigger: "sr",
        context: SnippetContext::InsideMath,
        boundary: BoundaryRule::NotInsideTexCommand,
        expansion: "^2",
        stops: &[2],
    },
    MathSnippet {
        trigger: "//",
        context: SnippetContext::InsideMath,
        boundary: BoundaryRule::Any,
        expansion: "\\frac{}{}",
        stops: &[6, 8, 9],
    },
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SnippetSession {
    pub span: Range<usize>,
    pub stops: Vec<usize>,
    pub active_stop: usize,
}

#[derive(Debug, Clone, Default)]
pub struct SnippetStack {
    sessions: Vec<SnippetSession>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnippetTabOutcome {
    Expanded {
        applied: Vec<AppliedEdit>,
        new_caret: usize,
    },
    Jumped {
        new_caret: usize,
    },
    NotHandled,
}

impl SnippetStack {
    pub fn new() -> Self {
        Self {
            sessions: Vec::new(),
        }
    }

    pub fn is_active(&self) -> bool {
        !self.sessions.is_empty()
    }

    pub fn depth(&self) -> usize {
        self.sessions.len()
    }

    pub fn clear(&mut self) {
        self.sessions.clear();
    }

    pub fn on_cursor_moved(&mut self, caret: usize) {
        while let Some(top) = self.sessions.last() {
            if top.span.start <= caret && caret <= top.span.end {
                break;
            }
            self.sessions.pop();
        }
    }

    pub fn on_edited(&mut self, applied: &[AppliedEdit]) {
        if applied.is_empty() || self.sessions.is_empty() {
            return;
        }
        let mut valid_len = 0usize;
        for session in &mut self.sessions {
            let new_start = map_offset(applied, session.span.start, Bias::Before);
            let new_end = map_offset(applied, session.span.end, Bias::After);
            if new_start > new_end {
                break;
            }
            session.span = new_start..new_end;
            let active = session.active_stop;
            for (idx, stop) in session.stops.iter_mut().enumerate() {
                let bias = if idx < active {
                    Bias::Before
                } else {
                    Bias::After
                };
                *stop = map_offset(applied, *stop, bias).clamp(new_start, new_end);
            }
            if session.stops.windows(2).all(|w| w[0] <= w[1]) {
                valid_len += 1;
            } else {
                break;
            }
        }
        self.sessions.truncate(valid_len);
    }

    pub fn try_tab(&mut self, state: &mut EditorState) -> SnippetTabOutcome {
        if state.is_read_only() || !state.selected_range().is_empty() {
            return SnippetTabOutcome::NotHandled;
        }
        let caret = state.selection().head;
        self.on_cursor_moved(caret);

        let matched = state.content().and_then(|content| {
            match_snippet_at(content, state.document(), caret, self.is_active())
        });

        if let Some((snippet, trigger_start)) = matched {
            let nl = state
                .content()
                .map_or("\n", |c| c.line_ending().as_str())
                .to_owned();
            let (expanded, rel_stops) = materialize_snippet(snippet, &nl);
            let Some(applied) = state.replace_range_with_edits(trigger_start..caret, &expanded)
            else {
                return SnippetTabOutcome::NotHandled;
            };
            self.on_edited(&applied);

            let new_span = trigger_start..trigger_start + expanded.len();
            let abs_stops: Vec<usize> = rel_stops.into_iter().map(|s| trigger_start + s).collect();
            let first_caret = abs_stops.first().copied().unwrap_or(new_span.end);
            state.set_caret(first_caret);

            if abs_stops.len() > 1 {
                self.sessions.push(SnippetSession {
                    span: new_span,
                    stops: abs_stops,
                    active_stop: 0,
                });
            }

            return SnippetTabOutcome::Expanded {
                applied,
                new_caret: first_caret,
            };
        }

        if let Some(top) = self.sessions.last_mut()
            && top.active_stop + 1 < top.stops.len()
        {
            top.active_stop += 1;
            let target = top.stops[top.active_stop];
            let finished = top.active_stop + 1 >= top.stops.len();
            if finished {
                self.sessions.pop();
            }
            state.set_caret(target);
            return SnippetTabOutcome::Jumped { new_caret: target };
        }

        SnippetTabOutcome::NotHandled
    }

    pub fn try_shift_tab(&mut self, state: &mut EditorState) -> Option<usize> {
        let caret = state.selection().head;
        self.on_cursor_moved(caret);
        let top = self.sessions.last_mut()?;
        if top.active_stop == 0 {
            return None;
        }
        top.active_stop -= 1;
        let target = top.stops[top.active_stop];
        state.set_caret(target);
        Some(target)
    }
}

fn materialize_snippet(snippet: &MathSnippet, line_ending: &str) -> (String, Vec<usize>) {
    if line_ending == "\n" || !snippet.expansion.contains('\n') {
        return (snippet.expansion.to_owned(), snippet.stops.to_vec());
    }
    let mut expanded = String::with_capacity(snippet.expansion.len() + 4);
    let mut stops = Vec::with_capacity(snippet.stops.len());
    let mut stop_idx = 0usize;
    for (byte_idx, ch) in snippet.expansion.char_indices() {
        while stop_idx < snippet.stops.len() && snippet.stops[stop_idx] == byte_idx {
            stops.push(expanded.len());
            stop_idx += 1;
        }
        if ch == '\n' {
            expanded.push_str(line_ending);
        } else {
            expanded.push(ch);
        }
    }
    while stop_idx < snippet.stops.len() {
        stops.push(expanded.len());
        stop_idx += 1;
    }
    (expanded, stops)
}

fn match_snippet_at(
    content: &Content,
    document: &Document,
    caret: usize,
    in_active_session: bool,
) -> Option<(&'static MathSnippet, usize)> {
    let inside_math = is_inside_math(document, caret);
    let in_prose = !inside_math && !in_active_session && is_prose_context(document, caret);

    for snippet in MATH_SNIPPETS {
        let trigger_len = snippet.trigger.len();
        if caret < trigger_len {
            continue;
        }
        let trigger_start = caret - trigger_len;
        if !content.is_char_boundary(trigger_start) {
            continue;
        }
        if content.slice(trigger_start..caret).ok().as_deref() != Some(snippet.trigger) {
            continue;
        }
        let context_ok = match snippet.context {
            SnippetContext::InsideMath => inside_math,
            SnippetContext::OutsideMathProse => in_prose,
        };
        if !context_ok {
            continue;
        }
        let boundary_ok = match snippet.boundary {
            BoundaryRule::LeadingWordBoundary => has_leading_word_boundary(content, trigger_start),
            BoundaryRule::NotInsideTexCommand => !is_inside_tex_command(content, trigger_start),
            BoundaryRule::Any => true,
        };
        if boundary_ok {
            return Some((snippet, trigger_start));
        }
    }
    None
}

pub fn is_inside_math(document: &Document, caret: usize) -> bool {
    for block in document.blocks() {
        for node in block.nodes() {
            if let BlockKind::DisplayMath { content, .. } = &node.kind
                && content.span.start <= caret
                && caret <= content.span.end
            {
                return true;
            }
            for inline in &node.inlines {
                if let Inline::Math { content, .. } = inline
                    && content.span.start <= caret
                    && caret <= content.span.end
                {
                    return true;
                }
            }
        }
    }
    false
}

fn is_prose_context(document: &Document, caret: usize) -> bool {
    for block in document.blocks() {
        for node in block.nodes() {
            let covers = node.span.start <= caret && caret <= node.span.end;
            if covers
                && matches!(
                    node.kind,
                    BlockKind::Frontmatter(_)
                        | BlockKind::FencedCode { .. }
                        | BlockKind::IndentedCode { .. }
                        | BlockKind::DisplayMath { .. }
                )
            {
                return false;
            }
            for inline in &node.inlines {
                if let Inline::Code { span, .. } | Inline::Math { span, .. } = inline
                    && span.start < caret
                    && caret < span.end
                {
                    return false;
                }
            }
        }
    }
    true
}

fn has_leading_word_boundary(content: &Content, offset: usize) -> bool {
    if offset == 0 {
        return true;
    }
    let Ok((line, _)) = content.line_column(offset) else {
        return true;
    };
    let Ok(line_range) = content.line_content_range(line) else {
        return true;
    };
    if offset <= line_range.start {
        return true;
    }
    let Ok(prefix) = content.slice(line_range.start..offset) else {
        return true;
    };
    match prefix.chars().next_back() {
        Some(ch) => !ch.is_alphanumeric() && ch != '_',
        None => true,
    }
}

fn is_inside_tex_command(content: &Content, trigger_start: usize) -> bool {
    let Ok((line, _)) = content.line_column(trigger_start) else {
        return false;
    };
    let Ok(line_range) = content.line_content_range(line) else {
        return false;
    };
    if trigger_start <= line_range.start {
        return false;
    }
    let Ok(prefix) = content.slice(line_range.start..trigger_start) else {
        return false;
    };
    let bytes = prefix.as_bytes();
    let mut i = bytes.len();
    while i > 0 && bytes[i - 1].is_ascii_alphabetic() {
        i -= 1;
    }
    let mut backslashes = 0usize;
    while i > 0 && bytes[i - 1] == b'\\' {
        backslashes += 1;
        i -= 1;
    }
    backslashes % 2 == 1
}
