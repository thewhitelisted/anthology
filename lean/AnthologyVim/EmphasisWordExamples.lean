import AnthologyVim.EmphasisWord
import AnthologyVim.UnitWitnesses
import AnthologyParse.Inline

namespace AnthologyVim.Examples

def charFacts (c : Char) : ClusterFacts :=
  { firstWord := c.isAlphanum || c == '_', firstSpace := c == ' ' }

def charLine (s : String) (breakLen : Nat) : ClassedLine :=
  { clusters := s.toList.map fun c => (1, charFacts c), breakLen := breakLen }

def charLines : List String → List ClassedLine
  | [] => []
  | [s] => [charLine s 0]
  | s :: rest => charLine s 1 :: charLines rest

def textBuf (ls : List String) : ClassedBuffer := { lines := charLines ls }

def underscoresOf (ls : List String) : List Nat :=
  (String.intercalate "\n" ls).toList.zipIdx.filterMap fun (c, i) => if c == '_' then some i else none

def emph (s e cs ce : Nat) : EmphasisSpan := { span := ⟨s, e⟩, content := ⟨cs, ce⟩ }

def parserSpans (base : Nat) (s : String) : List EmphasisSpan :=
  (AnthologyParse.Inline.scanInlines true s.toList).filterMap fun x =>
    match x.kind with
    | .emphasis | .strong =>
      some (emph (base + x.span.start) (base + x.span.stop) (base + x.content.start)
        (base + x.content.stop))
    | _ => none

structure Scenario where
  lines : List String
  spans : List EmphasisSpan
  deriving Repr

def Scenario.buf (sc : Scenario) : ClassedBuffer := textBuf sc.lines

def Scenario.wordWith (p : EmphasisPolicy) (sc : Scenario) (at_ : Nat) : Option ByteRange :=
  sc.buf.emphasisWordAtWith p sc.spans (underscoresOf sc.lines) at_

def Scenario.word (sc : Scenario) (at_ : Nat) : Option ByteRange :=
  sc.buf.emphasisWordAt sc.spans at_

def italic : Scenario := ⟨["_italic_"], [emph 0 8 1 7]⟩
def bold : Scenario := ⟨["__bold__"], [emph 0 8 2 6]⟩
def both : Scenario := ⟨["___both___"], [emph 0 10 1 9, emph 1 9 3 7]⟩
def twoWords : Scenario := ⟨["_two words_"], [emph 0 11 1 10]⟩
def snake : Scenario := ⟨["snake_case"], []⟩
def fooBarBaz : Scenario := ⟨["foo_bar_baz"], []⟩
def snakeInside : Scenario := ⟨["_snake_case_"], [emph 0 12 1 11]⟩
def dunderInit : Scenario := ⟨["__init__"], [emph 0 8 2 6]⟩
def italicDot : Scenario := ⟨["_italic_."], [emph 0 8 1 7]⟩
def parenX : Scenario := ⟨["(_x_)"], [emph 1 4 2 3]⟩
def linkLabel : Scenario := ⟨["[_x_](u)"], [emph 1 4 2 3]⟩
def heading : Scenario := ⟨["# _h_"], [emph 2 5 3 4]⟩
def quote : Scenario := ⟨["> _q_"], [emph 2 5 3 4]⟩
def taskLine : Scenario := ⟨["- [ ] _t_"], [emph 6 9 7 8]⟩
def secondLine : Scenario := ⟨["a", "_b_"], [emph 2 5 3 4]⟩
def acrossLines : Scenario := ⟨["_two", "words_"], [emph 0 11 1 10]⟩
def codeSpan : Scenario := ⟨["`_x_`"], []⟩
def unclosed : Scenario := ⟨["_foo"], []⟩
def starItalic : Scenario := ⟨["*italic*"], [emph 0 8 1 7]⟩
def starOverUnderscore : Scenario := ⟨["*_x_*"], [emph 0 5 1 4, emph 1 4 2 3]⟩

#guard parserSpans 0 "_italic_" = italic.spans
#guard parserSpans 0 "__bold__" = bold.spans
#guard parserSpans 0 "___both___" = both.spans
#guard parserSpans 0 "_two words_" = twoWords.spans
#guard parserSpans 0 "snake_case" = snake.spans
#guard parserSpans 0 "foo_bar_baz" = fooBarBaz.spans
#guard parserSpans 0 "_snake_case_" = snakeInside.spans
#guard parserSpans 0 "__init__" = dunderInit.spans
#guard parserSpans 0 "_italic_." = italicDot.spans
#guard parserSpans 0 "(_x_)" = parenX.spans
#guard parserSpans 0 "[_x_](u)" = linkLabel.spans
#guard parserSpans 2 "_h_" = heading.spans
#guard parserSpans 2 "_q_" = quote.spans
#guard parserSpans 6 "_t_" = taskLine.spans
#guard parserSpans 2 "_b_" = secondLine.spans
#guard parserSpans 0 "_two\nwords_" = acrossLines.spans
#guard parserSpans 0 "`_x_`" = codeSpan.spans
#guard parserSpans 0 "_foo" = unclosed.spans
#guard parserSpans 0 "*italic*" = starItalic.spans
#guard parserSpans 0 "*_x_*" = starOverUnderscore.spans

theorem italic_words :
    italic.word 1 = some ⟨1, 7⟩ ∧
    italic.word 3 = some ⟨1, 7⟩ ∧
    italic.word 6 = some ⟨1, 7⟩ ∧
    italic.word 0 = some ⟨0, 1⟩ ∧
    italic.word 7 = some ⟨7, 8⟩ ∧
    italic.word 8 = some ⟨7, 8⟩ := by
  decide

theorem bold_words :
    bold.word 2 = some ⟨2, 6⟩ ∧
    bold.word 5 = some ⟨2, 6⟩ ∧
    bold.word 0 = some ⟨0, 2⟩ ∧
    bold.word 1 = some ⟨0, 2⟩ ∧
    bold.word 6 = some ⟨6, 8⟩ := by
  decide

theorem both_words :
    both.word 3 = some ⟨3, 7⟩ ∧
    both.word 6 = some ⟨3, 7⟩ ∧
    both.word 1 = some ⟨0, 3⟩ ∧
    both.word 9 = some ⟨7, 10⟩ := by
  decide

theorem two_words_words :
    twoWords.word 1 = some ⟨1, 4⟩ ∧
    twoWords.word 3 = some ⟨1, 4⟩ ∧
    twoWords.word 4 = some ⟨4, 5⟩ ∧
    twoWords.word 5 = some ⟨5, 10⟩ ∧
    twoWords.word 9 = some ⟨5, 10⟩ ∧
    twoWords.word 10 = some ⟨10, 11⟩ := by
  decide

theorem snake_words :
    snake.word 0 = some ⟨0, 10⟩ ∧
    snake.word 5 = some ⟨0, 10⟩ ∧
    snake.word 10 = some ⟨0, 10⟩ := by
  decide

theorem foo_bar_baz_words :
    fooBarBaz.word 4 = some ⟨0, 11⟩ ∧
    fooBarBaz.word 7 = some ⟨0, 11⟩ := by
  decide

theorem snake_inside_words :
    snakeInside.word 1 = some ⟨1, 11⟩ ∧
    snakeInside.word 6 = some ⟨1, 11⟩ ∧
    snakeInside.word 10 = some ⟨1, 11⟩ ∧
    snakeInside.word 11 = some ⟨11, 12⟩ := by
  decide

theorem dunder_init_words :
    dunderInit.word 3 = some ⟨2, 6⟩ := by
  decide

theorem italic_dot_words :
    italicDot.word 7 = some ⟨7, 9⟩ ∧
    italicDot.word 8 = some ⟨7, 9⟩ := by
  decide

theorem paren_x_words :
    parenX.word 2 = some ⟨2, 3⟩ ∧
    parenX.word 1 = some ⟨0, 2⟩ ∧
    parenX.word 3 = some ⟨3, 5⟩ := by
  decide

theorem link_label_words :
    linkLabel.word 2 = some ⟨2, 3⟩ ∧
    linkLabel.word 3 = some ⟨3, 6⟩ := by
  decide

theorem heading_words :
    heading.word 3 = some ⟨3, 4⟩ ∧
    heading.word 2 = some ⟨2, 3⟩ := by
  decide

theorem quote_words :
    quote.word 3 = some ⟨3, 4⟩ := by
  decide

theorem task_line_words :
    taskLine.word 7 = some ⟨7, 8⟩ := by
  decide

theorem second_line_words :
    secondLine.word 3 = some ⟨3, 4⟩ ∧
    secondLine.word 0 = some ⟨0, 1⟩ := by
  decide

theorem across_lines_words :
    acrossLines.word 1 = some ⟨1, 4⟩ ∧
    acrossLines.word 5 = some ⟨5, 10⟩ ∧
    acrossLines.word 10 = some ⟨10, 11⟩ := by
  decide

theorem code_span_words :
    codeSpan.word 2 = some ⟨1, 4⟩ := by
  decide

theorem unclosed_words :
    unclosed.word 1 = some ⟨0, 4⟩ := by
  decide

theorem star_italic_words :
    starItalic.word 1 = some ⟨1, 7⟩ ∧
    starItalic.word 7 = some ⟨7, 8⟩ := by
  decide

theorem star_over_underscore_words :
    starOverUnderscore.word 2 = some ⟨2, 3⟩ ∧
    starOverUnderscore.word 0 = some ⟨0, 2⟩ := by
  decide

theorem emphasis_word_drag_examples :
    (twoWords.word 1).bind (fun o => (twoWords.word 6).map (spanningUnits o)) =
      some { anchor := 1, head := 10, kind := .exclusive } ∧
    (twoWords.word 6).bind (fun o => (twoWords.word 2).map (spanningUnits o)) =
      some { anchor := 10, head := 1, kind := .exclusive } ∧
    (acrossLines.word 2).bind (fun o => (acrossLines.word 7).map (spanningUnits o)) =
      some { anchor := 1, head := 10, kind := .exclusive } ∧
    (snakeInside.word 3).bind (fun o => (snakeInside.word 3).map (spanningUnits o)) =
      some { anchor := 1, head := 11, kind := .exclusive } := by
  decide

end AnthologyVim.Examples
