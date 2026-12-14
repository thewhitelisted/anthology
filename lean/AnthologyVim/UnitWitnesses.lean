import AnthologyVim.UnitSpec

namespace AnthologyVim.Examples

def wordF : ClusterFacts := { firstWord := true }
def spaceF : ClusterFacts := { firstSpace := true }
def otherF : ClusterFacts := {}
def pictographF : ClusterFacts := { firstEmoji := true, firstPresentation := true }
def keycapF : ClusterFacts := { firstEmoji := true, emojiMark := true, firstWord := true }
def heartTextF : ClusterFacts := { firstEmoji := true }
def faceTextF : ClusterFacts := { firstEmoji := true, firstPresentation := true, textSelector := true }

def classedBuf : ClassedBuffer :=
  { lines := [
      { clusters := [(1, wordF), (1, wordF), (1, otherF), (1, spaceF), (7, keycapF), (4, pictographF)],
        breakLen := 1 },
      { clusters := [], breakLen := 0 }
    ] }

def fooBarLine : ClassedLine :=
  { clusters := [(1, wordF), (1, wordF), (1, wordF), (1, spaceF), (1, wordF), (1, wordF), (1, wordF)],
    breakLen := 0 }

def fooBarBuf : ClassedBuffer := { lines := [fooBarLine] }

def fooBarBounds : LineBounds := { start := 0, contentEnd := 7, end_ := 7 }

def visualLineState : ModalState := { mode := .visual .line }
def opPendingState : ModalState := { mode := .operatorPending, pending := { hasOperator := true } }
def insertState : ModalState := { mode := .insert }
def confirmNormalState : ModalState := { mode := .normal, confirmActive := true }
def visualPrefixState : ModalState :=
  { mode := .visual .char, pending := { prefixKeys := [{ code := .char 'i' }] } }

def sampleSel : Selection := { anchor := 3, head := 7, kind := .exclusive }

theorem sat_emoji_presentation_is_emoji :
    (pictographF.firstEmoji = true ∧ pictographF.textSelector = false ∧
      pictographF.firstPresentation = true) ∧
    (keycapF.firstEmoji = true ∧ keycapF.textSelector = false ∧ keycapF.emojiMark = true) := by
  decide

theorem sat_text_presentation_keeps_scalar_class :
    wordF.firstEmoji = false ∧ faceTextF.textSelector = true ∧
    (heartTextF.firstPresentation = false ∧ heartTextF.emojiMark = false) := by
  decide

theorem sat_word_run_hit : [WordClass.space, .word][1]? = some WordClass.word := by
  decide

theorem sat_word_run_maximal_left :
    runStartWith .correct [.space, .word] 1 .word = 0 + 1 := by
  decide

theorem sat_word_run_maximal_right :
    [WordClass.word, .space][runEndWith .correct [.word, .space] 0 .word]? = some WordClass.space := by
  decide

theorem sat_units_reject_non_boundary :
    classedBuf.toBuffer.isGraphemeBoundary 5 = false := by
  decide

theorem sat_word_at_covers_click :
    classedBuf.toBuffer.wf = true ∧
    classedBuf.toBuffer.isGraphemeBoundary 4 = true ∧
    classedBuf.toBuffer.isGraphemeBoundary 15 = true ∧
    classedBuf.toBuffer.isGraphemeBoundary 16 = true ∧
    classedBuf.toBuffer.lineBounds = [{ start := 0, contentEnd := 15, end_ := 16 },
      { start := 16, contentEnd := 16, end_ := 16 }] := by
  decide

theorem sat_word_at_is_click_run :
    fooBarBuf.toBuffer.wf = true ∧
    fooBarBuf.toBuffer.isGraphemeBoundary 3 = true ∧
    fooBarBuf.toBuffer.lineOf 3 = 0 ∧
    fooBarBuf.toBuffer.lineBounds[0]? = some fooBarBounds ∧
    fooBarBuf.lines[0]? = some fooBarLine ∧
    (fooBarLine.clusters.map (·.2.wordClass))[3]? = some .space ∧
    ClickCluster (fooBarLine.clusters.map (·.1)) 7 0 3 3 ∧
    ClickCluster (fooBarLine.clusters.map (·.1)) 7 0 7 6 ∧
    classedBuf.lines[1]? = some { clusters := [], breakLen := 0 } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    Or.inl (by decide), Or.inr ⟨by decide, by decide⟩, by decide⟩

theorem sat_units_tile :
    UnitsTile ⟨2, 3⟩ ⟨2, 3⟩ ∧ UnitsTile ⟨2, 3⟩ ⟨0, 2⟩ ∧ UnitsTile ⟨2, 3⟩ ⟨3, 4⟩ := by
  refine ⟨⟨by decide, by decide, Or.inl rfl⟩, ⟨by decide, by decide, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩,
    ⟨by decide, by decide, Or.inr (Or.inr ⟨by decide, by decide⟩)⟩⟩

theorem sat_enter_visual_from_allowed_modes :
    opPendingState.confirmActive = false ∧ VisualEntryAllowed opPendingState.mode ∧
    VisualEntryAllowed visualLineState.mode ∧ VisualEntryAllowed ({} : ModalState).mode := by
  refine ⟨rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨.line, rfl⟩), Or.inl rfl⟩

theorem sat_enter_visual_refuses_other_modes :
    ¬ VisualEntryAllowed insertState.mode ∧ confirmNormalState.confirmActive = true := by
  refine ⟨?_, rfl⟩
  rintro (h | h | ⟨k, h⟩) <;> cases h

theorem sat_leave_visual_returns_to_normal :
    visualPrefixState.mode = .visual .char ∧ visualPrefixState.confirmActive = false ∧
    visualPrefixState.pending.isActive = true := by
  decide

theorem sat_leave_visual_refuses_outside_visual :
    (∀ k, insertState.mode ≠ .visual k) ∧ confirmNormalState.confirmActive = true := by
  refine ⟨fun k h => ?_, rfl⟩
  cases h

theorem word_at_examples :
    classedBuf.wordAt 0 = some ⟨0, 2⟩ ∧
    classedBuf.wordAt 2 = some ⟨2, 3⟩ ∧
    classedBuf.wordAt 3 = some ⟨3, 4⟩ ∧
    classedBuf.wordAt 4 = some ⟨4, 15⟩ ∧
    classedBuf.wordAt 11 = some ⟨4, 15⟩ ∧
    classedBuf.wordAt 15 = some ⟨4, 15⟩ ∧
    classedBuf.wordAt 16 = some ⟨16, 16⟩ ∧
    classedBuf.wordAt 5 = none ∧
    classedBuf.lineAt 4 = some ⟨0, 16⟩ ∧
    classedBuf.lineAt 16 = some ⟨16, 16⟩ := by
  decide

theorem classifier_examples :
    keycapF.wordClass = .emoji ∧ pictographF.wordClass = .emoji ∧
    heartTextF.wordClass = .other ∧ faceTextF.wordClass = .other ∧
    wordF.wordClass = .word ∧ spaceF.wordClass = .space := by
  decide

end AnthologyVim.Examples
