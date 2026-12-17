import AnthologyVim.EscCaretExamples

namespace AnthologyVim.Examples

def midBuf : BufferModel := (caretBuf "fo|o").1

def countedExit : InsertExit := { caret := 1, typed := 1, count := 3 }

theorem wrong_no_step_breaks_lands_one_cluster_back :
    ¬ EscLandsOneClusterBack { stepsBack := false } := by
  intro h
  have := h midBuf 2 { start := 0, contentEnd := 3, end_ := 3 }
  revert this
  decide +kernel

theorem wrong_byte_step_breaks_lands_one_cluster_back :
    ¬ EscLandsOneClusterBack { stepsByCluster := false } := by
  intro h
  have := h landBuf 6 { start := 0, contentEnd := 6, end_ := 6 }
  revert this
  decide +kernel

theorem wrong_cross_line_breaks_stays_at_line_start :
    ¬ EscStaysAtLineStart { staysOnLine := false } := by
  intro h
  have := h secondLineBuf 2 { start := 2, contentEnd := 3, end_ := 3 }
  revert this
  decide +kernel

theorem wrong_ctrl_c_skips_count_breaks_aliases_agree :
    ¬ EscExitAliasesAgree { aliasesRepeat := false } := by
  intro h
  have := h cfgKeep (typingState .insert) countedExit
  revert this
  decide

theorem wrong_ctrl_c_skips_count_breaks_repeats_count :
    ¬ EscExitRepeatsCount { aliasesRepeat := false } := by
  intro h
  have := h cfgKeep (typingState .insert) Key.ctrlC countedExit
  revert this
  decide

theorem wrong_replace_no_step_breaks_replace_exits_as_insert :
    ¬ EscReplaceExitsAsInsert { replaceStepsBack := false } := by
  intro h
  have := h cfgKeep (typingState .insert) Key.esc countedExit
  revert this
  decide

theorem wrong_replace_no_step_breaks_repeats_count :
    ¬ EscExitRepeatsCount { replaceStepsBack := false } := by
  intro h
  have := h cfgKeep (typingState .replace) Key.esc countedExit
  revert this
  decide

theorem wrong_replace_inserts_breaks_replace_exits_as_insert :
    ¬ EscReplaceExitsAsInsert { replaceOverwrites := false } := by
  intro h
  have := h cfgKeep (typingState .insert) Key.esc countedExit
  revert this
  decide

theorem wrong_replace_inserts_breaks_repeats_count :
    ¬ EscExitRepeatsCount { replaceOverwrites := false } := by
  intro h
  have := h cfgKeep (typingState .replace) Key.esc countedExit
  revert this
  decide

theorem wrong_lands_before_repeat_breaks_repeats_count :
    ¬ EscExitRepeatsCount { landsAfterRepeat := false } := by
  intro h
  have := h cfgKeep (typingState .insert) Key.esc countedExit
  revert this
  decide

theorem wrong_models_fail_owner_cases :
    leaveWith { stepsBack := false } .insert Key.esc "fo|o" = some 2 ∧
    leaveWith { stepsBack := false } .insert Key.esc "f|oo" = some 1 ∧
    leaveWith { stepsByCluster := false } .insert Key.esc "日本|" = some 5 ∧
    leaveWith { staysOnLine := false } .insert Key.esc "a\n|b" = some 0 ∧
    (countedWith { aliasesRepeat := false } .insert Key.ctrlC "x|" "x" 3).text = "x" ∧
    (countedWith { aliasesRepeat := false } .insert Key.ctrlC "x|" "x" 3).caret = some 0 ∧
    leaveWith { replaceStepsBack := false } .replace Key.esc "fo|o" = none ∧
    (countedWith { replaceOverwrites := false } .replace Key.esc "xy|cdefghij" "xy" 3).text =
      "xyxyxycdefghij" ∧
    (countedWith { landsAfterRepeat := false } .insert Key.esc "x|" "x" 3).caret = some 0 := by
  decide +kernel

end AnthologyVim.Examples
