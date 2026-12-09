import AnthologyParse.Cover
import AnthologyParse.RangesWrong

namespace AnthologyParse.Model

inductive Bug where
  | none
  | listOwnStop
  | paraKeepsBlank
  | atxContent
  | noSnap
  | dropDefs
  | headingOverDefs
  | indentedKeepsBlank
  | itemKeepsBlank
  | itemIgnoresDefs
  | nestedParaKeepsBlank
  deriving DecidableEq, Repr

namespace W

def attach (bug : Bug) (t : Tree) (lstart : Nat) : Bld → Bld
  | ⟨[], out⟩ => ⟨[], out ++ [if bug = .noSnap then t else t.snap lstart]⟩
  | ⟨n :: ns, out⟩ => ⟨{ n with children := n.children ++ [t] } :: ns, out⟩

def defsBlock (bug : Bug) (n : Node) (lines : List PLine) (d : Nat) (bl : Bld) : Bld :=
  match bl.stack, lines[d - 1]? with
  | [], some last =>
    if 0 < d ∧ bug ≠ .dropDefs then attach bug (.mk .defs n.start last.stop []) n.lstart bl else bl
  | _ :: _, some last => if 0 < d ∧ bug ≠ .itemIgnoresDefs then bl.mapTop (bumpItem last.stop) else bl
  | _, none => bl

def paraBlock (bug : Bug) (le : Nat) (nstop : Nat) (setext : Option Nat) (bl : Bld) : List PLine → Bld
  | [] => bl
  | first :: rest =>
    let stop := match setext with
      | some _ => le
      | none => if bug = .paraKeepsBlank ∨ (bug = .nestedParaKeepsBlank ∧ bl.stack ≠ []) then nstop else ((first :: rest).getLast (by simp)).stop
    let tag := match setext with
      | some level => .heading level
      | none => .para
    attach bug (.mk tag first.start stop []) first.lstart bl

def paragraph (bug : Bug) (le : Nat) (n : Node) (lines : List PLine) (setext : Option Nat) (bl : Bld) : Bld :=
  let d := definitionLines (lines.map (·.text))
  if bug = .headingOverDefs ∧ setext.isSome then paraBlock bug le n.stop setext bl lines
  else paraBlock bug le n.stop setext (defsBlock bug n lines d bl) (lines.drop d)

def closeTop (bug : Bug) (bl : Bld) : Bld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    let rest : Bld := ⟨ns, bl.out⟩
    match n.kind with
    | .para lines => paragraph bug 0 n lines none rest
    | .quote => attach bug (.mk .quote n.start n.stop n.children) n.lstart rest
    | .list o =>
      let stop := if bug = .listOwnStop then n.stop else (n.children.getLast?.map Tree.stop).getD n.stop
      attach bug (.mk (.list o) n.start stop n.children) n.lstart rest
    | .item last =>
      let stop := if bug = .itemKeepsBlank then n.stop
        else max last ((n.children.getLast?.map Tree.stop).getD last)
      attach bug (.mk .item n.start stop n.children) n.lstart rest
    | .fence lines => attach bug (.mk .fence n.start n.stop [] lines) n.lstart rest
    | .indented last lines _ =>
      attach bug (.mk .indented n.start (if bug = .indentedKeepsBlank then n.stop else last) [] lines) n.lstart rest
    | .math closed lines => attach bug (.mk (.math closed) n.start n.stop [] lines) n.lstart rest
    | .html => attach bug (.mk .html n.start n.stop []) n.lstart rest

def closeAt (bug : Bug) (le : Nat) (bl : Bld) : Bld :=
  if bug = .paraKeepsBlank ∨ bug = .indentedKeepsBlank then closeTop bug (bl.mapTop fun n => { n with stop := le })
  else if bug = .nestedParaKeepsBlank ∧ 2 ≤ bl.stack.length then
    closeTop bug (bl.mapTop fun n => match n.kind with
      | .para _ => { n with stop := le }
      | _ => n)
  else closeTop bug bl

def closeLine (bug : Bug) (le : Nat) (bl : Bld) : Bld := closeTop bug (bl.mapTop fun n => { n with stop := le })

def setext (bug : Bug) (le level : Nat) (bl : Bld) : Bld :=
  match bl.stack with
  | [] => bl
  | n :: ns =>
    match n.kind with
    | .para lines => paragraph bug le n lines (some level) ⟨ns, bl.out⟩
    | _ => ⟨ns, bl.out⟩

def atxTree (bug : Bug) (c : Ctx) (p level s e : Nat) : Tree :=
  if bug = .atxContent then
    match atxWrong c.b p with
    | some (_, s', e') => .mk (.heading level) (c.ls + s') (c.ls + e') []
    | none => .mk (.heading level) (c.ls + s) (c.ls + e) []
  else .mk (.heading level) (c.ls + p) c.le []

def apply (bug : Bug) (c : Ctx) (bl : Bld) : Event → Bld
  | .close => closeAt bug c.le bl
  | .quote p => bl.push c .quote p
  | .list p o => bl.push c (.list o) p
  | .item p _ _ => bl.push c (.item c.le) p
  | .para p q => bl.push c (.para [⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩]) p
  | .paraLine p q => bl.mapTop (addLine ⟨c.ls, c.ls + p, c.le, (c.b.drop p).take (q - p)⟩)
  | .setext level => setext bug c.le level bl
  | .atx p level s e =>
    if bug = .atxContent then
      match bl.stack with
      | [] => ⟨[], bl.out ++ [atxTree bug c p level s e]⟩
      | _ => attach bug (atxTree bug c p level s e) c.ls bl
    else attach bug (atxTree bug c p level s e) c.ls bl
  | .rule p => attach bug (.mk .rule (c.ls + p) c.le []) c.ls bl
  | .fence p _ => bl.push c (.fence []) p
  | .code p q lo _ =>
    let ls : LineSpan := ⟨c.ls + p, c.ls + max p q, lo⟩
    bl.mapTop (codeLine c.le (((c.b.drop p).take (q - p)).all isSpace) ls)
  | .blank => bl.mapTop (blankCodeLine ⟨c.ls + c.b.length, c.ls + c.b.length, 0⟩)
  | .fenceEnd => closeLine bug c.le bl
  | .htmlEnd => closeLine bug c.le bl
  | .indented p q lo =>
    let ls : LineSpan := ⟨c.ls + p, c.ls + max p q, lo⟩
    bl.push c (.indented c.le [ls] []) p
  | .math p => bl.push c (.math false []) p
  | .mathLine p q lo => bl.mapTop (mathLine ⟨c.ls + p, c.ls + max p q, lo⟩)
  | .mathEnd _ => closeLine bug c.le (bl.mapTop closeMath)
  | .html p => bl.push c .html p

def closeAll (bug : Bug) : Nat → Bld → Bld
  | 0, bl => bl
  | fuel + 1, bl => if bl.stack = [] then bl else closeAll bug fuel (closeTop bug bl)

def buildFrom (bug : Bug) : State → Bld → Nat → List (List Char) → Bld
  | _, bl, _, [] => bl
  | st, bl, pos, line :: rest =>
    let b := lineText line
    let le := pos + line.length
    let r := advance st b
    buildFrom bug r.1 ((r.2.foldl (apply bug ⟨pos, le, b⟩) bl).endLine le) le rest

def build (bug : Bug) : Builder := fun lines =>
  let bl := buildFrom bug State.init ⟨[], []⟩ 0 lines
  (closeAll bug bl.stack.length bl).out

end W

def L (s : String) : List (List Char) := toLines s.toList

mutual
def Tree.flat : Tree → List (Tag × Nat × Nat × Nat)
  | .mk t s e cs _ => (t, s, e, cs.length) :: flatForest cs
def flatForest : List Tree → List (Tag × Nat × Nat × Nat)
  | [] => []
  | t :: ts => t.flat ++ flatForest ts
end

theorem w_none_agrees :
    [L "[a]: /u\n===\n", L "- > [b]:\n  ===\n  > -\n", L "a\n> b\n", L "-\n\nx\n", L "#  ", L "# ",
      L "a\n\nb\n", L "  a\n", L "[a]: /u\n", L "[a]: /u\nb\n===\n", L "    a\n\n    b\n\nc\n", L "- a\n\nb\n",
      L "- a\n\n- b\n", L "- a\n  - b\n\nc\n", L "> - a\n>\n> b\n", L "- a\n\n  [x]: /u\n\nb\n",
      L "- ```\n  a\n\nb\n", L "- a\n\n  b\n\nc\n", L "> a\nb\n\n> c\n"].all
      (fun l => flatForest (W.build .none l) == flatForest (build l)) = true := by
  decide +kernel

theorem t2b_witness_defs_then_underline :
    flatForest (build (L "[a]: /u\n===\n")) = [(.defs, 0, 8, 0), (.para, 8, 12, 0)] ∧
      T2bAt build (L "[a]: /u\n===\n") := by
  decide +kernel

theorem t2b_witness_defs_in_list :
    flatForest (build (L "- > [b]:\n  ===\n  > -\n")) =
        [(.list false, 0, 21, 1), (.item, 0, 21, 1), (.quote, 2, 21, 1), (.para, 19, 21, 0)] ∧
      T2bAt build (L "- > [b]:\n  ===\n  > -\n") := by
  decide +kernel

theorem t2b_witness_para_then_quote :
    flatForest (build (L "a\n> b\n")) = [(.para, 0, 2, 0), (.quote, 2, 6, 1), (.para, 4, 6, 0)] ∧
      T2bAt build (L "a\n> b\n") := by
  decide +kernel

theorem t2b_witness_list_without_open_item :
    flatForest (build (L "-\n\nx\n")) = [(.list false, 0, 2, 1), (.item, 0, 2, 0), (.para, 3, 5, 0)] ∧
      T2bAt build (L "-\n\nx\n") := by
  decide +kernel

theorem t2b_witness_item_then_paragraph :
    flatForest (build (L "- a\n\nb\n")) = [(.list false, 0, 4, 1), (.item, 0, 4, 1), (.para, 2, 4, 0), (.para, 5, 7, 0)] ∧
      T2bAt build (L "- a\n\nb\n") := by
  decide +kernel

theorem t2b_witness_loose_list :
    flatForest (build (L "- a\n\n- b\n")) =
        [(.list false, 0, 9, 2), (.item, 0, 4, 1), (.para, 2, 4, 0), (.item, 5, 9, 1), (.para, 7, 9, 0)] ∧
      T2bAt build (L "- a\n\n- b\n") := by
  decide +kernel

theorem t2b_witness_nested_list :
    flatForest (build (L "- a\n  - b\n\nc\n")) =
        [(.list false, 0, 10, 1), (.item, 0, 10, 2), (.para, 2, 4, 0), (.list false, 6, 10, 1), (.item, 6, 10, 1),
          (.para, 8, 10, 0), (.para, 11, 13, 0)] ∧
      T2bAt build (L "- a\n  - b\n\nc\n") := by
  decide +kernel

theorem t2b_witness_item_in_quote :
    flatForest (build (L "> - a\n>\n> b\n")) =
        [(.quote, 0, 12, 2), (.list false, 2, 6, 1), (.item, 2, 6, 1), (.para, 4, 6, 0), (.para, 10, 12, 0)] ∧
      T2bAt build (L "> - a\n>\n> b\n") ∧ contentAt (L "> - a\n>\n> b\n") 0 1 = true ∧
      contentAt (L "> - a\n>\n> b\n") 2 1 = false := by
  decide +kernel

theorem t2b_witness_defs_in_item :
    flatForest (build (L "- a\n\n  [x]: /u\n\nb\n")) =
        [(.list false, 0, 15, 1), (.item, 0, 15, 1), (.para, 2, 4, 0), (.para, 16, 18, 0)] ∧
      T2bAt build (L "- a\n\n  [x]: /u\n\nb\n") := by
  decide +kernel

theorem t2b_witness_fence_blank_in_item :
    flatForest (build (L "- ```\n  a\n\nb\n")) =
        [(.list false, 0, 11, 1), (.item, 0, 11, 1), (.fence, 2, 11, 0), (.para, 11, 13, 0)] ∧
      T2bAt build (L "- ```\n  a\n\nb\n") ∧ isBlank (textOf (L "- ```\n  a\n\nb\n") 2) = true ∧
      contentAt (L "- ```\n  a\n\nb\n") 1 2 = true := by
  decide +kernel

theorem t2b_witness_empty_atx :
    flatForest (build (L "#  ")) = [(.heading 1, 0, 3, 0)] ∧ T2bAt build (L "#  ") ∧
      flatForest (build (L "# ")) = [(.heading 1, 0, 2, 0)] ∧ T2bAt build (L "# ") ∧
      KindRule (L "#  ") (.heading 1) 0 0 ∧ KindRule (L "# ") (.heading 1) 0 0 := by
  decide +kernel

theorem t2b_witness_setext_after_defs :
    flatForest (build (L "[a]: /u\nb\n===\n")) = [(.defs, 0, 8, 0), (.heading 1, 8, 14, 0)] ∧
      T2bAt build (L "[a]: /u\nb\n===\n") ∧
      (∃ k₀ < 2, Run (L "[a]: /u\nb\n===\n") .para k₀ 1 ∧ defsCount (L "[a]: /u\nb\n===\n") k₀ 1 < 2 - k₀ ∧
        1 = k₀ + defsCount (L "[a]: /u\nb\n===\n") k₀ 1 ∧ underline (textOf (L "[a]: /u\nb\n===\n") 2)) := by
  decide +kernel

theorem t2b_witness_quote_lazy_list_rule :
    flatForest (build (L "> a\nb\n- c\n- d\n\ne\n***\n")) =
        [(.quote, 0, 6, 1), (.para, 2, 6, 0), (.list false, 6, 14, 2), (.item, 6, 10, 1), (.para, 8, 10, 0),
          (.item, 10, 14, 1), (.para, 12, 14, 0), (.para, 15, 17, 0), (.rule, 17, 21, 0)] ∧
      T2bAt build (L "> a\nb\n- c\n- d\n\ne\n***\n") := by
  decide +kernel

theorem t2b_witness_fences :
    flatForest (build (L "```\nx\n```\n~~~\ny\n\n")) = [(.fence, 0, 10, 0), (.fence, 10, 17, 0)] ∧
      T2bAt build (L "```\nx\n```\n~~~\ny\n\n") := by
  decide +kernel

theorem t2b_witness_indented :
    flatForest (build (L "    a\n\n    b\n\nc\n")) = [(.indented, 0, 13, 0), (.para, 14, 16, 0)] ∧
      T2bAt build (L "    a\n\n    b\n\nc\n") := by
  decide +kernel

theorem t2b_witness_math :
    flatForest (build (L "$$x$$\n$$\nx\n$$\n$$\ny\n")) =
        [(.math true, 0, 6, 0), (.math true, 6, 14, 0), (.math false, 14, 19, 0)] ∧
      T2bAt build (L "$$x$$\n$$\nx\n$$\n$$\ny\n") ∧
      oneLineMath (textOf (L "$$x$$\n$$\nx\n$$\n$$\ny\n") 0) ∧
      Run (L "$$x$$\n$$\nx\n$$\n$$\ny\n") .math 1 2 ∧ Run (L "$$x$$\n$$\nx\n$$\n$$\ny\n") .math 4 5 := by
  decide +kernel

theorem t2b_witness_html :
    flatForest (build (L "<!-- c -->\n<div>\na\n\n<!--\nb\n-->\n")) =
        [(.html, 0, 11, 0), (.html, 11, 19, 0), (.html, 20, 31, 0)] ∧
      T2bAt build (L "<!-- c -->\n<div>\na\n\n<!--\nb\n-->\n") ∧
      oneLineHtml (textOf (L "<!-- c -->\n<div>\na\n\n<!--\nb\n-->\n") 0) ∧
      Run (L "<!-- c -->\n<div>\na\n\n<!--\nb\n-->\n") .html 1 2 ∧
      Run (L "<!-- c -->\n<div>\na\n\n<!--\nb\n-->\n") .html 4 5 := by
  decide +kernel

theorem t2b_wrong_list_own_stop_fails :
    flatForest (W.build .listOwnStop (L "-\n\nx\n")) = [(.list false, 0, 3, 1), (.item, 0, 2, 0), (.para, 3, 5, 0)] ∧
      (∀ t ∈ W.build .listOwnStop (L "-\n\nx\n"), AlignedAt (L "-\n\nx\n") t) ∧
      CoveredAt (W.build .listOwnStop) (L "-\n\nx\n") ∧ ¬ KindRules (W.build .listOwnStop) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h (L "-\n\nx\n")
  revert this
  decide +kernel

theorem t2b_wrong_para_keeps_blank_fails :
    flatForest (W.build .paraKeepsBlank (L "a\n\nb\n")) = [(.para, 0, 3, 0), (.para, 3, 5, 0)] ∧
      (∀ t ∈ W.build .paraKeepsBlank (L "a\n\nb\n"), AlignedAt (L "a\n\nb\n") t) ∧
      CoveredAt (W.build .paraKeepsBlank) (L "a\n\nb\n") ∧ ¬ KindRules (W.build .paraKeepsBlank) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h (L "a\n\nb\n")
  revert this
  decide +kernel

theorem t2b_wrong_indented_keeps_blank_fails :
    flatForest (W.build .indentedKeepsBlank (L "    a\n\n    b\n\nc\n")) = [(.indented, 0, 16, 0), (.para, 14, 16, 0)] ∧
      ¬ KindRules (W.build .indentedKeepsBlank) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h (L "    a\n\n    b\n\nc\n")
  revert this
  decide +kernel

theorem t2b_wrong_heading_over_defs_fails :
    flatForest (W.build .headingOverDefs (L "[a]: /u\nb\n===\n")) = [(.heading 1, 0, 14, 0)] ∧
      (∀ t ∈ W.build .headingOverDefs (L "[a]: /u\nb\n===\n"), AlignedAt (L "[a]: /u\nb\n===\n") t) ∧
      CoveredAt (W.build .headingOverDefs) (L "[a]: /u\nb\n===\n") ∧ ¬ KindRules (W.build .headingOverDefs) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h (L "[a]: /u\nb\n===\n")
  revert this
  decide +kernel

theorem t2b_wrong_atx_content_fails :
    flatForest (W.build .atxContent (L "#  ")) = [(.heading 1, 3, 2, 0)] ∧
      flatForest (W.build .atxContent (L "# ")) = [(.heading 1, 2, 1, 0)] ∧ ¬ StartLeStop (W.build .atxContent) := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h (L "#  ")
  revert this
  decide +kernel

theorem t2b_wrong_no_snap_fails :
    flatForest (W.build .noSnap (L "  a\n")) = [(.para, 2, 4, 0)] ∧ ¬ LineAligned (W.build .noSnap) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h (L "  a\n")
  revert this
  decide +kernel

theorem t2b_wrong_drop_defs_fails :
    flatForest (W.build .dropDefs (L "[a]: /u\n")) = [] ∧ ¬ Covered (W.build .dropDefs) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have := h (L "[a]: /u\n")
  revert this
  decide +kernel

theorem t2b_wrong_item_keeps_blank_fails :
    flatForest (W.build .itemKeepsBlank (L "- a\n\nb\n")) =
        [(.list false, 0, 5, 1), (.item, 0, 5, 1), (.para, 2, 4, 0), (.para, 5, 7, 0)] ∧
      flatForest (W.build .itemKeepsBlank (L "> - a\n>\n> b\n")) =
        [(.quote, 0, 12, 2), (.list false, 2, 8, 1), (.item, 2, 8, 1), (.para, 4, 6, 0), (.para, 10, 12, 0)] ∧
      CoveredAt (W.build .itemKeepsBlank) (L "> - a\n>\n> b\n") ∧
      (∀ t ∈ W.build .itemKeepsBlank (L "> - a\n>\n> b\n"), KindAt (L "> - a\n>\n> b\n") t) ∧
      ¬ KindRules (W.build .itemKeepsBlank) ∧ ¬ ContainerRules (W.build .itemKeepsBlank) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_, fun h => ?_⟩
  · have := h (L "- a\n\nb\n")
    revert this
    decide +kernel
  · have := h (L "> - a\n>\n> b\n")
    revert this
    decide +kernel

theorem t2b_wrong_item_ignores_defs_fails :
    flatForest (W.build .itemIgnoresDefs (L "- a\n\n  [x]: /u\n\nb\n")) =
        [(.list false, 0, 4, 1), (.item, 0, 4, 1), (.para, 2, 4, 0), (.para, 16, 18, 0)] ∧
      ¬ Covered (W.build .itemIgnoresDefs) ∧
      CoveredAt (W.build .itemIgnoresDefs) (L "> - a\n>\n>   [x]: /u\n") ∧
      ¬ ContainersAt (L "> - a\n>\n>   [x]: /u\n") (W.build .itemIgnoresDefs (L "> - a\n>\n>   [x]: /u\n")) := by
  refine ⟨by decide +kernel, fun h => ?_, by decide +kernel, by decide +kernel⟩
  have := h (L "- a\n\n  [x]: /u\n\nb\n")
  revert this
  decide +kernel

theorem t2b_witness_nested_paragraphs :
    flatForest (build (L "> a\nb\n\n> c\n")) = [(.quote, 0, 6, 1), (.para, 2, 6, 0), (.quote, 7, 11, 1), (.para, 9, 11, 0)] ∧
      T2bAt build (L "> a\nb\n\n> c\n") ∧
      flatForest (build (L "- a\n\n  b\n\nc\n")) =
        [(.list false, 0, 9, 1), (.item, 0, 9, 2), (.para, 2, 4, 0), (.para, 7, 9, 0), (.para, 10, 12, 0)] ∧
      T2bAt build (L "- a\n\n  b\n\nc\n") ∧
      flatForest (build (L "- [x]: /u\n  a\n")) = [(.list false, 0, 14, 1), (.item, 0, 14, 1), (.para, 12, 14, 0)] ∧
      T2bAt build (L "- [x]: /u\n  a\n") := by
  decide +kernel

theorem t2b_witness_nested_headings_and_rule :
    flatForest (build (L "- a\n  ===\n")) = [(.list false, 0, 10, 1), (.item, 0, 10, 1), (.heading 1, 2, 10, 0)] ∧
      T2bAt build (L "- a\n  ===\n") ∧
      flatForest (build (L "- [x]: /u\n  b\n  ===\n")) =
        [(.list false, 0, 20, 1), (.item, 0, 20, 1), (.heading 1, 12, 20, 0)] ∧
      T2bAt build (L "- [x]: /u\n  b\n  ===\n") ∧
      flatForest (build (L "> # h\n> ***\n")) = [(.quote, 0, 12, 2), (.heading 1, 2, 6, 0), (.rule, 8, 12, 0)] ∧
      T2bAt build (L "> # h\n> ***\n") := by
  decide +kernel

theorem t2b_witness_nested_fences :
    flatForest (build (L "> ```\n> x\n> ```\n")) = [(.quote, 0, 16, 1), (.fence, 2, 16, 0)] ∧
      T2bAt build (L "> ```\n> x\n> ```\n") ∧
      flatForest (build (L "> ```\n>\n\nb\n")) = [(.quote, 0, 8, 1), (.fence, 2, 8, 0), (.para, 9, 11, 0)] ∧
      T2bAt build (L "> ```\n>\n\nb\n") ∧
      flatForest (build (L "- ```\n  a\n  ```\n\n")) = [(.list false, 0, 16, 1), (.item, 0, 16, 1), (.fence, 2, 16, 0)] ∧
      T2bAt build (L "- ```\n  a\n  ```\n\n") := by
  decide +kernel

theorem t2b_witness_nested_indented :
    flatForest (build (L ">     a\n>\n>     b\n>\nc\n")) = [(.quote, 0, 20, 1), (.indented, 6, 18, 0), (.para, 20, 22, 0)] ∧
      T2bAt build (L ">     a\n>\n>     b\n>\nc\n") ∧ contentAt (L ">     a\n>\n>     b\n>\nc\n") 1 3 = false ∧
      contentAt (L ">     a\n>\n>     b\n>\nc\n") 0 3 = true := by
  decide +kernel

theorem t2b_witness_nested_math_and_html :
    flatForest (build (L "- $$\n  x\n  $$\n- $$y$$\n")) =
        [(.list false, 0, 22, 2), (.item, 0, 14, 1), (.math true, 2, 14, 0), (.item, 14, 22, 1), (.math true, 16, 22, 0)] ∧
      T2bAt build (L "- $$\n  x\n  $$\n- $$y$$\n") ∧
      flatForest (build (L "> $$\n> x\nb\n")) = [(.quote, 0, 9, 1), (.math false, 2, 9, 0), (.para, 9, 11, 0)] ∧
      T2bAt build (L "> $$\n> x\nb\n") ∧
      flatForest (build (L "> <div>\n> a\n>\nb\n")) = [(.quote, 0, 14, 1), (.html, 2, 12, 0), (.para, 14, 16, 0)] ∧
      T2bAt build (L "> <div>\n> a\n>\nb\n") ∧
      flatForest (build (L "> <!--\n> b\n> -->\n>\n")) = [(.quote, 0, 19, 1), (.html, 2, 17, 0)] ∧
      T2bAt build (L "> <!--\n> b\n> -->\n>\n") ∧
      flatForest (build (L "- <!-- c -->\n")) = [(.list false, 0, 13, 1), (.item, 0, 13, 1), (.html, 2, 13, 0)] ∧
      T2bAt build (L "- <!-- c -->\n") := by
  decide +kernel

theorem t2b_wrong_nested_para_keeps_blank_fails :
    flatForest (W.build .nestedParaKeepsBlank (L "- a\n\n  [x]: /u\n\nb\n")) =
        [(.list false, 0, 15, 1), (.item, 0, 15, 1), (.para, 2, 5, 0), (.para, 16, 18, 0)] ∧
      CoveredAt (W.build .nestedParaKeepsBlank) (L "- a\n\n  [x]: /u\n\nb\n") ∧
      (∀ t ∈ W.build .nestedParaKeepsBlank (L "- a\n\n  [x]: /u\n\nb\n"), KindAt (L "- a\n\n  [x]: /u\n\nb\n") t) ∧
      ContainersAt (L "- a\n\n  [x]: /u\n\nb\n") (W.build .nestedParaKeepsBlank (L "- a\n\n  [x]: /u\n\nb\n")) ∧
      ¬ LeafRules (W.build .nestedParaKeepsBlank) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h (L "- a\n\n  [x]: /u\n\nb\n")
  revert this
  decide +kernel

end AnthologyParse.Model
