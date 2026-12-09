import AnthologyParse.Corr

namespace AnthologyParse.Model

def paraDefs (lines : List PLine) : Defs := (lines.map PLine.text).foldl Defs.feed .start

def nodeAbs (n : Node) : AItem :=
  match n.kind with
  | .quote => .q
  | .list o => .l o
  | .item _ => .i
  | .para lines => .para (paraDefs lines)
  | .fence _ => .fence
  | .indented _ _ _ => .indented
  | .math _ _ => .math
  | .html => .html

def stackAbs (bl : Bld) : List AItem := bl.stack.map nodeAbs

theorem stackAbs_attach (t : Tree) (ls : Nat) (bl : Bld) : stackAbs (bl.attach t ls) = stackAbs bl := by
  unfold Bld.attach stackAbs
  split <;> simp_all [nodeAbs]

theorem stackAbs_mapTop (f : Node → Node) (hf : ∀ n, nodeAbs (f n) = nodeAbs n) (bl : Bld) :
    stackAbs (bl.mapTop f) = stackAbs bl := by
  unfold Bld.mapTop stackAbs
  split <;> simp_all

theorem nodeAbs_bumpItem (s : Nat) (n : Node) : nodeAbs (bumpItem s n) = nodeAbs n := by
  unfold bumpItem
  split <;> simp_all [nodeAbs]

theorem stackAbs_defsBlock (n : Node) (lines : List PLine) (d : Nat) (bl : Bld) :
    stackAbs (bl.defsBlock n lines d) = stackAbs bl := by
  unfold Bld.defsBlock
  split
  · split
    · exact stackAbs_attach _ _ _
    · rfl
  · split
    · exact stackAbs_mapTop _ (nodeAbs_bumpItem _) _
    · rfl
  · rfl

theorem stackAbs_paraBlock (le : Nat) (s : Option Nat) (bl : Bld) (lines : List PLine) :
    stackAbs (bl.paraBlock le s lines) = stackAbs bl := by
  unfold Bld.paraBlock
  split
  · rfl
  · exact stackAbs_attach _ _ _

theorem stackAbs_paragraph (le : Nat) (n : Node) (lines : List PLine) (s : Option Nat) (bl : Bld) :
    stackAbs (bl.paragraph le n lines s) = stackAbs bl := by
  unfold Bld.paragraph
  rw [stackAbs_paraBlock, stackAbs_defsBlock]

theorem stackAbs_closeTop (bl : Bld) : stackAbs bl.closeTop = (stackAbs bl).tail := by
  unfold Bld.closeTop
  split
  · rename_i h
    simp [stackAbs, h]
  · rename_i n ns h
    have hs : stackAbs bl = nodeAbs n :: stackAbs ⟨ns, bl.out⟩ := by simp [stackAbs, h]
    rw [hs, List.tail_cons]
    split <;> first | exact stackAbs_paragraph _ _ _ _ _ | exact stackAbs_attach _ _ _

theorem stackAbs_closeLine (le : Nat) (bl : Bld) : stackAbs (bl.closeLine le) = (stackAbs bl).tail := by
  unfold Bld.closeLine
  rw [stackAbs_closeTop, stackAbs_mapTop (fun n => { n with stop := le }) (fun _ => rfl)]

theorem stackAbs_push (c : Ctx) (k : Kind) (p : Nat) (bl : Bld) :
    stackAbs (bl.push c k p) = nodeAbs ⟨k, c.ls, c.ls + p, c.le, []⟩ :: stackAbs bl := rfl

theorem stackAbs_setext (le level : Nat) (bl : Bld) : stackAbs (bl.setext le level) = (stackAbs bl).tail := by
  unfold Bld.setext
  split
  · rename_i h
    simp [stackAbs, h]
  · rename_i n ns h
    have hs : stackAbs bl = nodeAbs n :: stackAbs ⟨ns, bl.out⟩ := by simp [stackAbs, h]
    rw [hs, List.tail_cons]
    split
    · exact stackAbs_paragraph _ _ _ _ _
    · rfl

theorem paraDefs_append (lines : List PLine) (l : PLine) : paraDefs (lines ++ [l]) = (paraDefs lines).feed l.text := by
  simp [paraDefs, List.foldl_append]

theorem nodeAbs_addLine (l : PLine) (n : Node) :
    nodeAbs (addLine l n) = match nodeAbs n with
      | .para d => .para (d.feed l.text)
      | x => x := by
  unfold addLine
  cases hk : n.kind <;> simp [nodeAbs, hk, paraDefs_append]

theorem stackAbs_addLine (l : PLine) (bl : Bld) : stackAbs (bl.mapTop (addLine l)) = feedTop l.text (stackAbs bl) := by
  unfold Bld.mapTop stackAbs
  split
  · rename_i h
    simp [h, feedTop]
  · rename_i n ns h
    simp only [h, List.map_cons, nodeAbs_addLine]
    cases nodeAbs n <;> rfl

theorem apply_abs (c : Ctx) (bl : Bld) (e : Event) :
    stackAbs (bl.apply c e) = absApply c.b (stackAbs bl) e := by
  cases e with
  | close => exact stackAbs_closeTop bl
  | quote p => exact stackAbs_push c _ p bl
  | list p o => exact stackAbs_push c _ p bl
  | item p a s => exact stackAbs_push c _ p bl
  | para p q => simp [Bld.apply, stackAbs_push, nodeAbs, absApply, paraDefs]
  | paraLine p q => exact stackAbs_addLine _ bl
  | setext level => exact stackAbs_setext _ _ bl
  | atx p level s e => exact stackAbs_attach _ _ bl
  | rule p => exact stackAbs_attach _ _ bl
  | fence p info => exact stackAbs_push c _ p bl
  | code p q lo sh =>
    exact stackAbs_mapTop _ (fun n => by unfold codeLine; split <;> (try split) <;> simp_all [nodeAbs]) bl
  | blank =>
    exact stackAbs_mapTop _ (fun n => by unfold blankCodeLine; split <;> simp_all [nodeAbs]) bl
  | fenceEnd => exact stackAbs_closeLine _ bl
  | indented p q lo => exact stackAbs_push c _ p bl
  | math p => exact stackAbs_push c _ p bl
  | mathLine p q lo =>
    exact stackAbs_mapTop _ (fun n => by unfold mathLine; split <;> simp_all [nodeAbs]) bl
  | mathEnd p =>
    show stackAbs ((bl.mapTop closeMath).closeLine c.le) = _
    rw [stackAbs_closeLine, stackAbs_mapTop _ (fun n => by unfold closeMath; split <;> simp_all [nodeAbs])]
    rfl
  | html p => exact stackAbs_push c _ p bl
  | htmlEnd => exact stackAbs_closeLine _ bl

theorem applyAll_abs (c : Ctx) : ∀ (bl : Bld) (evs : List Event),
    stackAbs (bl.applyAll c evs) = absAll c.b (stackAbs bl) evs
  | _, [] => rfl
  | bl, e :: evs => by
    simp only [Bld.applyAll, List.foldl_cons] at *
    have := applyAll_abs c (bl.apply c e) evs
    simp only [Bld.applyAll, absAll] at this
    rw [this, apply_abs]
    rfl

theorem stackAbs_endLine (le : Nat) (bl : Bld) : stackAbs (bl.endLine le) = stackAbs bl := by
  simp [stackAbs, Bld.endLine, List.map_map, Function.comp_def, nodeAbs]

theorem buildFrom_corr : ∀ (lines : List (List Char)) (st : State) (bl : Bld) (pos : Nat),
    stackAbs bl = absOf st →
      stackAbs (buildFrom st bl pos lines) = absOf (lines.foldl (fun s l => step s (lineText l)) st)
  | [], _, _, _, h => h
  | line :: rest, st, bl, pos, h => by
    simp only [buildFrom, List.foldl_cons]
    apply buildFrom_corr rest
    rw [stackAbs_endLine, applyAll_abs, h, advance_corr]

theorem build_stack_corr (lines : List (List Char)) :
    stackAbs (buildFrom State.init ⟨[], []⟩ 0 lines) = absOf (lines.foldl (fun s l => step s (lineText l)) State.init) :=
  buildFrom_corr lines _ _ _ rfl

end AnthologyParse.Model
