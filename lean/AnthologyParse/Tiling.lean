import AnthologyParse.Build
import AnthologyParse.Document

namespace AnthologyParse.Model

inductive Fits : Nat → Nat → List Tree → Prop
  | nil {lo hi : Nat} : Fits lo hi []
  | cons {lo hi s e : Nat} {t : Tag} {cs ts : List Tree} {ls : List LineSpan} :
      lo ≤ s → s < e → Fits s e cs → e ≤ hi → Fits e hi ts → Fits lo hi (.mk t s e cs ls :: ts)

def TreeOK : Tree → Prop
  | .mk _ s e cs _ => s < e ∧ Fits s e cs

theorem Fits.mono {lo lo' hi hi' : Nat} {ts : List Tree} (h : Fits lo hi ts) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    Fits lo' hi' ts := by
  induction h generalizing lo' with
  | nil => exact .nil
  | cons h1 h2 h3 h4 _ _ ih => exact .cons (by omega) h2 h3 (by omega) (ih (Nat.le_refl _) hh)

theorem Fits.push {lo m hi : Nat} {ts : List Tree} {t : Tree} (h : Fits lo m ts) (hm : m ≤ t.start)
    (hl : lo ≤ t.start) (ht : TreeOK t) (he : t.stop ≤ hi) : Fits lo hi (ts ++ [t]) := by
  have hlt : t.start < t.stop := by obtain ⟨tg, s, e, cs, ls⟩ := t; exact ht.1
  induction h with
  | nil =>
    obtain ⟨tg, s, e, cs, ls⟩ := t
    exact .cons hl ht.1 ht.2 he .nil
  | cons h1 h2 h3 h4 _ _ ih => exact .cons h1 h2 h3 (by omega) (ih (by omega) (by omega))

theorem Fits.last {lo hi : Nat} {ts : List Tree} {t : Tree} (h : Fits lo hi ts) (hl : ts.getLast? = some t) :
    lo < t.stop ∧ t.stop ≤ hi ∧ Fits lo t.stop ts := by
  induction h with
  | nil => simp at hl
  | @cons lo hi s e tg cs ts ls h1 h2 h3 h4 h5 _ ih =>
    cases ts with
    | nil =>
      simp at hl; subst hl
      exact ⟨by simp [Tree.stop]; omega, h4, .cons h1 h2 h3 (Nat.le_refl _) .nil⟩
    | cons u us =>
      have h' : (u :: us).getLast? = some t := by simpa [List.getLast?_cons_cons] using hl
      obtain ⟨b1, b2, b3⟩ := ih h'
      exact ⟨by omega, b2, .cons h1 h2 h3 (by omega) b3⟩

theorem Fits.one {lo hi : Nat} {t : Tree} (h : TreeOK t) (h1 : lo ≤ t.start) (h2 : t.stop ≤ hi) : Fits lo hi [t] := by
  obtain ⟨tg, s, e, cs, ls⟩ := t
  exact .cons h1 h.1 h.2 h2 .nil

theorem TreeOK.snap {t : Tree} {l : Nat} (h : TreeOK t) (hl : l ≤ t.start) : TreeOK (t.snap l) := by
  obtain ⟨tg, s, e, cs, ls⟩ := t
  obtain ⟨h1, h2⟩ := h
  simp only [Tree.start] at hl
  exact ⟨by omega, Fits.mono h2 hl (Nat.le_refl _)⟩

def LinesOK : Nat → Nat → List PLine → Prop
  | _, _, [] => True
  | lo, hi, l :: ls => lo ≤ l.lstart ∧ l.lstart ≤ l.start ∧ l.start < l.stop ∧ l.stop ≤ hi ∧ LinesOK l.stop hi ls

theorem LinesOK.mono : ∀ {lo lo' hi hi' : Nat} {ls : List PLine}, LinesOK lo hi ls → lo' ≤ lo → hi ≤ hi' →
    LinesOK lo' hi' ls
  | _, _, _, _, [], _, _, _ => trivial
  | _, _, _, _, _ :: _, ⟨h1, h2, h3, h4, h5⟩, hl, hh => ⟨by omega, h2, h3, by omega, LinesOK.mono h5 (Nat.le_refl _) hh⟩

theorem LinesOK.mem : ∀ {lo hi : Nat} {ls : List PLine} {l : PLine}, LinesOK lo hi ls → l ∈ ls →
    lo ≤ l.lstart ∧ l.lstart ≤ l.start ∧ l.start < l.stop ∧ l.stop ≤ hi
  | _, _, [], _, _, h => by simp at h
  | _, _, _ :: _, _, ⟨h1, h2, h3, h4, h5⟩, h => by
    rcases List.mem_cons.mp h with e | e
    · subst e; exact ⟨h1, h2, h3, h4⟩
    · have := LinesOK.mem h5 e; exact ⟨by omega, this.2⟩

theorem LinesOK.append_one : ∀ {lo m hi : Nat} {ls : List PLine} {l : PLine}, LinesOK lo m ls →
    m ≤ l.lstart → lo ≤ l.lstart → l.lstart ≤ l.start → l.start < l.stop → l.stop ≤ hi → LinesOK lo hi (ls ++ [l])
  | _, _, _, [], _, _, _, h1, h2, h3, h4 => ⟨h1, h2, h3, h4, trivial⟩
  | _, _, _, _ :: _, _, ⟨a1, a2, a3, a4, a5⟩, hm, _, h2, h3, h4 =>
    ⟨a1, a2, a3, by omega, LinesOK.append_one a5 hm (by omega) h2 h3 h4⟩

theorem LinesOK.drop : ∀ (d : Nat) {lo hi : Nat} {ls : List PLine}, LinesOK lo hi ls →
    ∀ p, ls[d - 1]? = some p → 0 < d → LinesOK p.stop hi (ls.drop d)
  | 0, _, _, _, _, _, _, h => by omega
  | 1, _, _, _ :: _, ⟨_, _, _, _, h5⟩, _, hp, _ => by simp at hp; subst hp; simpa using h5
  | d + 2, _, _, _ :: ls, ⟨_, _, _, _, h5⟩, p, hp, _ => by
    have := LinesOK.drop (d + 1) h5 p (by simpa using hp) (by omega)
    simpa using this
  | _ + 1, _, _, [], _, _, hp, _ => by simp at hp

theorem LinesOK.last_ge : ∀ {lo hi : Nat} {ls : List PLine} (h : ls ≠ []), LinesOK lo hi ls →
    lo < (ls.getLast h).stop ∧ ∀ l ∈ ls, l.stop ≤ (ls.getLast h).stop
  | _, _, [], h, _ => absurd rfl h
  | _, _, [l], _, ⟨h1, h2, h3, _, _⟩ => by simp; omega
  | _, _, l :: u :: us, _, ⟨h1, h2, h3, _, h5⟩ => by
    obtain ⟨b1, b2⟩ := LinesOK.last_ge (List.cons_ne_nil u us) h5
    rw [List.getLast_cons (List.cons_ne_nil u us)]
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · exact b2 x e

def KindOK (n : Node) (hi : Nat) : Prop :=
  match n.kind with
  | .para lines => lines ≠ [] ∧ LinesOK n.lstart hi lines ∧ ∀ l ∈ lines, n.start ≤ l.start
  | .indented last _ _ => n.start < last ∧ last ≤ hi
  | .item last => n.start < last ∧ last ≤ hi
  | _ => True

theorem KindOK.mono {n : Node} {a b : Nat} (h : KindOK n a) (hab : a ≤ b) : KindOK n b := by
  unfold KindOK at *
  split <;> simp_all
  · exact LinesOK.mono h.2.1 (Nat.le_refl _) hab
  · omega
  · omega

def NodeOK (n : Node) (hi : Nat) : Prop := n.lstart ≤ n.start ∧ n.start < n.stop ∧ KindOK n hi

def Below (out : List Tree) (n : Node) : List Node → Prop
  | [] => Fits 0 n.lstart out
  | p :: ps => p.start ≤ n.start ∧ Fits p.start n.start p.children ∧ Below out p ps

def StackOK (F : Nat) (out : List Tree) : List Node → Prop
  | [] => Fits 0 F out
  | n :: ns => Fits n.start F n.children ∧ Below out n ns

theorem StackOK.mono {F G : Nat} {out : List Tree} {ns : List Node} (h : StackOK F out ns) (hfg : F ≤ G) :
    StackOK G out ns := by
  cases ns with
  | nil => exact Fits.mono h (Nat.le_refl _) hfg
  | cons n ns => exact ⟨Fits.mono h.1 (Nat.le_refl _) hfg, h.2⟩

def Ready (out : List Tree) (x l : Nat) : List Node → Prop
  | [] => Fits 0 l out ∧ l ≤ x
  | p :: ps => p.start ≤ x ∧ Fits p.start x p.children ∧ Below out p ps

theorem Ready.mono {out : List Tree} {x y l : Nat} {ns : List Node} (h : Ready out x l ns) (hxy : x ≤ y) :
    Ready out y l ns := by
  cases ns with
  | nil => exact ⟨h.1, by have := h.2; omega⟩
  | cons p ps => exact ⟨by have := h.1; omega, Fits.mono h.2.1 (Nat.le_refl _) hxy, h.2.2⟩

theorem Below.ready {out : List Tree} {n : Node} {ns : List Node} (h : Below out n ns) (hl : n.lstart ≤ n.start) :
    Ready out n.start n.lstart ns := by
  cases ns with
  | nil => exact ⟨h, hl⟩
  | cons p ps => exact h

theorem Below.congr {out : List Tree} {n n' : Node} {ns : List Node} (h : Below out n ns) (hs : n'.start = n.start)
    (hl : n'.lstart = n.lstart) : Below out n' ns := by
  cases ns <;> simp_all [Below]

theorem attach_ok {out : List Tree} {ns : List Node} {t : Tree} {l F : Nat} (hr : Ready out t.start l ns)
    (ht : TreeOK t) (hF : t.stop ≤ F) : StackOK F (Bld.attach t l ⟨ns, out⟩).out (Bld.attach t l ⟨ns, out⟩).stack := by
  cases ns with
  | nil =>
    simp only [Bld.attach, StackOK]
    have hs := TreeOK.snap ht hr.2
    cases t with
    | mk tg s e cs =>
      exact Fits.push (m := l) hr.1 (by simp [Tree.snap, Tree.start]) (by simp [Tree.snap, Tree.start]) hs
        (by simp [Tree.snap, Tree.stop] at hF ⊢; omega)
  | cons p ps =>
    simp only [Bld.attach, StackOK]
    obtain ⟨h1, h2, h3⟩ := hr
    have hlt : t.start < t.stop := by cases t; exact ht.1
    exact ⟨Fits.push h2 (Nat.le_refl _) h1 ht hF, Below.congr h3 rfl rfl⟩

theorem attach_stack (t : Tree) (l : Nat) (bl : Bld) :
    (bl.attach t l).stack.map (fun n => (n.kind, n.lstart, n.start, n.stop)) =
      bl.stack.map (fun n => (n.kind, n.lstart, n.start, n.stop)) := by
  unfold Bld.attach
  split <;> simp

theorem Ready.shift {out : List Tree} {x x' l l' : Nat} {ns : List Node} (h : Ready out x l ns) (hx : x ≤ x')
    (hl : l ≤ l') (hl' : l' ≤ x') : Ready out x' l' ns := by
  cases ns with
  | nil => exact ⟨Fits.mono h.1 (Nat.le_refl _) hl, hl'⟩
  | cons p ps => exact Ready.mono h hx

theorem Ready.stack {out : List Tree} {x l F : Nat} {ns : List Node} (h : Ready out x l ns) (hx : x ≤ F) :
    StackOK F out ns := by
  cases ns with
  | nil => exact Fits.mono h.1 (Nat.le_refl _) (by have := h.2; omega)
  | cons p ps => exact ⟨Fits.mono h.2.1 (Nat.le_refl _) hx, h.2.2⟩

theorem paraBlock_ok {bl : Bld} {setext : Option Nat} {le F lo : Nat} {rest : List PLine}
    (hlo : LinesOK lo F rest) (hle : le ≤ F)
    (hready : ∀ first, rest.head? = some first → Ready bl.out first.start first.lstart bl.stack)
    (hset : setext.isSome → ∀ l ∈ rest, l.stop ≤ le)
    (hempty : rest = [] → StackOK F bl.out bl.stack) :
    StackOK F (bl.paraBlock le setext rest).out (bl.paraBlock le setext rest).stack := by
  cases rest with
  | nil => exact hempty rfl
  | cons first rest =>
    have hrd := hready first rfl
    have hf := LinesOK.mem hlo (List.mem_cons_self)
    have hlast := LinesOK.last_ge (List.cons_ne_nil first rest) hlo
    have hlm := LinesOK.mem hlo (List.getLast_mem (List.cons_ne_nil first rest))
    obtain ⟨blst, blout⟩ := bl
    unfold Bld.paraBlock
    simp only
    apply attach_ok hrd
    · refine ⟨?_, .nil⟩
      split
      · have := hset (by simp_all) first List.mem_cons_self; omega
      · have := hlast.2 first List.mem_cons_self; omega
    · split
      · exact hle
      · exact hlm.2.2.2

theorem Below.head_congr {out : List Tree} {n m m' : Node} {ms : List Node} (h : Below out n (m :: ms))
    (hs : m'.start = m.start) (hl : m'.lstart = m.lstart) (hc : m'.children = m.children) :
    Below out n (m' :: ms) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hs]; exact h1, by rw [hs, hc]; exact h2, Below.congr h3 hs hl⟩

theorem bumpItem_fields (s : Nat) (n : Node) :
    (bumpItem s n).start = n.start ∧ (bumpItem s n).lstart = n.lstart ∧ (bumpItem s n).children = n.children ∧
      (bumpItem s n).stop = n.stop := by
  unfold bumpItem; split <;> simp

theorem paraRest_ok {out : List Tree} {ns : List Node} {n : Node} {lines : List PLine} {setext : Option Nat}
    {le F d : Nat} (hb : Below out n ns) (hl : n.lstart ≤ n.start) (hne : lines ≠ [])
    (hL : LinesOK n.lstart F lines) (hs : ∀ l ∈ lines, n.start ≤ l.start) (hle : le ≤ F)
    (hset : setext.isSome → ∀ l ∈ lines, l.stop ≤ le) :
    StackOK F (Bld.paraBlock le setext ⟨ns, out⟩ (lines.drop d)).out
      (Bld.paraBlock le setext ⟨ns, out⟩ (lines.drop d)).stack := by
  have hr0 := hb.ready hl
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil lines hne
  have hn0 := LinesOK.mem hL hl0
  have hsF : n.start ≤ F := by have := hs l0 hl0; omega
  have hmemd : ∀ l ∈ lines.drop d, l ∈ lines := fun l h => List.mem_of_mem_drop h
  have hset' : setext.isSome → ∀ l ∈ lines.drop d, l.stop ≤ le := fun h l hl => hset h l (hmemd l hl)
  have hlo : LinesOK 0 F (lines.drop d) := by
    by_cases h0 : d = 0
    · subst h0; exact LinesOK.mono (by simpa using hL) (Nat.zero_le _) (Nat.le_refl _)
    · match hp : lines[d - 1]? with
      | some p => exact (LinesOK.drop d hL p hp (by omega)).mono (Nat.zero_le _) (Nat.le_refl _)
      | none =>
        have : lines.length ≤ d - 1 := by simpa using hp
        rw [List.drop_of_length_le (by omega)]; trivial
  apply paraBlock_ok hlo hle _ hset'
  · intro _; exact Ready.stack hr0 hsF
  · intro first hf
    have hfm : first ∈ lines := hmemd first (List.mem_of_head? hf)
    have := LinesOK.mem hL hfm
    exact Ready.shift hr0 (hs first hfm) this.1 this.2.1

theorem paragraph_ok {out : List Tree} {ns : List Node} {n : Node} {lines : List PLine} {setext : Option Nat}
    {le F : Nat} (hb : Below out n ns) (hl : n.lstart ≤ n.start) (hne : lines ≠ [])
    (hL : LinesOK n.lstart F lines) (hs : ∀ l ∈ lines, n.start ≤ l.start) (hle : le ≤ F)
    (hset : setext.isSome → ∀ l ∈ lines, l.stop ≤ le) :
    StackOK F (Bld.paragraph le n lines setext ⟨ns, out⟩).out (Bld.paragraph le n lines setext ⟨ns, out⟩).stack := by
  have hr0 := hb.ready hl
  unfold Bld.paragraph
  simp only
  generalize definitionLines (lines.map (·.text)) = d
  have hmemd : ∀ l ∈ lines.drop d, l ∈ lines := fun l h => List.mem_of_mem_drop h
  have hset' : setext.isSome → ∀ l ∈ lines.drop d, l.stop ≤ le := fun h l hl => hset h l (hmemd l hl)
  unfold Bld.defsBlock
  simp only
  split
  · rename_i last hp
    have hlm : last ∈ lines := List.mem_of_getElem? hp
    have hlast := LinesOK.mem hL hlm
    split
    · rename_i hpos
      have ha := attach_ok (out := out) (ns := []) (t := .mk .defs n.start last.stop []) (l := n.lstart)
        (F := last.stop) hr0 ⟨by have := hs last hlm; omega, .nil⟩ (Nat.le_refl _)
      have hlo := LinesOK.drop d hL last hp hpos
      apply paraBlock_ok hlo hle _ hset'
      · intro _; exact StackOK.mono ha hlast.2.2.2
      · intro first hf
        cases hr : lines.drop d with
        | nil => rw [hr] at hf; cases hf
        | cons x xs =>
          rw [hr] at hf hlo; cases hf
          exact ⟨Fits.mono ha (Nat.le_refl _) hlo.1, hlo.2.1⟩
    · exact paraRest_ok hb hl hne hL hs hle hset
  · rename_i m ms _ _
    split
    · exact paraRest_ok (Below.head_congr hb (bumpItem_fields _ m).1 (bumpItem_fields _ m).2.1
        (bumpItem_fields _ m).2.2.1) hl hne hL hs hle hset
    · exact paraRest_ok hb hl hne hL hs hle hset
  · exact paraRest_ok hb hl hne hL hs hle hset

theorem closeTop_ok {out : List Tree} {n : Node} {ns : List Node} {F F' : Nat}
    (hc : Fits n.start F n.children) (hb : Below out n ns) (hn : NodeOK n F') (hF : F ≤ n.stop)
    (hF' : n.stop ≤ F') :
    StackOK F' (Bld.closeTop ⟨n :: ns, out⟩).out (Bld.closeTop ⟨n :: ns, out⟩).stack := by
  obtain ⟨hl, hlt, hk⟩ := hn
  have hr := hb.ready hl
  unfold Bld.closeTop
  simp only
  unfold KindOK at hk
  split <;> rename_i hkind <;> rw [hkind] at hk <;> simp only at hk
  · exact paragraph_ok hb hl hk.1 hk.2.1 hk.2.2 (by omega) (by simp)
  · exact attach_ok hr ⟨hlt, Fits.mono hc (Nat.le_refl _) hF⟩ hF'
  · cases hlc : n.children.getLast? with
    | none =>
      have : n.children = [] := by simpa using hlc
      simp only [Option.map_none, Option.getD_none]
      exact attach_ok hr ⟨hlt, by rw [this]; exact .nil⟩ hF'
    | some t =>
      obtain ⟨h1, h2, h3⟩ := Fits.last hc hlc
      simp only [Option.map_some, Option.getD_some]
      exact attach_ok hr ⟨h1, h3⟩ (show t.stop ≤ F' by omega)
  · cases hlc : n.children.getLast? with
    | none =>
      have : n.children = [] := by simpa using hlc
      simp only [Option.map_none, Option.getD_none, Nat.max_self]
      exact attach_ok hr ⟨hk.1, by rw [this]; exact .nil⟩ hk.2
    | some t =>
      obtain ⟨h1, h2, h3⟩ := Fits.last hc hlc
      simp only [Option.map_some, Option.getD_some]
      exact attach_ok hr ⟨Nat.lt_of_lt_of_le hk.1 (Nat.le_max_left _ _),
        Fits.mono h3 (Nat.le_refl _) (Nat.le_max_right _ _)⟩ (Nat.max_le.mpr ⟨hk.2, show t.stop ≤ F' by omega⟩)
  · exact attach_ok hr ⟨hlt, .nil⟩ hF'
  · exact attach_ok hr ⟨hk.1, .nil⟩ hk.2
  · exact attach_ok hr ⟨hlt, .nil⟩ hF'
  · exact attach_ok hr ⟨hlt, .nil⟩ hF'

end AnthologyParse.Model
