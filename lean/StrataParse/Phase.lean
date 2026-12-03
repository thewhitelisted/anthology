import StrataParse.Tiling

namespace StrataParse.Model

def Same (m m' : Node) : Prop := m.kind = m'.kind ∧ m.lstart = m'.lstart ∧ m.start = m'.start ∧ m.stop = m'.stop

def SameAll (a b : List Node) : Prop := ∀ m ∈ a, ∃ m' ∈ b, Same m m'

theorem SameAll.trans {a b c : List Node} (h1 : SameAll a b) (h2 : SameAll b c) : SameAll a c := by
  intro m hm
  obtain ⟨m', hm', s1⟩ := h1 m hm
  obtain ⟨m'', hm'', s2⟩ := h2 m' hm'
  exact ⟨m'', hm'', s1.1.trans s2.1, s1.2.1.trans s2.2.1, s1.2.2.1.trans s2.2.2.1, s1.2.2.2.trans s2.2.2.2⟩

theorem SameAll.refl (a : List Node) : SameAll a a := fun m hm => ⟨m, hm, rfl, rfl, rfl, rfl⟩

theorem attach_same (t : Tree) (l : Nat) (bl : Bld) : SameAll (bl.attach t l).stack bl.stack := by
  unfold Bld.attach
  split
  · exact SameAll.refl _
  · rename_i n ns out
    intro m hm
    rcases List.mem_cons.mp hm with e | e
    · subst e; exact ⟨n, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    · exact ⟨m, List.mem_cons_of_mem _ e, rfl, rfl, rfl, rfl⟩

theorem paragraph_same (le : Nat) (n : Node) (lines : List PLine) (st : Option Nat) (bl : Bld) :
    SameAll (bl.paragraph le n lines st).stack bl.stack := by
  unfold Bld.paragraph Bld.paraBlock Bld.defsBlock
  simp only
  split <;> split <;> (try split) <;> (try split) <;>
    first
    | exact SameAll.refl _
    | exact attach_same _ _ _
    | exact (attach_same _ _ _).trans (attach_same _ _ _)

theorem closeTop_same (n : Node) (ns : List Node) (out : List Tree) :
    SameAll (Bld.closeTop ⟨n :: ns, out⟩).stack ns := by
  unfold Bld.closeTop
  simp only
  split
  · exact paragraph_same _ _ _ _ _
  all_goals exact attach_same _ _ _

inductive Phase where
  | pre
  | opened (q : Nat)
  | sealed

def Phase.lo : Phase → Nat
  | .opened q => q
  | _ => 0

def Phase.openAt (n : Nat) (φ : Phase) (p : Nat) (φ' : Phase) : Option Phase :=
  if φ.lo ≤ p ∧ p < n then some φ' else none

theorem Phase.openAt_some (n : Nat) (φ : Phase) (p : Nat) (ψ φ' : Phase) :
    φ.openAt n p ψ = some φ' ↔ (φ.lo ≤ p ∧ p < n) ∧ ψ = φ' := by
  unfold Phase.openAt
  split
  · simp_all
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro ⟨h1, _⟩
    exact h h1

def Phase.next (n : Nat) : Phase → Event → Option Phase
  | φ, .blank => some φ
  | φ, .mathLine _ _ => some φ
  | .sealed, _ => none
  | .pre, .close => some .pre
  | .pre, .code _ _ _ => some .sealed
  | .pre, .paraLine p _ => if p < n then some .sealed else none
  | .pre, .setext _ => some .sealed
  | _, .fenceEnd => some .sealed
  | _, .htmlEnd => some .sealed
  | _, .mathEnd _ => some .sealed
  | φ, .atx p _ _ _ => φ.openAt n p .sealed
  | φ, .rule p => φ.openAt n p .sealed
  | φ, .quote p => φ.openAt n p (.opened p)
  | φ, .list p _ => φ.openAt n p (.opened p)
  | φ, .item p _ _ => φ.openAt n p (.opened p)
  | φ, .para p _ => φ.openAt n p (.opened p)
  | φ, .fence p _ => φ.openAt n p (.opened p)
  | φ, .indented p _ => φ.openAt n p (.opened p)
  | φ, .math p => φ.openAt n p (.opened p)
  | φ, .html p => φ.openAt n p (.opened p)
  | φ, .limit p => φ.openAt n p (.opened p)
  | .opened _, _ => none

def Phase.run (n : Nat) : Phase → List Event → Option Phase
  | φ, [] => some φ
  | φ, e :: es => (φ.next n e).bind fun φ' => φ'.run n es

theorem Phase.run_append (n : Nat) : ∀ (φ : Phase) (xs ys : List Event),
    φ.run n (xs ++ ys) = (φ.run n xs).bind fun φ' => φ'.run n ys
  | φ, [], ys => by simp [Phase.run]
  | φ, x :: xs, ys => by
    simp only [List.cons_append, Phase.run]
    cases φ.next n x with
    | none => rfl
    | some φ' => exact Phase.run_append n φ' xs ys

def frontier (c : Ctx) : Phase → Nat
  | .sealed => c.le
  | _ => c.ls

def NQ (c : Ctx) (φ : Phase) (n : Node) : Prop :=
  NodeOK n (max n.stop (frontier c φ)) ∧ c.ls ≤ n.stop ∧ n.stop ≤ c.le

def PhaseOK (c : Ctx) : Phase → List Node → Prop
  | .pre, ns => ∀ n ∈ ns, n.stop = c.ls
  | .opened q, n :: _ => n.start ≤ c.ls + q
  | .opened _, [] => False
  | .sealed, _ => True

structure Inv (c : Ctx) (φ : Phase) (bl : Bld) : Prop where
  stack : StackOK (frontier c φ) bl.out bl.stack
  nodes : ∀ n ∈ bl.stack, NQ c φ n
  phase : PhaseOK c φ bl.stack

theorem NQ.same {c : Ctx} {φ : Phase} {m m' : Node} (h : NQ c φ m') (s : Same m m') : NQ c φ m := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := s
  refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
  unfold KindOK at h3 ⊢
  rw [s1, s4, s3, s2]
  exact h3

theorem NQ.seal {c : Ctx} {φ : Phase} {m : Node} (h : NQ c φ m) (hc : c.ls ≤ c.le) : NQ c .sealed m := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨⟨h1, h2, KindOK.mono h3 ?_⟩, h4, h5⟩
  cases φ <;> simp [frontier] <;> omega

theorem frontier_le (c : Ctx) (φ : Phase) (hc : c.ls ≤ c.le) : frontier c φ ≤ c.le := by
  cases φ <;> simp [frontier] <;> omega

end StrataParse.Model
