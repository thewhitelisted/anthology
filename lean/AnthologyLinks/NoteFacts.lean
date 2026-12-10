import AnthologyLinks.LinkFacts

namespace AnthologyLinks

def CountsTheBrackets (start stop : LinkSpan → Nat) : Prop :=
  ∀ a b, start ⟨a, b, false⟩ = a ∧ stop ⟨a, b, false⟩ = b ∧ start ⟨a + 1, b, true⟩ = a ∧
    stop ⟨a, b, true⟩ = b + 1

theorem outer_counts_the_brackets : CountsTheBrackets LinkSpan.outerStart LinkSpan.outerStop :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem CountsTheBrackets.only {start stop : LinkSpan → Nat} (h : CountsTheBrackets start stop) :
    (∀ s, s.angle = false ∨ 0 < s.start → start s = s.outerStart) ∧ stop = LinkSpan.outerStop := by
  constructor
  · rintro ⟨a, b, angle⟩ ok
    cases angle with
    | false => exact (h a b).1
    | true =>
      obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by simp at ok; omega⟩
      exact (h a b).2.2.1
  · funext ⟨a, b, angle⟩
    cases angle with
    | false => exact (h a b).2.1
    | true => exact (h a b).2.2.2

def ReadsTheBytesBetween (f : Bytes → Nat → Nat → Bytes) : Prop :=
  ∀ text a b i, (f text a b)[i]? = if a + i < b then text[a + i]? else none

theorem slice_reads_the_bytes_between : ReadsTheBytesBetween slice := by
  intro text a b i
  rw [slice, List.getElem?_take, List.getElem?_drop]
  by_cases h : a + i < b
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem ReadsTheBytesBetween.only {f : Bytes → Nat → Nat → Bytes} (h : ReadsTheBytesBetween f) :
    f = slice :=
  funext (fun text => funext (fun a => funext (fun b => List.ext_getElem? (fun i =>
    (h text a b i).trans (slice_reads_the_bytes_between text a b i).symm))))

def ReadsTheDestination (f : Bytes → LinkSpan → Dest) : Prop :=
  ∀ text s, (f text s).angle = s.angle ∧ (f text s).raw = slice text s.start s.stop

theorem destAt_reads_the_destination : ReadsTheDestination destAt := fun _ _ => ⟨rfl, rfl⟩

theorem ReadsTheDestination.only {f : Bytes → LinkSpan → Dest} (h : ReadsTheDestination f) :
    f = destAt :=
  funext (fun text => funext (fun s => dest_ext (h text s).1 (h text s).2))

def ComparesWhereLinksStand (f : LinkSpan → LinkSpan → Bool) : Prop :=
  ∀ s t, (s.start < t.start → f s t = true ∧ f t s = false) ∧
    (s.start = t.start → s.stop < t.stop → f s t = true ∧ f t s = false) ∧
    (s.start = t.start → s.stop = t.stop → (f s t = true ↔ s.angle = true → t.angle = true))

theorem spanLe_compares_where_links_stand : ComparesWhereLinksStand spanLe := by
  rintro ⟨a, b, x⟩ ⟨a', b', y⟩
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;> dsimp only at *
  · have : ¬ a' < a := by omega
    have : a' ≠ a := by omega
    simp [spanLe, *]
  · subst h
    have : ¬ b' < b := by omega
    have : b' ≠ b := by omega
    simp [spanLe, *]
  · subst h h'
    cases x <;> cases y <;> simp [spanLe]

theorem ComparesWhereLinksStand.only {f : LinkSpan → LinkSpan → Bool}
    (h : ComparesWhereLinksStand f) : f = spanLe := by
  funext s t
  have hs := spanLe_compares_where_links_stand
  rcases Nat.lt_trichotomy s.start t.start with lt_ | eq | gt_
  · rw [((h s t).1 lt_).1, ((hs s t).1 lt_).1]
  · rcases Nat.lt_trichotomy s.stop t.stop with lt_ | eq' | gt_
    · rw [((h s t).2.1 eq lt_).1, ((hs s t).2.1 eq lt_).1]
    · exact same_answer ((h s t).2.2 eq eq') ((hs s t).2.2 eq eq')
    · rw [((h t s).2.1 eq.symm gt_).2, ((hs t s).2.1 eq.symm gt_).2]
  · rw [((h t s).1 gt_).2, ((hs t s).1 gt_).2]

def PutsLinksInOrder (f : List LinkSpan → List LinkSpan) : Prop :=
  ∀ l, (f l).Perm l ∧ (f l).Pairwise (fun s t => spanLe s t = true)

theorem sortSpans_puts_links_in_order : PutsLinksInOrder sortSpans :=
  fun l => ⟨sortSpans_perm l, sortSpans_sorted l⟩

theorem PutsLinksInOrder.only {f : List LinkSpan → List LinkSpan} (h : PutsLinksInOrder f) :
    f = sortSpans :=
  funext (fun l => List.Perm.eq_of_pairwise (fun _ _ _ _ => spanLe_antisymm) (h l).2
    (sortSpans_sorted l) ((h l).1.trans (sortSpans_perm l).symm))

def ListsEveryLinkInOrder (f : Scan → Bytes → List LinkSpan) : Prop :=
  ∀ scan text, (f scan text).Perm (scan text) ∧
    (f scan text).Pairwise (fun s t => spanLe s t = true)

theorem linksOf_lists_every_link : ListsEveryLinkInOrder linksOf :=
  fun scan text => sortSpans_puts_links_in_order (scan text)

theorem ListsEveryLinkInOrder.only {f : Scan → Bytes → List LinkSpan} (h : ListsEveryLinkInOrder f) :
    f = linksOf :=
  funext (fun scan => funext (fun text => List.Perm.eq_of_pairwise (fun _ _ _ _ => spanLe_antisymm)
    (h scan text).2 (sortSpans_sorted _) ((h scan text).1.trans (sortSpans_perm _).symm)))

def PutsTheDestinationsIn (f : Bytes → Nat → List (LinkSpan × Dest) → Bytes) : Prop :=
  ∀ text pos es, f text pos es =
    weave (outside text pos (es.map (·.1))) (es.map (fun e => e.2.render))

theorem rebuild_puts_the_destinations_in : PutsTheDestinationsIn rebuild := rebuild_eq_weave

theorem PutsTheDestinationsIn.only {f : Bytes → Nat → List (LinkSpan × Dest) → Bytes}
    (h : PutsTheDestinationsIn f) : f = rebuild :=
  funext (fun text => funext (fun pos => funext (fun es =>
    (h text pos es).trans (rebuild_eq_weave text pos es).symm)))

def CanBeADestination (f : Dest → Bool) : Prop :=
  ∀ raw, (f ⟨true, raw⟩ = true ↔ angleSafe raw = true) ∧
    (f ⟨false, raw⟩ = true ↔ newline ∉ raw ∧ raw.head? ≠ some lt)

theorem destOk_can_be_a_destination : CanBeADestination destOk := fun _ => by simp [destOk]

theorem CanBeADestination.only {f : Dest → Bool} (h : CanBeADestination f) : f = destOk := by
  funext ⟨angle, raw⟩
  cases angle with
  | true => exact same_answer (h raw).1 (destOk_can_be_a_destination raw).1
  | false => exact same_answer (h raw).2 (destOk_can_be_a_destination raw).2

def LinksFollowEachOther (f : Bytes → Nat → List LinkSpan → Bool) : Prop :=
  ∀ text pos, (f text pos [] = true ↔ pos ≤ text.length) ∧ ∀ s rest,
    (f text pos (s :: rest) = true ↔ pos ≤ s.outerStart ∧ s.start ≤ s.stop ∧
      s.outerStop ≤ text.length ∧
      (s.angle = true → 0 < s.start ∧ text[s.start - 1]? = some lt ∧ text[s.stop]? = some gt) ∧
      destOk (destAt text s) = true ∧ f text s.outerStop rest = true)

theorem spansOk_links_follow_each_other : LinksFollowEachOther spansOk := by
  refine fun text pos => ⟨by simp [spansOk], fun s rest => ?_⟩
  rw [spansOk_cons, spanFits]
  simp only [and_assoc]
  rfl

theorem LinksFollowEachOther.only {f : Bytes → Nat → List LinkSpan → Bool}
    (h : LinksFollowEachOther f) : f = spansOk := by
  funext text pos spans
  induction spans generalizing pos with
  | nil => exact same_answer (h text pos).1 (spansOk_links_follow_each_other text pos).1
  | cons s rest ih =>
    have hf := (h text pos).2 s rest
    rw [ih] at hf
    exact same_answer hf ((spansOk_links_follow_each_other text pos).2 s rest)

def FindsTheLinksAgain (f : Nat → Nat → List (LinkSpan × Dest) → List LinkSpan) : Prop :=
  ∀ text pos before es, spansOk text pos (es.map (·.1)) = true → (∀ e ∈ es, destOk e.2 = true) →
    let new := before ++ rebuild text pos es
    let spans := f pos before.length es
    spansOk new before.length spans = true ∧
      outside new before.length spans = outside text pos (es.map (·.1)) ∧
      spans.map (destAt new) = es.map (·.2)

theorem respan_finds_the_links_again : FindsTheLinksAgain respan :=
  fun _ pos before es h h' => respan_reads_back es pos before h h'

theorem FindsTheLinksAgain.only {f : Nat → Nat → List (LinkSpan × Dest) → List LinkSpan}
    (h : FindsTheLinksAgain f) {text : Bytes} {pos out : Nat} {es : List (LinkSpan × Dest)}
    (ok : spansOk text pos (es.map (·.1)) = true) (ok' : ∀ e ∈ es, destOk e.2 = true) :
    f pos out es = respan pos out es := by
  obtain ⟨h1, h2, h3⟩ := h text pos (List.replicate out 0) es ok ok'
  rw [List.length_replicate] at h1 h2 h3
  exact respan_unique es pos out _ ok h1 h2 h3

def RewritesEveryLink (f : Scan → Volume → Change → Note → List (LinkSpan × Dest)) : Prop :=
  ∀ scan v c n, (f scan v c n).map (·.1) = linksOf scan n.text ∧
    ∀ e ∈ f scan v c n, e.2 = rewriteDest v c n.path (destAt n.text e.1)

theorem newDests_rewrites_every_link : RewritesEveryLink newDests := by
  refine fun scan v c n => ⟨newDests_spans scan v c n, fun e he => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  rfl

theorem pairs_of {α β : Type} {g : α → β} {l : List (α × β)} (h : ∀ e ∈ l, e.2 = g e.1) :
    l = (l.map (·.1)).map (fun a => (a, g a)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, ← h e List.mem_cons_self,
      ← ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem RewritesEveryLink.only {f : Scan → Volume → Change → Note → List (LinkSpan × Dest)}
    (h : RewritesEveryLink f) : f = newDests := by
  funext scan v c n
  obtain ⟨spans, dests⟩ := h scan v c n
  rw [pairs_of (g := fun s => rewriteDest v c n.path (destAt n.text s)) dests, spans]
  rfl

def ChangesOnlyTheDestinations (f : Scan → Volume → Change → Note → Bytes) : Prop :=
  ∀ scan v c n, f scan v c n = weave (outside n.text 0 (linksOf scan n.text))
    ((linksOf scan n.text).map (fun s => (rewriteDest v c n.path (destAt n.text s)).render))

theorem newText_changes_only_the_destinations : ChangesOnlyTheDestinations newText := by
  intro scan v c n
  rw [newText, rebuild_eq_weave, newDests_spans]
  simp [newDests, Function.comp_def]

theorem ChangesOnlyTheDestinations.only {f : Scan → Volume → Change → Note → Bytes}
    (h : ChangesOnlyTheDestinations f) : f = newText :=
  funext (fun scan => funext (fun v => funext (fun c => funext (fun n =>
    (h scan v c n).trans (newText_changes_only_the_destinations scan v c n).symm))))

def HasALinkToChange (f : Scan → Volume → Change → Note → Bool) : Prop :=
  ∀ scan v c n, f scan v c n = true ↔
    ∃ s ∈ linksOf scan n.text, rewriteDest v c n.path (destAt n.text s) ≠ destAt n.text s

theorem needsEdit_has_a_link_to_change : HasALinkToChange needsEdit :=
  fun _ _ _ _ => by simp [needsEdit, newDests]

theorem HasALinkToChange.only {f : Scan → Volume → Change → Note → Bool} (h : HasALinkToChange f) :
    f = needsEdit :=
  funext (fun scan => funext (fun v => funext (fun c => funext (fun n =>
    same_answer (h scan v c n) (needsEdit_has_a_link_to_change scan v c n)))))

def ReadsTheNewLinksBack (f : Scan → Volume → Change → Note → Bool) : Prop :=
  ∀ scan v c n, f scan v c n = true ↔ LinksReadBack scan v c n

theorem linksSurvive_reads_the_new_links_back : ReadsTheNewLinksBack linksSurvive :=
  fun scan v c n => linksSurvive_iff scan v c n

theorem ReadsTheNewLinksBack.only {f : Scan → Volume → Change → Note → Bool}
    (h : ReadsTheNewLinksBack f) : f = linksSurvive :=
  funext (fun scan => funext (fun v => funext (fun c => funext (fun n =>
    same_answer (h scan v c n) (linksSurvive_iff scan v c n)))))

def IsInTheUndoRecord (f : Change → Note → Bool) : Prop :=
  ∀ c n, f c n = true ↔ n.indexed ≠ none ∧ c.follow n.path ≠ none

theorem inUndoRecord_is_in_the_undo_record : IsInTheUndoRecord inUndoRecord :=
  fun _ _ => inUndoRecord_iff

theorem IsInTheUndoRecord.only {f : Change → Note → Bool} (h : IsInTheUndoRecord f) :
    f = inUndoRecord :=
  funext (fun c => funext (fun n => same_answer (h c n) inUndoRecord_iff))

def MayBeRewritten (f : Change → Note → Bool) : Prop :=
  ∀ c n, f c n = true ↔ n.indexed ≠ none ∧ n.path ∈ c.before ∧ c.follow n.path ≠ none

theorem inRenameScope_may_be_rewritten : MayBeRewritten inRenameScope := fun _ _ => inRenameScope_iff

theorem MayBeRewritten.only {f : Change → Note → Bool} (h : MayBeRewritten f) : f = inRenameScope :=
  funext (fun c => funext (fun n => same_answer (h c n) inRenameScope_iff))

def PlansTheRewrite (f : Planner) : Prop :=
  OutcomeIsJustified f ∧ ∀ scan v c n text, f scan v c n = .rewritten text → text = newText scan v c n

theorem plan_plans_the_rewrite : PlansTheRewrite plan :=
  ⟨outcome_justified, fun _ _ _ _ _ h => (rewritten_reads_back h).1⟩

theorem PlansTheRewrite.only {f : Planner} (h : PlansTheRewrite f) : f = plan := by
  funext scan v c n
  obtain ⟨u, cc, lw, oo, nm⟩ := h.1 scan v c n
  obtain ⟨u', cc', lw', oo', nm'⟩ := outcome_justified scan v c n
  have text := h.2 scan v c n
  have text' := plan_plans_the_rewrite.2 scan v c n
  have back {o : Outcome} (hp : f scan v c n = o ↔ plan scan v c n = o) (hf : f scan v c n = o) :
      f scan v c n = plan scan v c n := hf.trans (hp.1 hf).symm
  cases hf : f scan v c n with
  | unchanged => exact hf ▸ back (u.trans u'.symm) hf
  | skipped why =>
    cases why with
    | contentChanged => exact hf ▸ back (cc.trans cc'.symm) hf
    | linksWouldChange => exact hf ▸ back (lw.trans lw'.symm) hf
    | noteMissing => exact absurd hf nm
    | onlineOnly => exact hf ▸ back (oo.trans oo'.symm) hf
  | rewritten t =>
    cases hp : plan scan v c n with
    | unchanged => exact absurd ((u.trans u'.symm).2 hp) (by simp [hf])
    | skipped why =>
      cases why with
      | contentChanged => exact absurd ((cc.trans cc'.symm).2 hp) (by simp [hf])
      | linksWouldChange => exact absurd ((lw.trans lw'.symm).2 hp) (by simp [hf])
      | noteMissing => exact absurd hp nm'
      | onlineOnly => exact absurd ((oo.trans oo'.symm).2 hp) (by simp [hf])
    | rewritten t' => rw [text t hf, text' t' hp]

def LeavesTheNoteAs (f : Change → Note → Outcome → Note) : Prop :=
  ∀ c n, (∀ text, f c n (.rewritten text) = ⟨c.move n.path, text, some text, n.onlineOnly⟩) ∧
    f c n .unchanged = ⟨c.move n.path, n.text, n.indexed, n.onlineOnly⟩ ∧
    ∀ why, f c n (.skipped why) = ⟨c.move n.path, n.text, n.indexed, n.onlineOnly⟩

theorem settle_leaves_the_note_as_planned : LeavesTheNoteAs (fun c n => n.settle c) :=
  fun _ _ => ⟨fun _ => rfl, rfl, fun _ => rfl⟩

theorem LeavesTheNoteAs.only {f : Change → Note → Outcome → Note} (h : LeavesTheNoteAs f) :
    f = fun c n => n.settle c := by
  funext c n o
  cases o with
  | unchanged => exact (h c n).2.1
  | rewritten text => exact (h c n).1 text
  | skipped why => exact (h c n).2.2 why

def ReportsSkippedNotes (f : Change → Note → Outcome → Option (Path × Skip)) : Prop :=
  ∀ c n o e, f c n o = some e ↔ ∃ why, o = .skipped why ∧ e = (c.move n.path, why)

theorem skipOf_reports_skipped_notes : ReportsSkippedNotes skipOf := by
  intro c n o e
  cases o <;> simp [skipOf, eq_comm]

theorem ReportsSkippedNotes.only {f : Change → Note → Outcome → Option (Path × Skip)}
    (h : ReportsSkippedNotes f) : f = skipOf :=
  funext (fun c => funext (fun n => funext (fun o =>
    same_option (h c n o) (skipOf_reports_skipped_notes c n o))))

def RecordsRewrittenNotes (f : Change → Note → Outcome → Option Edit) : Prop :=
  ∀ c n o e, f c n o = some e ↔ o = .rewritten e.wrote ∧ e.old = n.path ∧
    e.new = c.move n.path ∧ e.was = n.text

theorem editOf_records_rewritten_notes : RecordsRewrittenNotes editOf := by
  rintro c n o ⟨old, new, was, wrote⟩
  cases o with
  | rewritten text =>
    simp only [editOf, Option.some.injEq, Edit.mk.injEq, Outcome.rewritten.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => simp [editOf]

theorem RecordsRewrittenNotes.only {f : Change → Note → Outcome → Option Edit}
    (h : RecordsRewrittenNotes f) : f = editOf :=
  funext (fun c => funext (fun n => funext (fun o =>
    same_option (h c n o) (editOf_records_rewritten_notes c n o))))

def GoesBackWhereItWas (f : Returner) : Prop :=
  ∀ v c p,
    (∀ earlier m later, c.moves = earlier ++ m :: later → (∀ x ∈ earlier, x.new ≠ p) → m.new = p →
      f v c p = m.old) ∧
    ((∀ m ∈ c.moves, m.new ≠ p) →
      (p ∈ c.before ∧ c.follow p = some p → f v c p = p) ∧
      (¬ (p ∈ c.before ∧ c.follow p = some p) → here (f v c p) = carry v c.reverse (here p)))

theorem undoPath_goes_back : GoesBackWhereItWas undoPath := by
  refine fun v c p => ⟨fun earlier m later all missing same => ?_, fun kept => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [undoPath, all, find_first same missing]
  · rw [undoPath_of_kept kept, ite_eq_left (c := Settled c p) h]
  · rw [undoPath_of_kept kept, ite_eq_right (c := Settled c p) h]
    exact (eq_here (by rw [carry_above_eq]; rfl)).symm

theorem GoesBackWhereItWas.only {f : Returner} (h : GoesBackWhereItWas f) : f = undoPath := by
  funext v c p
  have hu := undoPath_goes_back v c p
  rcases split_at_first Move.new p c.moves with missing | ⟨earlier, m, later, all, same, missing⟩
  · by_cases settled : p ∈ c.before ∧ c.follow p = some p
    · rw [((h v c p).2 missing).1 settled, (hu.2 missing).1 settled]
    · exact congrArg Location.path
        ((((h v c p).2 missing).2 settled).trans ((hu.2 missing).2 settled).symm)
  · rw [(h v c p).1 earlier m later all missing same, hu.1 earlier m later all missing same]

def ResolvesTheNthLink (f : Scan → Volume → List Path → Note → Nat → Option Path) : Prop :=
  ∀ scan v files n i dst, f scan v files n i = some dst ↔
    ∃ s, (linksOf scan n.text)[i]? = some s ∧ resolve v files n.path (destAt n.text s).raw = some dst

theorem linkTarget_resolves_the_nth_link : ResolvesTheNthLink linkTarget :=
  fun _ _ _ _ _ _ => by simp [linkTarget, Option.bind_eq_some_iff]

theorem ResolvesTheNthLink.only {f : Scan → Volume → List Path → Note → Nat → Option Path}
    (h : ResolvesTheNthLink f) : f = linkTarget :=
  funext (fun scan => funext (fun v => funext (fun files => funext (fun n => funext (fun i =>
    same_option (h scan v files n i) (linkTarget_resolves_the_nth_link scan v files n i))))))

def ListsEveryLostLink
    (f : Scan → Volume → Change → List Path → Note → List Path → Note → List Stray) : Prop :=
  ∀ scan v c files n files' n' s, (f scan v c files n files' n').count s =
    losses scan v c files n files' n' s

theorem strays_lists_every_lost_link : ListsEveryLostLink strays := count_strays

theorem ListsEveryLostLink.only
    {f : Scan → Volume → Change → List Path → Note → List Path → Note → List Stray}
    (h : ListsEveryLostLink f) (scan : Scan) (v : Volume) (c : Change) (files : List Path) (n : Note)
    (files' : List Path) (n' : Note) :
    (f scan v c files n files' n').Perm (strays scan v c files n files' n') :=
  List.perm_iff_count.2 (fun s =>
    (h scan v c files n files' n' s).trans (count_strays scan v c files n files' n' s).symm)

def RewritesTheVault (f : VaultRewriter) : Prop := WholeVaultAfterRename f ∧ RecordsRedirectedLinks f

theorem rewriteVault_rewrites_the_vault : RewritesTheVault rewriteVault :=
  ⟨vault_after_rename, redirected_links_recorded⟩

theorem RewritesTheVault.only {f : VaultRewriter} (h : RewritesTheVault f) (scan : Scan) (v : Volume)
    (c : Change) (notes : List Note) :
    (f scan v c notes).notes.Perm (rewriteVault scan v c notes).notes ∧
    (f scan v c notes).skipped.Perm (rewriteVault scan v c notes).skipped ∧
    (f scan v c notes).edits.Perm (rewriteVault scan v c notes).edits ∧
    (f scan v c notes).strays.Perm (rewriteVault scan v c notes).strays := by
  obtain ⟨n, s, e⟩ := h.1 scan v c notes
  obtain ⟨n', s', e'⟩ := vault_after_rename scan v c notes
  exact ⟨n.trans n'.symm, s.trans s'.symm, e.trans e'.symm, List.perm_iff_count.2 (fun x =>
    (h.2 scan v c notes x).trans (redirected_links_recorded scan v c notes x).symm)⟩

end AnthologyLinks
