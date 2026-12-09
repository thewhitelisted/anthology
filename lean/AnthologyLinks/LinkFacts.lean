import AnthologyLinks.ByteFacts
import AnthologyLinks.Undo
import AnthologyLinks.Folder

namespace AnthologyLinks

theorem snoc_induction {α : Type} {P : List α → Prop} (empty : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact empty
  | cons x l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem split_at_first {α κ : Type} (key : α → κ) (k : κ) (l : List α) : (∀ x ∈ l, key x ≠ k) ∨
    ∃ earlier x later, l = earlier ++ x :: later ∧ key x = k ∧ ∀ y ∈ earlier, key y ≠ k := by
  induction l with
  | nil => exact .inl (by simp)
  | cons x l ih =>
    by_cases here : key x = k
    · exact .inr ⟨[], x, l, rfl, here, by simp⟩
    · rcases ih with missing | ⟨earlier, y, later, rfl, same, missing⟩
      · exact .inl (by simpa using ⟨here, missing⟩)
      · exact .inr ⟨x :: earlier, y, later, rfl, same, by simpa using ⟨here, missing⟩⟩

theorem find_first {α κ : Type} [BEq κ] [LawfulBEq κ] {key : α → κ} {k : κ} {earlier later : List α}
    {x : α} (here : key x = k) (missing : ∀ y ∈ earlier, key y ≠ k) :
    (earlier ++ x :: later).find? (fun y => key y == k) = some x := by
  rw [List.find?_append, List.find?_eq_none.2 (fun y hy => by simpa using missing y hy)]
  simp [here]

def StandsInTheVault (f : Path → Location) : Prop := ∀ p, (f p).above = 0 ∧ (f p).path = p

theorem here_stands_in_the_vault : StandsInTheVault here := fun _ => ⟨rfl, rfl⟩

theorem StandsInTheVault.only {f : Path → Location} (h : StandsInTheVault f) : f = here := by
  funext p
  obtain ⟨above, path⟩ := h p
  generalize f p = l at above path
  obtain ⟨_, _⟩ := l
  subst above path
  rfl

def GoesOneFolderUp (f : Location → Location) : Prop :=
  ∀ n, f ⟨n, []⟩ = ⟨n + 1, []⟩ ∧ ∀ folder name, f ⟨n, folder ++ [name]⟩ = ⟨n, folder⟩

theorem parent_goes_one_folder_up : GoesOneFolderUp Location.parent :=
  fun n => ⟨rfl, fun folder name => parent_concat n folder name⟩

theorem GoesOneFolderUp.only {f : Location → Location} (h : GoesOneFolderUp f) :
    f = Location.parent := by
  funext ⟨n, p⟩
  induction p using snoc_induction with
  | empty => exact (h n).1
  | snoc p x _ => rw [(h n).2, (parent_goes_one_folder_up n).2]

def WalksFromFolderToFile (f : Location → List Bytes → Option Location) : Prop :=
  ∀ l : Location, f l [] = none ∧ ∀ rest,
    f l ([] :: rest) = f l rest ∧ f l ([dot] :: rest) = f l rest ∧
    f l ([dot, dot] :: rest) = f l.parent rest ∧
    ∀ name, (slash ∈ name → f l (name :: rest) = none) ∧
      (nameOk name = true → f l [name] = some ⟨l.above, l.path ++ [name]⟩ ∧
        (rest ≠ [] → f l (name :: rest) = f ⟨l.above, l.path ++ [name]⟩ rest))

theorem walk_walks_from_folder_to_file : WalksFromFolderToFile walk := by
  refine fun l => ⟨rfl, fun rest => ⟨walk_skip l rest, walk_dot l rest, walk_up l rest,
    fun name => ⟨fun h => ?_, fun h => ⟨by simp [walk_name h], fun hr => ?_⟩⟩⟩⟩
  · exact walk_eq_none.2 (.inr ⟨name, List.mem_cons_self, h⟩)
  · rw [walk_name h]
    simp [hr]

theorem name_cases (s : Bytes) :
    s = [] ∨ s = [dot] ∨ s = [dot, dot] ∨ slash ∈ s ∨ nameOk s = true := by
  simp only [nameOk_iff]
  by_cases h1 : s = [] <;> by_cases h2 : s = [dot] <;> by_cases h3 : s = [dot, dot] <;>
    by_cases h4 : slash ∈ s <;> simp [h1, h2, h3, h4]

theorem WalksFromFolderToFile.only {f : Location → List Bytes → Option Location}
    (h : WalksFromFolderToFile f) : f = walk := by
  funext l ss
  have hw := walk_walks_from_folder_to_file
  induction ss generalizing l with
  | nil => rw [(h l).1, (hw l).1]
  | cons s ss ih =>
    obtain ⟨skip, dot_, up, name⟩ := (h l).2 ss
    obtain ⟨skip', dot_', up', name'⟩ := (hw l).2 ss
    rcases name_cases s with rfl | rfl | rfl | bad | ok
    · rw [skip, skip', ih]
    · rw [dot_, dot_', ih]
    · rw [up, up', ih]
    · rw [(name s).1 bad, (name' s).1 bad]
    · cases ss with
      | nil => rw [((name s).2 ok).1, ((name' s).2 ok).1]
      | cons t ss => rw [((name s).2 ok).2 (by simp), ((name' s).2 ok).2 (by simp), ih]

def ReadsATargetFromTheNote (f : Locator) : Prop :=
  ∀ (src : Path) (raw : Bytes), let target := unescape (splitFragment raw).1
    (namesFile target = false → f src raw = none) ∧
    (namesFile target = true →
      f src raw = walk (here src.dropLast) ((segments target).map percentDecode))

theorem locate_reads_a_target : ReadsATargetFromTheNote locate :=
  fun _ _ => ⟨fun h => by simp [locate, h], fun h => by simp [locate, h]⟩

theorem ReadsATargetFromTheNote.only {f : Locator} (h : ReadsATargetFromTheNote f) : f = locate := by
  funext src raw
  cases file : namesFile (unescape (splitFragment raw).1) with
  | true => rw [(h src raw).2 file, (locate_reads_a_target src raw).2 file]
  | false => rw [(h src raw).1 file, (locate_reads_a_target src raw).1 file]

def ComesFirst {α : Type} (before : α → α → Prop) (a b : List α) : Prop :=
  a <+: b ∨ ∃ same x y rest rest', a = same ++ x :: rest ∧ b = same ++ y :: rest' ∧ x ≠ y ∧ before x y

theorem comesFirst_nil {α : Type} {before : α → α → Prop} {b : List α} : ComesFirst before [] b :=
  .inl (List.nil_prefix)

theorem not_comesFirst_nil {α : Type} {before : α → α → Prop} {x : α} {a : List α} :
    ¬ ComesFirst before (x :: a) [] := by
  rintro (h | ⟨same, _, _, _, _, _, h, _⟩)
  · simp at h
  · simp at h

theorem comesFirst_cons {α : Type} {before : α → α → Prop} {x y : α} {a b : List α} :
    ComesFirst before (x :: a) (y :: b) ↔
      (x = y ∧ ComesFirst before a b) ∨ (x ≠ y ∧ before x y) := by
  constructor
  · rintro (h | ⟨same, u, w, rest, rest', ha, hb, hne, hu⟩)
    · exact .inl ((List.cons_prefix_cons.1 h).imp id .inl)
    · cases same with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at ha hb
        obtain ⟨rfl, _⟩ := ha
        obtain ⟨rfl, _⟩ := hb
        exact .inr ⟨hne, hu⟩
      | cons z same =>
        simp only [List.cons_append, List.cons.injEq] at ha hb
        exact .inl ⟨ha.1.trans hb.1.symm, .inr ⟨same, u, w, rest, rest', ha.2, hb.2, hne, hu⟩⟩
  · rintro (⟨rfl, h | ⟨same, u, w, rest, rest', rfl, rfl, hne, hu⟩⟩ | ⟨hne, hu⟩)
    · exact .inl (List.cons_prefix_cons.2 ⟨rfl, h⟩)
    · exact .inr ⟨x :: same, u, w, rest, rest', rfl, rfl, hne, hu⟩
    · exact .inr ⟨[], x, y, a, b, rfl, rfl, hne, hu⟩

def OrdersNamesByBytes (f : Name → Name → Bool) : Prop :=
  ∀ a b, f a b = true ↔ ComesFirst (fun x y : UInt8 => x < y) a b

theorem nameLe_orders_names_by_bytes : OrdersNamesByBytes nameLe := by
  intro a
  induction a with
  | nil => simp [nameLe, comesFirst_nil]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [nameLe, not_comesFirst_nil]
    | cons y b =>
      rw [comesFirst_cons, ← ih]
      simp only [nameLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro (h | h)
        · exact .inr ⟨fun e => by simp [e, UInt8.lt_irrefl] at h, h⟩
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl h.2

theorem OrdersNamesByBytes.only {f : Name → Name → Bool} (h : OrdersNamesByBytes f) : f = nameLe :=
  funext (fun a => funext (fun b => same_answer (h a b) (nameLe_orders_names_by_bytes a b)))

def OrdersPathsByNames (f : Path → Path → Bool) : Prop :=
  ∀ p q, f p q = true ↔ ComesFirst (fun x y => nameLe x y = true) p q

theorem pathLe_orders_paths_by_names : OrdersPathsByNames pathLe := by
  intro a
  induction a with
  | nil => simp [pathLe, comesFirst_nil]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [pathLe, not_comesFirst_nil]
    | cons y b =>
      rw [comesFirst_cons, ← ih]
      by_cases h : x = y <;> simp [pathLe, h]

theorem OrdersPathsByNames.only {f : Path → Path → Bool} (h : OrdersPathsByNames f) : f = pathLe :=
  funext (fun a => funext (fun b => same_answer (h a b) (pathLe_orders_paths_by_names a b)))

def TakesTheFirstPath (f : List Path → Option Path) : Prop :=
  ∀ l p, f l = some p ↔ p ∈ l ∧ ∀ q ∈ l, pathLe p q = true

theorem least_takes_the_first_path : TakesTheFirstPath least := fun _ _ => least_eq_some

theorem TakesTheFirstPath.only {f : List Path → Option Path} (h : TakesTheFirstPath f) : f = least :=
  funext (fun l => same_option (h l) (fun _ => least_eq_some))

def ComparesLikeTheVolume (f : Volume → Path → Path) : Prop :=
  ∀ (v : Volume) (p : Path), (v.caseSensitive = true → f v p = p.map v.nfc) ∧
    (v.caseSensitive = false → f v p = p.map v.folded)

theorem key_compares_like_the_volume : ComparesLikeTheVolume Volume.key :=
  fun _ _ => ⟨fun h => by simp [Volume.key, h], fun h => by simp [Volume.key, h]⟩

theorem ComparesLikeTheVolume.only {f : Volume → Path → Path} (h : ComparesLikeTheVolume f) :
    f = Volume.key := by
  funext v p
  cases cs : v.caseSensitive with
  | true => rw [(h v p).1 cs, (key_compares_like_the_volume v p).1 cs]
  | false => rw [(h v p).2 cs, (key_compares_like_the_volume v p).2 cs]

def PicksTheBestMatch (f : Volume → List Path → Path → Option Path) : Prop :=
  ∀ v files w dst, f v files w = some dst ↔ Best v files w dst

theorem pick_picks_the_best_match : PicksTheBestMatch pick := fun _ _ _ _ => pick_eq_some

theorem PicksTheBestMatch.only {f : Volume → List Path → Path → Option Path}
    (h : PicksTheBestMatch f) : f = pick :=
  funext (fun v => funext (fun files => funext (fun w =>
    same_option (h v files w) (fun _ => pick_eq_some))))

theorem ResolvesToBestMatch.only {f : Resolver} (h : ResolvesToBestMatch f) : f = resolve :=
  funext (fun v => funext (fun files => funext (fun src => funext (fun raw =>
    same_option (h v files src raw) (resolves_best v files src raw)))))

def ClimbsToTheSharedFolder (f : Path → Path → List Bytes) : Prop :=
  (∀ folder, f folder [] = List.replicate folder.length [dot, dot]) ∧
    ∀ shared up down : Path, down ≠ [] → (up.head? ≠ down.head? ∨ down.length = 1) →
      f (shared ++ up) (shared ++ down) = List.replicate up.length [dot, dot] ++ down.map encodeName

theorem relative_climbs_to_the_shared_folder : ClimbsToTheSharedFolder relative := by
  refine ⟨fun folder => ?_, fun shared up down hd h => ?_⟩
  · simpa using relative_diverged (up := folder) (down := []) (.inr (by simp))
  · rw [relative_shared hd, relative_diverged (h.imp id (by omega))]

theorem ClimbsToTheSharedFolder.only {f : Path → Path → List Bytes} (h : ClimbsToTheSharedFolder f) :
    f = relative := by
  funext folder p
  by_cases hp : p = []
  · rw [hp, h.1, relative_climbs_to_the_shared_folder.1]
  · obtain ⟨shared, up, down, rfl, rfl, hd, diverged⟩ := shared_prefix folder p
    have hd := hd hp
    have diverged : up.head? ≠ down.head? ∨ down.length = 1 := diverged.imp id (fun h => by
      have := List.length_pos_iff.2 hd
      omega)
    rw [h.2 shared up down hd diverged, relative_climbs_to_the_shared_folder.2 shared up down hd diverged]

def WritesTheShortestTarget (f : Writer) : Prop :=
  ∀ (src : Path) (l : Location),
    (l.above = 0 → f src l = asPath (joinSegments (relative src.dropLast l.path))) ∧
    (0 < l.above → f src l = asPath (joinSegments
      (List.replicate (src.dropLast.length + l.above) [dot, dot] ++ l.path.map encodeName)))

theorem writeTarget_writes_the_shortest_target : WritesTheShortestTarget writeTarget :=
  fun _ l => ⟨fun h => by simp [writeTarget, h], fun h => by
    have : l.above ≠ 0 := by omega
    simp [writeTarget, this]⟩

theorem WritesTheShortestTarget.only {f : Writer} (h : WritesTheShortestTarget f) : f = writeTarget := by
  funext src l
  by_cases hl : l.above = 0
  · rw [(h src l).1 hl, (writeTarget_writes_the_shortest_target src l).1 hl]
  · rw [(h src l).2 (by omega), (writeTarget_writes_the_shortest_target src l).2 (by omega)]

def MovesWhatTheFirstMoveNames (f : Mover) : Prop :=
  (∀ moves p, (∀ m ∈ moves, m.old ≠ p) → f moves p = p) ∧
    ∀ earlier m later, (∀ x ∈ earlier, x.old ≠ m.old) → f (earlier ++ m :: later) m.old = m.new

theorem moveAll_moves_what_is_named : MovesWhatTheFirstMoveNames moveAll := by
  refine ⟨fun _ _ h => moveAll_of_not_mem h, fun earlier m later h => ?_⟩
  rw [moveAll, find_first rfl h]

theorem MovesWhatTheFirstMoveNames.only {f : Mover} (h : MovesWhatTheFirstMoveNames f) :
    f = moveAll := by
  funext moves p
  rcases split_at_first Move.old p moves with missing | ⟨earlier, m, later, rfl, rfl, missing⟩
  · rw [h.1 _ _ missing, moveAll_moves_what_is_named.1 _ _ missing]
  · rw [h.2 _ _ _ missing, moveAll_moves_what_is_named.2 _ _ _ missing]

def UsesTheMovesOfTheChange (f : Change → Path → Path) : Prop :=
  ∀ before after folders, MovesWhatTheFirstMoveNames (fun moves => f ⟨before, after, moves, folders⟩)

theorem move_uses_the_moves_of_the_change : UsesTheMovesOfTheChange Change.move :=
  fun _ _ _ => moveAll_moves_what_is_named

theorem UsesTheMovesOfTheChange.only {f : Change → Path → Path} (h : UsesTheMovesOfTheChange f) :
    f = Change.move := by
  funext ⟨before, after, moves, folders⟩
  exact congrFun (h before after folders).only moves

def FollowsAFileThatIsStillThere (f : Follower) : Prop :=
  ∀ c p q, f c p = some q ↔ c.move p = q ∧ q ∈ c.after ∧
    ((∀ m ∈ c.moves, m.old ≠ p) → ∀ m ∈ c.moves, m.new ≠ p)

theorem follow_follows_the_file : FollowsAFileThatIsStillThere Change.follow :=
  fun _ _ _ => follow_eq_some

theorem FollowsAFileThatIsStillThere.only {f : Follower} (h : FollowsAFileThatIsStillThere f) :
    f = Change.follow :=
  funext (fun c => funext (fun p => same_option (h c p) (fun _ => follow_eq_some)))

theorem filterMap_same {α β : Type} {l : List α} {g h : α → Option β} (same : ∀ x ∈ l, g x = h x) :
    l.filterMap g = l.filterMap h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, same x List.mem_cons_self,
      ih (fun y hy => same y (List.mem_cons_of_mem _ hy))]

def ListsFoldersAbove (f : Path → List Path) : Prop :=
  f [] = [] ∧ (∀ name, f [name] = []) ∧
    ∀ folder name, folder ≠ [] → f (folder ++ [name]) = f folder ++ [folder]

theorem ancestors_lists_folders_above : ListsFoldersAbove ancestors := by
  refine ⟨rfl, fun _ => rfl, fun folder name h => ?_⟩
  have := List.length_pos_iff.2 h
  simp only [ancestors, List.length_append, List.length_singleton, List.range_succ,
    List.filterMap_append]
  congr 1
  · refine filterMap_same (fun k hk => ?_)
    rw [List.mem_range] at hk
    rw [List.take_append_of_le_length (by omega)]
  · simp [h]

theorem ListsFoldersAbove.only {f : Path → List Path} (h : ListsFoldersAbove f) : f = ancestors := by
  funext p
  induction p using snoc_induction with
  | empty => exact h.1
  | snoc p x ih =>
    by_cases hp : p = []
    · rw [hp]
      exact h.2.1 x
    · rw [h.2.2 p x hp, ancestors_lists_folders_above.2.2 p x hp, ih]

def KnowsEveryFolder (f : Change → List Path) : Prop :=
  ∀ c folder, folder ∈ f c ↔
    (∃ g ∈ c.folders, g.old = folder) ∨ ∃ p ∈ c.before, folder ∈ ancestors p

theorem knownFolders_knows_every_folder : KnowsEveryFolder Change.knownFolders :=
  fun _ _ => by simp [Change.knownFolders]

theorem KnowsEveryFolder.only {f : Change → List Path} (h : KnowsEveryFolder f) (v : Volume)
    (c : Change) (w : Path) : pick v (f c) w = pick v c.knownFolders w :=
  pick_congr (fun p => (h c p).trans (knownFolders_knows_every_folder c p).symm)

def FindsTheRenamedFolder (f : Volume → Change → Path → Option Path) : Prop :=
  ∀ v c u new, f v c u = some new ↔ ∃ earlier g later, c.folders = earlier ++ g :: later ∧
    (∀ x ∈ earlier, x.old ≠ g.old) ∧ pick v c.knownFolders u = some g.old ∧ new = g.new

theorem renamedFolder_finds_the_renamed_folder : FindsTheRenamedFolder renamedFolder := by
  intro v c u new
  simp only [renamedFolder, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨old, picked, g, found, rfl⟩
    rcases split_at_first Move.old old c.folders with missing | ⟨earlier, m, later, all, rfl, missing⟩
    · rw [List.find?_eq_none.2 (fun x hx => by simpa using missing x hx)] at found
      cases found
    · rw [all, find_first rfl missing] at found
      cases found
      exact ⟨earlier, g, later, all, missing, picked, rfl⟩
  · rintro ⟨earlier, g, later, all, missing, picked, rfl⟩
    exact ⟨g.old, picked, g, by rw [all, find_first rfl missing], rfl⟩

theorem FindsTheRenamedFolder.only {f : Volume → Change → Path → Option Path}
    (h : FindsTheRenamedFolder f) : f = renamedFolder :=
  funext (fun v => funext (fun c => funext (fun u =>
    same_option (h v c u) (renamedFolder_finds_the_renamed_folder v c u))))

def CarriesWithTheDeepestFolder (f : Carrier) : Prop :=
  ∀ (v : Volume) (c : Change), (∀ l, l.above ≠ 0 → f v c l = l) ∧ ∀ w : Path,
    ((∀ n, 0 < n → n ≤ w.length → renamedFolder v c (w.take n) = none) → f v c (here w) = here w) ∧
    ∀ n new, 0 < n → n ≤ w.length → renamedFolder v c (w.take n) = some new →
      (∀ j, n < j → j ≤ w.length → renamedFolder v c (w.take j) = none) →
      f v c (here w) = here (new ++ w.drop n)

theorem carryFrom_stays {v : Volume} {c : Change} {w : Path} {n : Nat}
    (h : ∀ j, 0 < j → j ≤ n → renamedFolder v c (w.take j) = none) : carryFrom v c w n = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carryFrom, h (n + 1) (by omega) (Nat.le_refl _)]
    exact ih (fun j h1 h2 => h j h1 (by omega))

theorem carryFrom_moves {v : Volume} {c : Change} {w new : Path} {n k : Nat} (low : 0 < n)
    (high : n ≤ k) (here_ : renamedFolder v c (w.take n) = some new)
    (above : ∀ j, n < j → j ≤ k → renamedFolder v c (w.take j) = none) :
    carryFrom v c w k = new ++ w.drop n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases same : n = k + 1
    · subst same
      rw [carryFrom, here_]
    · rw [carryFrom, above (k + 1) (by omega) (Nat.le_refl _)]
      exact ih (by omega) (fun j h1 h2 => above j h1 (by omega))

theorem carry_carries_with_the_deepest_folder : CarriesWithTheDeepestFolder carry := by
  refine fun v c => ⟨fun l h => carry_above h, fun w => ⟨fun h => ?_, fun n new h1 h2 h3 h4 => ?_⟩⟩
  · rw [carry_here, carryFrom_stays h]
  · rw [carry_here, carryFrom_moves h1 h2 h3 h4]

theorem deepest_some {α : Type} (g : Nat → Option α) (k : Nat) :
    (∀ n, 0 < n → n ≤ k → g n = none) ∨
      ∃ n x, 0 < n ∧ n ≤ k ∧ g n = some x ∧ ∀ j, n < j → j ≤ k → g j = none := by
  induction k with
  | zero => exact .inl (fun n h1 h2 => by omega)
  | succ k ih =>
    cases last : g (k + 1) with
    | some x => exact .inr ⟨k + 1, x, by omega, Nat.le_refl _, last, fun j h1 h2 => by omega⟩
    | none =>
      have step {P : Nat → Prop} {j : Nat} (h : j ≤ k → P j) (last : P (k + 1)) (le : j ≤ k + 1) : P j := by
        by_cases e : j = k + 1
        · exact e ▸ last
        · exact h (by omega)
      rcases ih with none_ | ⟨n, x, h1, h2, h3, h4⟩
      · exact .inl (fun n h1 h2 => step (P := fun n => g n = none) (none_ n h1) last h2)
      · exact .inr ⟨n, x, h1, by omega, h3, fun j h5 h6 =>
          step (P := fun n => g n = none) (h4 j h5) last h6⟩

theorem CarriesWithTheDeepestFolder.only {f : Carrier} (h : CarriesWithTheDeepestFolder f) :
    f = carry := by
  funext v c l
  have hc := carry_carries_with_the_deepest_folder v c
  by_cases hl : l.above = 0
  · rw [eq_here hl]
    rcases deepest_some (fun n => renamedFolder v c (l.path.take n)) l.path.length with
      none_ | ⟨n, new, h1, h2, h3, h4⟩
    · rw [((h v c).2 l.path).1 none_, (hc.2 l.path).1 none_]
    · rw [((h v c).2 l.path).2 n new h1 h2 h3 h4, (hc.2 l.path).2 n new h1 h2 h3 h4]
  · rw [(h v c).1 l hl, hc.1 l hl]

def SwapsEveryMove (f : List Move → List Move) : Prop :=
  f [] = [] ∧ ∀ old new rest, f (⟨old, new⟩ :: rest) = ⟨new, old⟩ :: f rest

theorem reverseMoves_swaps_every_move : SwapsEveryMove reverseMoves := ⟨rfl, fun _ _ _ => rfl⟩

theorem SwapsEveryMove.only {f : List Move → List Move} (h : SwapsEveryMove f) : f = reverseMoves := by
  funext moves
  induction moves with
  | nil => exact h.1
  | cons m moves ih => rw [h.2 m.old m.new, reverseMoves_swaps_every_move.2, ih]

def TurnsTheChangeAround (f : Change → Change) : Prop :=
  ∀ c, (f c).before = c.after ∧ (f c).after = c.before ∧ (f c).moves = reverseMoves c.moves ∧
    (f c).folders = reverseMoves c.folders

theorem reverse_turns_the_change_around : TurnsTheChangeAround Change.reverse :=
  fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem change_ext {c c' : Change} (h1 : c.before = c'.before) (h2 : c.after = c'.after)
    (h3 : c.moves = c'.moves) (h4 : c.folders = c'.folders) : c = c' := by
  obtain ⟨_, _, _, _⟩ := c
  obtain ⟨_, _, _, _⟩ := c'
  simp_all

theorem TurnsTheChangeAround.only {f : Change → Change} (h : TurnsTheChangeAround f) :
    f = Change.reverse :=
  funext (fun c => change_ext (h c).1 (h c).2.1 (h c).2.2.1 (h c).2.2.2)

def AppliesTheMoves (f : List Path → List Move → List Move → Change) : Prop :=
  ∀ files moves folders, (f files moves folders).before = files ∧
    (f files moves folders).after = files.map (moveAll moves) ∧
    (f files moves folders).moves = moves ∧ (f files moves folders).folders = folders

theorem renames_applies_the_moves : AppliesTheMoves renames := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem AppliesTheMoves.only {f : List Path → List Move → List Move → Change} (h : AppliesTheMoves f) :
    f = renames :=
  funext (fun files => funext (fun moves => funext (fun folders =>
    change_ext (h files moves folders).1 (h files moves folders).2.1 (h files moves folders).2.2.1
      (h files moves folders).2.2.2)))

def IsStrictlyInside (f : Path → Path → Bool) : Prop :=
  ∀ folder p, f folder p = true ↔ ∃ name rest, p = folder ++ name :: rest

theorem inside_is_strictly_inside : IsStrictlyInside inside := by
  intro folder p
  rw [inside_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | nil => exact absurd rfl ht
    | cons name rest => exact ⟨name, rest, rfl⟩
  · rintro ⟨name, rest, rfl⟩
    exact ⟨name :: rest, by simp, rfl⟩

theorem IsStrictlyInside.only {f : Path → Path → Bool} (h : IsStrictlyInside f) : f = inside :=
  funext (fun folder => funext (fun p => same_answer (h folder p) (inside_is_strictly_inside folder p)))

def ReplacesTheFolder (f : Path → Path → Path → Move) : Prop :=
  ∀ old new rest, f old new (old ++ rest) = ⟨old ++ rest, new ++ rest⟩

theorem intoFolder_replaces_the_folder : ReplacesTheFolder intoFolder :=
  fun _ _ _ => by simp [intoFolder]

theorem ReplacesTheFolder.only {f : Path → Path → Path → Move} (h : ReplacesTheFolder f)
    (old new rest : Path) : f old new (old ++ rest) = intoFolder old new (old ++ rest) := by
  rw [h, intoFolder_replaces_the_folder]

def MovesEveryFileInside (f : List Path → Path → Path → List Move) : Prop :=
  ∀ old new, f [] old new = [] ∧ ∀ p files,
    (inside old p = true → f (p :: files) old new = intoFolder old new p :: f files old new) ∧
    (inside old p = false → f (p :: files) old new = f files old new)

theorem folderMoves_moves_every_file_inside : MovesEveryFileInside folderMoves :=
  fun _ _ => ⟨rfl, fun _ _ => ⟨fun h => by simp [folderMoves, h], fun h => by simp [folderMoves, h]⟩⟩

theorem MovesEveryFileInside.only {f : List Path → Path → Path → List Move}
    (h : MovesEveryFileInside f) : f = folderMoves := by
  funext files old new
  induction files with
  | nil => exact (h old new).1
  | cons p files ih =>
    have hm := folderMoves_moves_every_file_inside old new
    cases hi : inside old p with
    | true => rw [((h old new).2 p files).1 hi, (hm.2 p files).1 hi, ih]
    | false => rw [((h old new).2 p files).2 hi, (hm.2 p files).2 hi, ih]

theorem nodup_of_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

def RenamesTheFolderAndAllInside (f : FolderRenamer) : Prop :=
  ∀ files old new, ∃ folders, f files old new = renames files (folderMoves files old new) folders ∧
    (folders.map (·.old)).Nodup ∧ ∀ g, g ∈ folders ↔ ∃ folder, g = intoFolder old new folder ∧
      (folder = old ∨ inside old folder = true ∧ ∃ p ∈ files, folder ∈ ancestors p)

theorem renameFolder_renames_all_inside : RenamesTheFolderAndAllInside renameFolder := by
  refine fun files old new => ⟨_, rfl, ?_, fun g => ?_⟩
  · simp only [List.map_map, Function.comp_def, intoFolder, List.map_id', List.nodup_cons]
    refine ⟨fun h => ?_, nodup_eraseDups⟩
    rw [List.mem_eraseDups, List.mem_filter, inside_iff] at h
    obtain ⟨_, t, ht, same⟩ := h
    exact ht (by simpa using same)
  · simp only [List.mem_map, List.mem_cons, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
    constructor
    · rintro ⟨folder, where_, rfl⟩
      exact ⟨folder, rfl, where_.imp id And.symm⟩
    · rintro ⟨folder, rfl, where_⟩
      exact ⟨folder, where_.imp id And.symm, rfl⟩

theorem RenamesTheFolderAndAllInside.only {f : FolderRenamer} (h : RenamesTheFolderAndAllInside f)
    (files : List Path) (old new : Path) :
    (f files old new).before = (renameFolder files old new).before ∧
    (f files old new).after = (renameFolder files old new).after ∧
    (f files old new).moves = (renameFolder files old new).moves ∧
    (f files old new).folders.Perm (renameFolder files old new).folders := by
  obtain ⟨folders, same, once, members⟩ := h files old new
  obtain ⟨folders', same', once', members'⟩ := renameFolder_renames_all_inside files old new
  rw [same, same']
  refine ⟨rfl, rfl, rfl, (List.perm_ext_iff_of_nodup (nodup_of_map once)
    (nodup_of_map once')).2 (fun g => (members g).trans (members' g).symm)⟩

def PutsAngleBracketsAround (f : Dest → Bytes) : Prop :=
  ∀ raw, f ⟨true, raw⟩ = [lt] ++ raw ++ [gt] ∧ f ⟨false, raw⟩ = raw

theorem render_puts_angle_brackets_around : PutsAngleBracketsAround Dest.render :=
  fun _ => ⟨rfl, rfl⟩

theorem PutsAngleBracketsAround.only {f : Dest → Bytes} (h : PutsAngleBracketsAround f) :
    f = Dest.render := by
  funext ⟨angle, raw⟩
  cases angle with
  | true => exact (h raw).1
  | false => exact (h raw).2

def IsWhatAnthologyWrites (f : Path → Location → Dest → Bool) : Prop :=
  ∀ src l d, f src l d = true ↔ d.angle = true ∧ d.raw = writeTarget src l ++ (splitFragment d.raw).2

theorem canonical_is_what_anthology_writes : IsWhatAnthologyWrites canonical :=
  fun _ _ _ => by simp [canonical]

theorem IsWhatAnthologyWrites.only {f : Path → Location → Dest → Bool} (h : IsWhatAnthologyWrites f) :
    f = canonical :=
  funext (fun src => funext (fun l => funext (fun d =>
    same_answer (h src l d) (canonical_is_what_anthology_writes src l d))))

def WritesTargetAndFragment (f : Path → Location → Dest → Dest) : Prop :=
  ∀ src l d, (f src l d).angle = true ∧
    (f src l d).raw = writeTarget src l ++ closeFragment (splitFragment d.raw).2

theorem written_writes_target_and_fragment : WritesTargetAndFragment written :=
  fun _ _ _ => ⟨rfl, rfl⟩

theorem dest_ext {d d' : Dest} (h1 : d.angle = d'.angle) (h2 : d.raw = d'.raw) : d = d' := by
  obtain ⟨_, _⟩ := d
  obtain ⟨_, _⟩ := d'
  simp_all

theorem WritesTargetAndFragment.only {f : Path → Location → Dest → Dest}
    (h : WritesTargetAndFragment f) : f = written :=
  funext (fun src => funext (fun l => funext (fun d => dest_ext (h src l d).1 (h src l d).2)))

def NamesTheLocation (f : Volume → Path → Bytes → Location → Bool) : Prop :=
  ∀ v src raw l, f v src raw l = true ↔
    ∃ m, locate src raw = some m ∧ m.above = l.above ∧ v.key m.path = v.key l.path

theorem names_names_the_location : NamesTheLocation names := fun _ _ _ _ => names_iff

theorem NamesTheLocation.only {f : Volume → Path → Bytes → Location → Bool} (h : NamesTheLocation f) :
    f = names :=
  funext (fun v => funext (fun src => funext (fun raw => funext (fun l =>
    same_answer (h v src raw l) names_iff))))

def FindsFileAndNewPlace (f : Volume → Change → Path → Bytes → Option (Path × Path)) : Prop :=
  ∀ v c src raw e, f v c src raw = some e ↔
    resolve v c.before src raw = some e.1 ∧ c.follow e.1 = some e.2

theorem followed_finds_file_and_new_place : FindsFileAndNewPlace followed :=
  fun _ _ _ _ _ => followed_eq_some

theorem FindsFileAndNewPlace.only {f : Volume → Change → Path → Bytes → Option (Path × Path)}
    (h : FindsFileAndNewPlace f) : f = followed :=
  funext (fun v => funext (fun c => funext (fun src => funext (fun raw =>
    same_option (h v c src raw) (followed_finds_file_and_new_place v c src raw)))))

def FindsThePlaceWithoutAFile (f : Volume → Change → Path → Bytes → Option Location) : Prop :=
  ∀ v c src raw l, f v c src raw = some l ↔
    (∃ dst, resolve v c.before src raw = some dst ∧ c.follow dst = none ∧ l = here dst) ∨
    resolve v c.before src raw = none ∧ locate src raw = some l

theorem vacant_finds_the_place : FindsThePlaceWithoutAFile vacant := by
  intro v c src raw l
  unfold vacant
  cases resolve v c.before src raw with
  | none => simp
  | some dst =>
    show (if (c.follow dst).isSome = true then none else some (here dst)) = some l ↔ _
    cases follow : c.follow dst with
    | none => exact ⟨fun h => .inl ⟨dst, rfl, follow, (Option.some.inj h).symm⟩, by
        rintro (⟨_, same, _, rfl⟩ | ⟨missing, _⟩)
        · cases same
          rfl
        · cases missing⟩
    | some dst' => exact ⟨(fun h => nomatch h), by
        rintro (⟨_, same, gone, _⟩ | ⟨missing, _⟩)
        · cases same
          rw [follow] at gone
          cases gone
        · cases missing⟩

theorem FindsThePlaceWithoutAFile.only {f : Volume → Change → Path → Bytes → Option Location}
    (h : FindsThePlaceWithoutAFile f) : f = vacant :=
  funext (fun v => funext (fun c => funext (fun src => funext (fun raw =>
    same_option (h v c src raw) (vacant_finds_the_place v c src raw)))))

def RewritesOnlyWhenNeeded (f : Path → Location → Location → Bool → Path → Dest → Dest) : Prop :=
  ∀ src was now still src' d,
    (canonical src was d = false → f src was now true src' d = d) ∧
    (canonical src was d = true ∨ still = false → f src was now still src' d = written src' now d)

theorem revise_rewrites_only_when_needed : RewritesOnlyWhenNeeded revise := by
  refine fun src was now still src' d => ⟨fun h => by simp [revise, h], fun h => ?_⟩
  rcases h with h | h <;> simp [revise, h]

theorem RewritesOnlyWhenNeeded.only {f : Path → Location → Location → Bool → Path → Dest → Dest}
    (h : RewritesOnlyWhenNeeded f) : f = revise := by
  funext src was now still src' d
  have hf := h src was now still src' d
  have hr := revise_rewrites_only_when_needed src was now still src' d
  cases canon : canonical src was d with
  | true => rw [hf.2 (.inl canon), hr.2 (.inl canon)]
  | false =>
    cases still with
    | true => rw [hf.1 canon, hr.1 canon]
    | false => rw [hf.2 (.inr rfl), hr.2 (.inr rfl)]

def RewritesWhatTheLinkAimsAt (f : DestRewriter) : Prop :=
  ∀ v c src d,
    (∀ was now still, Aim v c src d.raw was now still →
      f v c src d = revise src was now still (c.move src) d) ∧
    ((∀ was now still, ¬ Aim v c src d.raw was now still) → f v c src d = d)

theorem rewriteDest_rewrites_what_it_aims_at : RewritesWhatTheLinkAimsAt rewriteDest :=
  fun _ _ _ _ => ⟨fun _ _ _ h => rewrite_of_aim h, rewrite_of_no_aim⟩

theorem RewritesWhatTheLinkAimsAt.only {f : DestRewriter} (h : RewritesWhatTheLinkAimsAt f) :
    f = rewriteDest := by
  funext v c src d
  by_cases aim : ∃ was now still, Aim v c src d.raw was now still
  · obtain ⟨was, now, still, aim⟩ := aim
    rw [(h v c src d).1 _ _ _ aim, rewrite_of_aim aim]
  · have none_ : ∀ was now still, ¬ Aim v c src d.raw was now still :=
      fun was now still a => aim ⟨was, now, still, a⟩
    rw [(h v c src d).2 none_, rewrite_of_no_aim none_]

end AnthologyLinks
