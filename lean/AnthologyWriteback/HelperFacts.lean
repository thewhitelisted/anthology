import AnthologyWriteback.Facts

namespace AnthologyWriteback

open Anthology AnthologyAgenda
open AnthologyParse (Span)

def IsTheByteOrderMark (mark : Bytes) : Prop := mark = String.utf8EncodeChar (Char.ofNat 0xFEFF)

theorem bom_is_the_byte_order_mark : IsTheByteOrderMark bom := by
  unfold IsTheByteOrderMark
  decide

def IsADecimalDigit (digit : UInt8 → Bool) : Prop := ∀ c, digit c = (Char.ofNat c.toNat).isDigit

theorem isDigit_is_a_decimal_digit : IsADecimalDigit isDigit := by
  have all : ∀ n : Fin 256, isDigit (UInt8.ofNat n) = (Char.ofNat (UInt8.ofNat n).toNat).isDigit := by
    decide +kernel
  intro c
  simpa using all ⟨c.toNat, c.toNat_lt⟩

def ReadsTheDecimalValue (value : Bytes → Int) : Prop :=
  value [] = 0 ∧ ∀ digits (last : Nat), last < 10 →
    value (digits ++ [digitByte last]) = 10 * value digits + last

theorem number_reads_the_decimal_value : ReadsTheDecimalValue number :=
  ⟨rfl, fun digits last small => by rw [number_snoc, digitByte_value small, Int.mul_comm]⟩

def IsTheWordSched (name : Bytes) : Prop := name = "sched".toList.map (fun c => UInt8.ofNat c.toNat)

theorem schedName_is_the_word_sched : IsTheWordSched schedName := by
  unfold IsTheWordSched
  decide

def IsTheWord (word : String) (name : Bytes) : Prop :=
  name = word.toList.map (fun c => UInt8.ofNat c.toNat)

instance (word : String) (name : Bytes) : Decidable (IsTheWord word name) := by
  unfold IsTheWord
  infer_instance

theorem dueName_is_the_word_due : IsTheWord "due" dueName := by decide

theorem everyName_is_the_word_every : IsTheWord "every" everyName := by decide

theorem afterName_is_the_word_after : IsTheWord "after" afterName := by decide

def FitsInThirtyTwoBits (most : Int) : Prop := ∀ n : Int, n ≤ most ↔ n < 2 ^ 32

theorem maxCount_fits_in_thirty_two_bits : FitsInThirtyTwoBits maxCount := by
  intro n
  simp only [maxCount]
  omega

def IsASmallLetter (is : UInt8 → Bool) : Prop :=
  ∀ c : UInt8, is c = true ↔ ∃ n : Nat, n < 26 ∧ c = UInt8.ofNat (97 + n)

theorem lowercase_is_a_small_letter : IsASmallLetter lowercase := by
  have small : ∀ n : Fin 256, lowercase (UInt8.ofNat n) = true ↔
      ∃ k : Nat, k < 26 ∧ UInt8.ofNat n = UInt8.ofNat (97 + k) := by decide +kernel
  intro c
  have := small ⟨c.toNat, c.toNat_lt⟩
  simpa using this

def WritesCountAndUnit (write : Interval → Bytes) : Prop :=
  ∀ (count : Nat) (unit : TimeUnit), 1 ≤ count → count ≤ 4294967295 →
    write ⟨count, unit⟩ = decimal count ++ [unitLetter unit]

theorem toDigits_is_decimal (n : Nat) :
    (Nat.toDigits 10 n).map (fun c => UInt8.ofNat c.toNat) = decimal n := by
  have digit : ∀ k : Fin 10, UInt8.ofNat (Nat.digitChar k).toNat = digitByte k := by decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide), decimal]
    split
    · rename_i small
      simpa using digit ⟨n, small⟩
    · rw [List.map_append, ih (n / 10) (by omega)]
      simpa using digit ⟨n % 10, by omega⟩

theorem writes_count_and_unit : WritesCountAndUnit formatInterval := by
  intro count unit _ _
  have letter : unitByte unit = unitLetter unit := by cases unit <;> rfl
  simp [formatInterval, toDigits_is_decimal, letter]

theorem intervals_round_trip_proof : IntervalsRoundTrip parseInterval formatInterval := by
  have counted : ∀ i : Interval, 1 ≤ i.count → i = ⟨(i.count.toNat : Int), i.unit⟩ := by
    rintro ⟨count, unit⟩ one
    simp only at one ⊢
    rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · rintro i ⟨one, most⟩
    simp only [maxCount] at most
    have same := counted i one
    rw [same]
    exact (reads_count_and_unit.1 _ _ _).2
      ⟨by omega, by omega, writes_count_and_unit _ _ (by omega) (by omega)⟩
  · intro arg i read
    have one := reads_count_and_unit.2 arg i read
    have same := counted i one
    rw [same] at read
    obtain ⟨low, high, written⟩ := (reads_count_and_unit.1 _ _ _).1 read
    refine ⟨⟨one, by simp only [maxCount]; omega⟩, ?_⟩
    rw [same, written]
    exact writes_count_and_unit _ _ low high

def ListsTheTokensThatSay {α : Type} [DecidableEq α] (says : α → Meaning)
    (list : Bytes → TaskSyntax → List (Token × α)) : Prop :=
  ∀ (text : Bytes) (r : TaskSyntax), ((list text r).map (·.1)).Sublist (r.lineTokens text) ∧
    ∀ t x, (list text r).count (t, x) =
      if meaning text t = some (says x) then (r.lineTokens text).count t else 0

theorem picks_every_token {α : Type} [DecidableEq α] (says : α → Meaning) (text : Bytes)
    (pick : Token → Option (Token × α))
    (same : ∀ t u x, pick t = some (u, x) ↔ u = t ∧ meaning text t = some (says x)) (l : List Token) :
    ((l.filterMap pick).map (·.1)).Sublist l ∧ ∀ t x, (l.filterMap pick).count (t, x) =
      if meaning text t = some (says x) then l.count t else 0 := by
  induction l with
  | nil => simp
  | cons u rest ih =>
    obtain ⟨sub, counts⟩ := ih
    cases h : pick u with
    | none =>
      rw [List.filterMap_cons_none h]
      refine ⟨sub.cons _, fun t x => ?_⟩
      rw [counts]
      split
      · rename_i says_
        have other : u ≠ t := by
          rintro rfl
          rw [(same u u x).2 ⟨rfl, says_⟩] at h
          cases h
        rw [List.count_cons_of_ne other]
      · rfl
    | some found =>
      obtain ⟨v, y⟩ := found
      obtain ⟨rfl, saysY⟩ := (same u v y).1 h
      rw [List.filterMap_cons_some h]
      refine ⟨by simpa using sub, fun t x => ?_⟩
      rw [List.count_cons, counts]
      by_cases here : v = t
      · subst here
        by_cases says_ : meaning text v = some (says x)
        · have sameX : y = x := by
            have := (same v v x).2 ⟨rfl, says_⟩
            rw [h] at this
            cases this
            rfl
          simp [says_, sameX]
        · have otherX : y ≠ x := by
            rintro rfl
            exact says_ saysY
          simp [says_, otherX]
      · simp [here, List.count_cons_of_ne here]

theorem schedTokens_lists_the_sched_tokens : ListsTheTokensThatSay Meaning.sched schedTokens := by
  refine fun text r => picks_every_token _ text _ (fun t u x => ?_) _
  rcases meaning text t with _ | (_ | _ | _ | _) <;> simp [eq_comm]

theorem dueTokens_lists_the_due_tokens : ListsTheTokensThatSay Meaning.due dueTokens := by
  refine fun text r => picks_every_token _ text _ (fun t u x => ?_) _
  rcases meaning text t with _ | (_ | _ | _ | _) <;> simp [eq_comm]

theorem repeatTokens_lists_the_repeat_tokens : ListsTheTokensThatSay Meaning.repeats repeatTokens := by
  refine fun text r => picks_every_token _ text _ (fun t u x => ?_) _
  rcases meaning text t with _ | (_ | _ | _ | _) <;> simp [eq_comm]

def ListsTheInvalidTokens (list : Bytes → TaskSyntax → List Token) : Prop :=
  ∀ (text : Bytes) (r : TaskSyntax), (list text r).Sublist (r.lineTokens text) ∧
    ∀ t, (list text r).count t = if meaning text t = some .invalid then (r.lineTokens text).count t else 0

theorem invalidTokens_lists_the_invalid_tokens : ListsTheInvalidTokens invalidTokens := by
  intro text r
  refine ⟨List.filter_sublist, fun t => ?_⟩
  unfold invalidTokens
  rw [count_filter_iff]
  simp only [beq_iff_eq]

def LeavesTheFileAsItIs (stop : Bytes → Abort → Result) : Prop :=
  ∀ file why, (stop file why).base = file ∧ (stop file why).file = file ∧
    (stop file why).verdict = .aborted why

theorem stopped_leaves_the_file_as_it_is : LeavesTheFileAsItIs stopped := fun _ _ => ⟨rfl, rfl, rfl⟩

end AnthologyWriteback
