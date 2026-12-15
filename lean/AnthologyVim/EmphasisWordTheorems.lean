import AnthologyVim.EmphasisWord
import AnthologyVim.UnitWordProof

namespace AnthologyVim

theorem maskClusters_widths (m : ClusterFacts) (d : Nat → Bool) (bi : Bool) (o : Nat)
    (cs : List (Nat × ClusterFacts)) : (maskClusters m d bi o cs).map (·.1) = cs.map (·.1) := by
  induction cs generalizing o with
  | nil => rfl
  | cons c rest ih => simp [maskClusters, ih]

theorem lineBoundsAux_length (base : Nat) (ls : List LineSpec) :
    (lineBoundsAux base ls).length = ls.length := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih => simp [lineBoundsAux, ih]

theorem zip_mask_toBuffer (lbs : List LineBounds) (ls : List ClassedLine)
    (f : LineBounds → ClassedLine → List (Nat × ClusterFacts))
    (hf : ∀ lb l, (f lb l).map (·.1) = l.clusters.map (·.1)) (hlen : lbs.length = ls.length) :
    ((lbs.zip ls).map fun (lb, l) => { l with clusters := f lb l }).map
        (fun l : ClassedLine => ({ clusters := l.clusters.map (·.1), breakLen := l.breakLen } : LineSpec)) =
      ls.map fun l => { clusters := l.clusters.map (·.1), breakLen := l.breakLen } := by
  induction ls generalizing lbs with
  | nil => cases lbs <;> rfl
  | cons l rest ih =>
    cases lbs with
    | nil => simp at hlen
    | cons lb lbs =>
      simp only [List.zip_cons_cons, List.map_cons, hf, List.cons.injEq, true_and]
      exact ih lbs (by simpa using hlen)

theorem maskDelimitersWith_toBuffer (p : EmphasisWordPolicy) (b : ClassedBuffer)
    (spans : List EmphasisSpan) (underscores : List Nat) :
    (b.maskDelimitersWith p spans underscores).toBuffer = b.toBuffer := by
  unfold ClassedBuffer.maskDelimitersWith ClassedBuffer.toBuffer
  congr 1
  exact zip_mask_toBuffer b.toBuffer.lineBounds b.lines
    (fun lb l => maskClusters p.maskFacts (p.isDelimiter spans underscores) p.masksByClusterIndex
      (if p.absoluteOffsets then lb.start else 0) l.clusters)
    (fun _ _ => maskClusters_widths _ _ _ _ _)
    (by simp only [BufferModel.lineBounds, ClassedBuffer.toBuffer, lineBoundsAux_length,
      List.length_map])

theorem emphasis_word_rejects_non_boundary : EmphasisWordRejectsNonBoundary .correct := by
  intro b spans underscores at_ h
  unfold ClassedBuffer.emphasisWordAtWith ClassedBuffer.wordAtWith
  rw [maskDelimitersWith_toBuffer]
  dsimp only
  rw [h]
  rfl


theorem maskClusters_classes (m : ClusterFacts) (d : Nat → Bool) (o : Nat)
    (cs : List (Nat × ClusterFacts)) :
    (maskClusters m d false o cs).map (·.2.wordClass) =
      cs.mapIdx fun j c =>
        if d (o + widthBefore (cs.map (·.1)) j) then m.wordClass else c.2.wordClass := by
  induction cs generalizing o with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨w, f⟩ := c
    simp only [maskClusters, List.map_cons, List.mapIdx_cons, wb_zero, Nat.add_zero,
      Bool.false_eq_true, ite_false, ih, wb_succ, Nat.add_assoc]
    cases d o <;> rfl

theorem maskClusters_unmasked (m : ClusterFacts) (o : Nat) (cs : List (Nat × ClusterFacts)) :
    maskClusters m (fun _ => false) false o cs = cs := by
  induction cs generalizing o with
  | nil => rfl
  | cons c rest ih => simp [maskClusters, ih]

theorem isDelimiter_correct (spans : List EmphasisSpan) (underscores : List Nat) (o : Nat) :
    EmphasisWordPolicy.correct.isDelimiter spans underscores o = spans.any (·.delimiterAt o) := by
  simp [EmphasisWordPolicy.isDelimiter, EmphasisWordPolicy.correct, EmphasisSpan.delimiterAtWith]

theorem emphasisClasses_eq (spans : List EmphasisSpan) (underscores : List Nat) (start : Nat)
    (cl : ClassedLine) :
    (maskClusters EmphasisWordPolicy.correct.maskFacts
        (EmphasisWordPolicy.correct.isDelimiter spans underscores) false start cl.clusters).map
        (·.2.wordClass) =
      emphasisClasses spans start cl := by
  rw [maskClusters_classes]
  unfold emphasisClasses
  simp only [isDelimiter_correct]
  rfl

theorem mask_line (b : ClassedBuffer) (spans : List EmphasisSpan) (underscores : List Nat)
    (k : Nat) (lb : LineBounds) (cl : ClassedLine)
    (hlb : b.toBuffer.lineBounds[k]? = some lb) (hcl : b.lines[k]? = some cl) :
    (b.maskDelimitersWith .correct spans underscores).lines[k]? =
      some { cl with clusters := (maskClusters EmphasisWordPolicy.correct.maskFacts
        (EmphasisWordPolicy.correct.isDelimiter spans underscores) false lb.start cl.clusters) } := by
  unfold ClassedBuffer.maskDelimitersWith
  simp [List.getElem?_map, List.getElem?_zip_eq_some, hlb, hcl, EmphasisWordPolicy.correct]
  exact ⟨lb, cl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem mask_without_spans (b : ClassedBuffer) (underscores : List Nat) :
    b.maskDelimitersWith .correct [] underscores = b := by
  have hd : EmphasisWordPolicy.correct.isDelimiter [] underscores = fun _ => false := by
    funext o
    rw [isDelimiter_correct]
    rfl
  have hlen : b.toBuffer.lineBounds.length = b.lines.length := by
    simp only [BufferModel.lineBounds, ClassedBuffer.toBuffer, lineBoundsAux_length, List.length_map]
  obtain ⟨lines⟩ := b
  unfold ClassedBuffer.maskDelimitersWith
  rw [hd]
  simp only [ClassedBuffer.mk.injEq, EmphasisWordPolicy.correct, ite_true, maskClusters_unmasked]
  exact List.map_snd_zip (by simp only at hlen; omega)

theorem emphasis_word_is_click_run : EmphasisWordIsClickRun .correct := by
  intro b spans underscores at_ k lb cl hwf hb hl hlb hcl
  have hbuf := maskDelimitersWith_toBuffer .correct b spans underscores
  have hline := mask_line b spans underscores k lb cl hlb hcl
  have H := word_at_is_click_run (b.maskDelimitersWith .correct spans underscores) at_ k lb _
    (by rw [hbuf]; exact hwf) (by rw [hbuf]; exact hb) (by rw [hbuf]; exact hl)
    (by rw [hbuf]; exact hlb) hline
  dsimp only at H ⊢
  rw [maskClusters_widths, emphasisClasses_eq] at H
  exact H

theorem emphasis_word_without_spans_is_word_at : EmphasisWordWithoutSpansIsWordAt .correct := by
  intro b underscores at_
  unfold ClassedBuffer.emphasisWordAtWith
  rw [mask_without_spans]
  rfl

end AnthologyVim
