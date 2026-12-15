import AnthologyVim.EmphasisWord

set_option warn.sorry false

namespace AnthologyVim

theorem emphasis_word_is_click_run : EmphasisWordIsClickRun .correct := sorry

theorem emphasis_word_without_spans_is_word_at :
    EmphasisWordWithoutSpansIsWordAt .correct := sorry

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

end AnthologyVim
