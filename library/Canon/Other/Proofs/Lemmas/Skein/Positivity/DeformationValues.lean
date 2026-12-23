import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Topology.SegmentHomotopy

/-!
# Deformations of diagrams from the values of their curves

A loop of a diagram deforms to any closed curve with a conjugate value in the fundamental group of
the free points, and an arc to any curve with the same germs at the ends and the same value
between them. So equations between values give deformations of diagrams.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_runsIn`;
* `Canon.MarkedSurface.CurveDiagram.exists_isDeformation`,
  `Canon.MarkedSurface.CurveDiagram.Deforms.of_segmentValue`.
-/

noncomputable section

open Set Function

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S)

/-- An interval of inner parameters of a curve runs in the free points. -/
lemma runsIn_curve {i : Fin D.numCurves} {s : Set ℝ} (hs : IsPreconnected s)
    (hsub : s ⊆ innerDomain (D.isArc i)) {x₀ : S.freePoints} {t : ℝ} (ht : t ∈ s)
    (hj : Joined x₀ ⟨D.curve i t, D.isTransverse.mem_freePoints (hsub ht)⟩) :
    RunsIn x₀ (D.curve i) s :=
  RunsIn.of_joined ((D.isTransverse.continuousOn i).mono (hsub.trans (innerDomain_subset _))) hs
    (fun _ hr => D.isTransverse.mem_freePoints (hsub hr)) ht hj

/-- Some base point sees an interval of inner parameters of a curve. -/
lemma exists_runsIn {i : Fin D.numCurves} {s : Set ℝ} (hs : IsPreconnected s)
    (hne : s.Nonempty) (hsub : s ⊆ innerDomain (D.isArc i)) :
    ∃ x₀ : S.freePoints, RunsIn x₀ (D.curve i) s :=
  let ⟨_, ht⟩ := hne
  ⟨⟨_, D.isTransverse.mem_freePoints (hsub ht)⟩, D.runsIn_curve hs hsub ht (Joined.refl _)⟩

/-- A loop moves to a closed curve with a conjugate value. -/
private lemma exists_loop_motion {i : Fin D.numCurves} (hi : D.isArc i = false)
    {c : ℝ → S.carrier} (hc : Periodic c 1) {x₀ : S.freePoints}
    (hD : RunsIn x₀ (D.curve i) univ) (hr : RunsIn x₀ c univ)
    (h : IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ c 0 1)) :
    ∃ G : ℝ → ℝ → S.carrier,
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ paramDomain (D.isArc i)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ innerDomain (D.isArc i), G u t ∈ S.freePoints) ∧
      (D.isArc i = false → ∀ u ∈ Icc (0 : ℝ) 1, Periodic (G u) 1) ∧
      (D.isArc i = true → ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (t ≤ δ ∨ 1 - δ ≤ t) → G u t = D.curve i t) ∧
      EqOn (G 0) (D.curve i) (paramDomain (D.isArc i)) ∧
      EqOn (G 1) c (paramDomain (D.isArc i)) := by
  obtain ⟨G, hG, hU, hp, h₀, h₁⟩ :=
    exists_periodic_homotopy_of_isConj hD hr (D.isTransverse.periodic hi) hc h
  exact ⟨G, hG.continuousOn, fun u _ t _ => hU u t, fun _ u _ => hp u,
    fun ha => by simp [hi] at ha, fun t _ => congrFun h₀ t, fun t _ => congrFun h₁ t⟩

/-- An arc moves to a curve with the same germs at the ends and the same value between them. -/
private lemma exists_arc_motion {i : Fin D.numCurves} (hi : D.isArc i = true)
    {c : ℝ → S.carrier} {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1 / 2)
    (hend : EqOn c (D.curve i) (Icc 0 d ∪ Icc (1 - d) 1)) {x₀ : S.freePoints}
    (hD : RunsIn x₀ (D.curve i) (Icc d (1 - d))) (hr : RunsIn x₀ c (Icc d (1 - d)))
    (h : segmentValue x₀ (D.curve i) d (1 - d) = segmentValue x₀ c d (1 - d)) :
    ∃ G : ℝ → ℝ → S.carrier,
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ paramDomain (D.isArc i)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ innerDomain (D.isArc i), G u t ∈ S.freePoints) ∧
      (D.isArc i = false → ∀ u ∈ Icc (0 : ℝ) 1, Periodic (G u) 1) ∧
      (D.isArc i = true → ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (t ≤ δ ∨ 1 - δ ≤ t) → G u t = D.curve i t) ∧
      EqOn (G 0) (D.curve i) (paramDomain (D.isArc i)) ∧
      EqOn (G 1) c (paramDomain (D.isArc i)) := by
  have hdom : paramDomain (D.isArc i) = Icc 0 1 := by simp [hi, paramDomain]
  have hdd : d ≤ 1 - d := by linarith
  obtain ⟨K, hK, hU, hK₀, hK₁, hKe⟩ := exists_homotopy_of_segmentValue_eq (by linarith) hD hr
    (hend (.inl ⟨hd₀.le, le_rfl⟩)).symm (hend (.inr ⟨le_rfl, by linarith⟩)).symm h
  let G : ℝ → ℝ → S.carrier := fun u t => if t ∈ Icc d (1 - d) then K u t else D.curve i t
  have hin : ∀ u, ∀ t ∈ Icc d (1 - d), G u t = K u t := fun u t ht => if_pos ht
  have hout : ∀ u, ∀ t, (t ≤ d ∨ 1 - d ≤ t) → G u t = D.curve i t := fun u t ht => by
    by_cases hm : t ∈ Icc d (1 - d)
    · rw [hin u t hm]
      rcases ht with ht | ht
      · rw [le_antisymm ht hm.1, (hKe u).1]
      · rw [le_antisymm hm.2 ht, (hKe u).2]
    · exact if_neg hm
  have hcD : ContinuousOn (D.curve i) (Icc 0 1) := hdom ▸ D.isTransverse.continuousOn i
  refine ⟨G, ?_, fun u _ t ht => ?_, fun ha => by simp [hi] at ha,
    fun _ => ⟨d, hd₀, fun u _ t _ ht => hout u t ht⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hmid : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ Icc d (1 - d)) :=
      hK.continuousOn.congr fun p hp => hin p.1 p.2 hp.2
    have hend' : ∀ s ⊆ Icc (0 : ℝ) 1, (∀ t ∈ s, t ≤ d ∨ 1 - d ≤ t) →
        ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ s) := fun s hs hs' =>
      (hcD.comp continuousOn_snd fun p hp => hs hp.2).congr fun p hp => hout p.1 p.2 (hs' _ hp.2)
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 d ∪ Icc d (1 - d) ∪ Icc (1 - d) 1 := by
      rw [Icc_union_Icc_eq_Icc hd₀.le hdd, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    rw [hdom, hsplit, prod_union, prod_union, ← hsplit]
    refine ((hend' _ (Icc_subset_Icc le_rfl (by linarith)) fun t ht => .inl ht.2).union_of_isClosed
      hmid (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)).union_of_isClosed
      (hend' _ (Icc_subset_Icc (by linarith) le_rfl) fun t ht => .inr ht.1)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)
  · by_cases hm : t ∈ Icc d (1 - d)
    · rw [hin u t hm]
      exact hU u t
    · exact (show G u t = D.curve i t from if_neg hm) ▸ D.isTransverse.mem_freePoints ht
  · by_cases hm : t ∈ Icc d (1 - d)
    · rw [hin 0 t hm, hK₀ hm]
    · exact if_neg hm
  · rw [hdom] at ht
    by_cases hm : t ∈ Icc d (1 - d)
    · rw [hin 1 t hm, hK₁ hm]
    · rw [show G 1 t = D.curve i t from if_neg hm]
      rcases not_and_or.1 hm with h' | h'
      · exact (hend (.inl ⟨ht.1, (not_le.1 h').le⟩)).symm
      · exact (hend (.inr ⟨(not_le.1 h').le, ht.2⟩)).symm

/-- Closed curves with conjugate values for the loops and curves with the same germs and values
for the arcs are reached by a deformation. -/
theorem exists_isDeformation {c : Fin D.numCurves → ℝ → S.carrier}
    (hloop : ∀ i, D.isArc i = false → Periodic (c i) 1 ∧ ∃ x₀ : S.freePoints,
      RunsIn x₀ (D.curve i) univ ∧ RunsIn x₀ (c i) univ ∧
        IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (c i) 0 1))
    (harc : ∀ i, D.isArc i = true → ∃ d, 0 < d ∧ d < 1 / 2 ∧
      EqOn (c i) (D.curve i) (Icc 0 d ∪ Icc (1 - d) 1) ∧ ∃ x₀ : S.freePoints,
        RunsIn x₀ (D.curve i) (Icc d (1 - d)) ∧ RunsIn x₀ (c i) (Icc d (1 - d)) ∧
          segmentValue x₀ (D.curve i) d (1 - d) = segmentValue x₀ (c i) d (1 - d)) :
    ∃ H, D.IsDeformation c H := by
  have h : ∀ i, ∃ G : ℝ → ℝ → S.carrier,
      ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ paramDomain (D.isArc i)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ innerDomain (D.isArc i), G u t ∈ S.freePoints) ∧
      (D.isArc i = false → ∀ u ∈ Icc (0 : ℝ) 1, Periodic (G u) 1) ∧
      (D.isArc i = true → ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (t ≤ δ ∨ 1 - δ ≤ t) → G u t = D.curve i t) ∧
      EqOn (G 0) (D.curve i) (paramDomain (D.isArc i)) ∧
      EqOn (G 1) (c i) (paramDomain (D.isArc i)) := fun i => by
    cases hi : D.isArc i
    · obtain ⟨hc, x₀, hD, hr, h⟩ := hloop i hi
      simpa only [hi] using D.exists_loop_motion hi hc hD hr h
    · obtain ⟨d, hd₀, hd₁, hend, x₀, hD, hr, h⟩ := harc i hi
      simpa only [hi] using D.exists_arc_motion hi hd₀ hd₁ hend hD hr h
  choose G h₁ h₂ h₃ h₄ h₅ h₆ using h
  exact ⟨G, h₁, h₂, h₃, h₄, h₅, h₆⟩

variable {D}

/-- Diagrams whose curves have the same values, up to the numbering, deform to each other. -/
theorem Deforms.of_segmentValue {D' : CurveDiagram S} (e : Fin D.numCurves ≃ Fin D'.numCurves)
    (he : ∀ i, D'.isArc (e i) = D.isArc i)
    (hloop : ∀ i, D.isArc i = false → ∃ x₀ : S.freePoints,
      RunsIn x₀ (D.curve i) univ ∧ RunsIn x₀ (D'.curve (e i)) univ ∧
        IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (D'.curve (e i)) 0 1))
    (harc : ∀ i, D.isArc i = true → ∃ d, 0 < d ∧ d < 1 / 2 ∧
      EqOn (D'.curve (e i)) (D.curve i) (Icc 0 d ∪ Icc (1 - d) 1) ∧ ∃ x₀ : S.freePoints,
        RunsIn x₀ (D.curve i) (Icc d (1 - d)) ∧ RunsIn x₀ (D'.curve (e i)) (Icc d (1 - d)) ∧
          segmentValue x₀ (D.curve i) d (1 - d) = segmentValue x₀ (D'.curve (e i)) d (1 - d)) :
    D.Deforms D' :=
  ⟨e, he, D.exists_isDeformation
    (fun i hi => ⟨D'.isTransverse.periodic ((he i).trans hi), hloop i hi⟩) harc⟩

end Canon.MarkedSurface.CurveDiagram
