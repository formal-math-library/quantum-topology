import Canon.Other.Proofs.Lemmas.Skein.BandModel.PieceGraph

/-!
# A band graph with one band in a chart

Two small squares on a line in a plane chart, joined by a straight band, form a band graph.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- An oriented surface with a point has a band graph with exactly one band. -/
theorem exists_bandGraph_one (o : ManifoldOrientation I F) (hE : finrank ℝ E = 2) (x : F) :
    ∃ G : BandData F, IsBandGraph o G ∧ 0 < G.numEdges := by
  obtain ⟨W, φ, hW, -, -⟩ := exists_isPiece o hE (x := x) Filter.univ_mem
  obtain ⟨p₀, hp₀⟩ := hW.source_nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_source p₀ hp₀
  set ε := δ / 32 with hεd
  have hε : 0 < ε := by positivity
  -- the positions of the squares and of the band
  let g : ℝ → ℝ → Plane → Plane := fun a w p =>
    affineFrame (p₀ + (ε * a) • axisVec) (ε • axisVec) ((ε * w) • crossVec) p
  have harea : ∀ w : ℝ, area (ε • axisVec) ((ε * w) • crossVec) = ε * (ε * w) := fun w => by
    simp [area, axisVec, crossVec]
  have hval : ∀ a w (p : Plane), g a w p =
      !₂[p₀ 0 + ε * (a + p 0), p₀ 1 + ε * (w * p 1)] := fun a w p => by
    ext i; fin_cases i <;> simp [g, affineFrame, axisVec, crossVec] <;> ring
  have hpatch : ∀ (a w : ℝ) (s : Set Plane), 0 < w → IsOpen s →
      (∀ p ∈ s, |a + p 0| < 11 ∧ |w * p 1| < 11) → IsPositivePatch o s (φ ∘ g a w) := by
    intro a w s hw hs hb
    have hne : area (ε • axisVec) ((ε * w) • crossVec) ≠ 0 := by rw [harea]; positivity
    refine hW.isPlaneChart.isPositivePatch.comp φ.open_source hs
      (contDiff_affineFrame _ _ _).contDiffOn (fun p hp => hball ?_)
      (injective_affineFrame hne).injOn fun p _ => by
        rw [det_fderiv_affineFrame, harea]; positivity
    obtain ⟨h0, h1⟩ := hb p hp
    rw [Metric.mem_ball, hval, EuclideanSpace.dist_eq, Real.sqrt_lt' hδ]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    have h0' := sq_lt_sq' (abs_lt.1 h0).1 (abs_lt.1 h0).2
    have h1' := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
    have hε2 : 0 < ε ^ 2 := by positivity
    have hδ2 : δ ^ 2 = 1024 * ε ^ 2 := by rw [hεd]; ring
    nlinarith
  have hvb : ∀ a, |a| ≤ 7 → ∀ p ∈ vertexBox, |a + p 0| < 11 ∧ |(1 : ℝ) * p 1| < 11 :=
    fun a ha p hp => ⟨(abs_add_le _ _).trans_lt (by linarith [hp 0]),
      by rw [one_mul]; linarith [hp 1]⟩
  let a : Fin 2 → ℝ := ![0, 7]
  let G : BandData F :=
    ⟨2, 1, fun v => φ ∘ g (a v) 1, fun _ => φ ∘ g 1 (1 / 2), fun _ => 0, fun _ => 1, fun _ => 0,
      fun _ => 2, 1 / 2, fun _ => 5⟩
  have ha : ∀ v, |a v| ≤ 7 := fun v => by fin_cases v <;> norm_num [a]
  have hpv : ∀ v, IsPositivePatch o vertexBox (φ ∘ g (a v) 1) := fun v =>
    hpatch _ _ _ one_pos isOpen_vertexBox (hvb _ (ha v))
  have hpb : IsPositivePatch o (bandBox 5) (φ ∘ g 1 (1 / 2)) :=
    hpatch 1 (1 / 2) _ (by norm_num) (isOpen_bandBox 5) fun p hp =>
      ⟨abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hp.2.2]⟩
  have hsrc : ∀ (a w : ℝ) (p : Plane), |a + p 0| < 11 → |w * p 1| < 11 →
      g a w p ∈ φ.source := fun a w p h0 h1 => hball (by
    rw [Metric.mem_ball, hval, EuclideanSpace.dist_eq, Real.sqrt_lt' hδ]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    have h0' := sq_lt_sq' (abs_lt.1 h0).1 (abs_lt.1 h0).2
    have h1' := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
    have hε2 : 0 < ε ^ 2 := by positivity
    have hδ2 : δ ^ 2 = 1024 * ε ^ 2 := by rw [hεd]; ring
    nlinarith)
  refine ⟨G, ⟨by norm_num [G], by norm_num [G], fun _ => by norm_num [G], hpv,
    fun v v' hne => disjoint_left.2 ?_, fun _ => hpb, fun e e' hne => absurd
        (Subsingleton.elim e e') hne,
    fun e p _ _ => ?_, fun e p _ _ => ?_, fun e v p hp => ?_⟩, by norm_num [G]⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have h := φ.injOn (hsrc _ _ q (hvb _ (ha v') q hq).1 (hvb _ (ha v') q hq).2)
      (hsrc _ _ p (hvb _ (ha v) p hp).1 (hvb _ (ha v) p hp).2) hpq
    rw [hval, hval] at h
    have h0 := congrArg (fun r : Plane => r 0) h
    simp [hε.ne'] at h0
    obtain ⟨p1, p2⟩ := abs_lt.1 (hp 0)
    obtain ⟨q1, q2⟩ := abs_lt.1 (hq 0)
    fin_cases v <;> fin_cases v'
    all_goals first | exact hne rfl | (simp [a] at h0; linarith)
  · show φ (g 1 (1 / 2) p) = φ (g 0 1 (outPort 0 (1 / 2) p))
    rw [hval, hval]
    congr 1
    ext i; fin_cases i <;> simp [outPort, quarterTurn]
  · show φ (g 1 (1 / 2) p) = φ (g 7 1 (inPort 2 (1 / 2) 5 p))
    rw [hval, hval]
    congr 1
    ext i; fin_cases i <;> simp [inPort, quarterTurn]
    left; ring
  · rintro ⟨q, hq, hqp⟩
    have hq' : q ∈ vertexBox := fun i => (hq i).trans_lt (by norm_num)
    have hp' : |(1 : ℝ) + p 0| < 11 ∧ |(1 / 2 : ℝ) * p 1| < 11 :=
      ⟨abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hp.2.2]⟩
    have h := φ.injOn (hsrc _ _ q (hvb _ (ha v) q hq').1 (hvb _ (ha v) q hq').2)
      (hsrc _ _ p hp'.1 hp'.2) hqp
    rw [hval, hval] at h
    have h0 := congrArg (fun r : Plane => r 0) h
    simp [hε.ne'] at h0
    obtain ⟨q1, q2⟩ := abs_le.1 (hq 0)
    fin_cases v <;> simp [a] at h0
    · exact .inl ⟨by linarith, rfl⟩
    · refine .inr ⟨?_, rfl⟩
      show (5 : ℝ) ≤ p 0
      linarith

end Canon.Skein.BandModel
