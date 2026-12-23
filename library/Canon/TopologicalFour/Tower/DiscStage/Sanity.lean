import Canon.TopologicalFour.Tower.DiscStage
import Canon.TopologicalFour.Tower.FramedPiece.Sanity

/-!
# Tests for disc stages and tip regions

An embedded disc is no disc block; every disc of a stage has two plumbings at least.  The rounded
corner contains the two sides of the corner and not its outer vertex.  A tip circle changes from
one sheet to the other, its fibre coordinates change places between base and fibre, and the
attaching region lies in the rounded thickening.
-/

noncomputable section

namespace TopologicalFour.DiscStageSanity

open scoped Manifold ContDiff
open Set Metric
open FramedPiece (circlePoint)
open Plumbing (cornerProfile)

/-- The points `circlePoint t` lie on the unit circle. -/
theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  simp [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The two sides of the corner lie in the profile, its outer vertex does not. -/
theorem cornerProfile_values :
    (∀ s ∈ Icc (1 : ℝ) 2, ((1 : ℝ), s) ∈ cornerProfile ∧ (s, (1 : ℝ)) ∈ cornerProfile) ∧
      ((2 : ℝ), (2 : ℝ)) ∉ cornerProfile := by
  refine ⟨fun s hs => ⟨⟨⟨by norm_num, hs⟩, ?_⟩, ⟨⟨hs, by norm_num⟩, ?_⟩⟩, fun h => ?_⟩
  · norm_num [expNegInvGlue.nonneg]
  · norm_num [expNegInvGlue.nonneg]
  · have h2 := h.2
    norm_num [expNegInvGlue.zero_of_nonpos] at h2
    exact absurd h2 (not_le.2 (expNegInvGlue.pos_of_pos one_pos))

/-- At radius `2` of one side the profile has only the corner of that side. -/
theorem eq_one_of_mem_cornerProfile {r : ℝ} (h : (r, (2 : ℝ)) ∈ cornerProfile) : r = 1 := by
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := h
  by_contra hne
  have hlt : 2 - r < 1 := by
    have : 1 < r := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith
  simp [expNegInvGlue.zero_of_nonpos le_rfl] at h3
  rcases le_or_gt (2 - r) 0 with h0 | h0
  · rw [expNegInvGlue.zero_of_nonpos h0] at h3
    exact absurd h3 (not_le.2 (expNegInvGlue.pos_of_pos one_pos))
  · simp only [expNegInvGlue, h0.not_ge, if_false, show ¬(1 : ℝ) ≤ 0 by norm_num,
      Real.exp_le_exp, neg_le_neg_iff, inv_one] at h3
    exact absurd h3 (not_le.2 ((one_lt_inv₀ h0).2 hlt))

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} {D : ι → FramedPiece M}
  {P : Plumbing fun i => (D i).tube} {C : FramedPiece M} {k : Fin P.count}

/-- Every disc of a stage has a positive and a negative plumbing. -/
theorem exists_both_signs (hP : P.IsDiscStage) (i : ι) :
    (∃ k, P.sheet k false = i ∧ P.PreservesOrientation k false) ∧
      ∃ k, P.sheet k false = i ∧ ¬ P.PreservesOrientation k false := by
  obtain ⟨k, hk⟩ := hP.exists_plumbing i
  have hcard := hP.card_eq i
  by_cases hs : P.PreservesOrientation k false
  · refine ⟨⟨k, hk, hs⟩, ?_⟩
    have : 0 < Nat.card {k // P.sheet k false = i ∧ P.PreservesOrientation k false} :=
      Nat.card_pos_iff.2 ⟨⟨⟨k, hk, hs⟩⟩, inferInstance⟩
    obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.1 (hcard ▸ this)).1
    exact ⟨l, hl⟩
  · refine ⟨?_, ⟨k, hk, hs⟩⟩
    have : 0 < Nat.card {k // P.sheet k false = i ∧ ¬ P.PreservesOrientation k false} :=
      Nat.card_pos_iff.2 ⟨⟨⟨k, hk, hs⟩⟩, inferInstance⟩
    obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.1 (hcard.symm ▸ this)).1
    exact ⟨l, hl⟩

/-- The pieces of a disc stage have no curves to attach anything to. -/
theorem isEmpty_curves (hP : P.IsDiscStage) (i : ι) : IsEmpty (Fin (D i).genus × Bool) := by
  rw [hP.genus_zero i]; infer_instance

/-- Two different discs of a stage do not meet, up to radius `2`. -/
theorem tube_ne (hP : P.IsDiscStage) {i j : ι} (hij : i ≠ j)
    (p : (D i).carrier × EuclideanSpace ℝ (Fin 2)) (q : (D j).carrier × EuclideanSpace ℝ (Fin 2))
    (hp : ‖p.2‖ ≤ 2) (hq : ‖q.2‖ ≤ 2) : (D i).tube p ≠ (D j).tube q := by
  intro he
  rcases hP.eq_or_plumbed_two ⟨i, p⟩ ⟨j, q⟩ hp hq he with h | ⟨k, b, a, -, a', -, h1, h2⟩
  · exact hij (congrArg Sigma.fst h)
  · have e1 : i = P.sheet k b := congrArg Sigma.fst h1
    have e2 : j = P.sheet k (!b) := congrArg Sigma.fst h2
    cases b
    · exact hij (e1.trans ((hP.sheet_eq k).trans e2.symm))
    · exact hij (e1.trans ((hP.sheet_eq k).symm.trans e2.symm))

/-- The tip circle starts on the first sheet, at angle `0` on radius `2`, and its first fibre
coordinate moves along the circle of that radius. -/
theorem tube_bound_start (h : C.IsAttachedAtTip P k) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u ∈ Icc (-1 : ℝ) 1,
      C.tube (C.bound 1, !₂[u, 0]) = (D (P.sheet k false)).tube
        (P.chart k false ((2 : ℝ) • circlePoint (σ * u)), circlePoint 0) := by
  obtain ⟨i, strip, σ, φ, r, s, hσ, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, hs, -, hw⟩ := h
  refine ⟨σ, hσ, fun u hu => ?_⟩
  have hmem : !₂[u, (0 : ℝ)] ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_le] using hu
  have h2 := (hw _ hmem).2 2 ⟨by norm_num, le_rfl⟩
  rw [show Real.pi * 2 = 2 * Real.pi by ring, Circle.exp_two_pi] at h2
  simpa [hr, hs] using h2

/-- At the other end of the strip the same coordinate moves along the fibre of the other
sheet. -/
theorem tube_bound_middle (h : C.IsAttachedAtTip P k) (hP : P.IsDiscStage) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u ∈ Icc (-1 : ℝ) 1,
      C.tube (C.bound (Circle.exp Real.pi), !₂[u, 0]) = (D (P.sheet k true)).tube
        (P.chart k true ((2 : ℝ) • circlePoint 0), circlePoint (σ * u)) := by
  obtain ⟨i, strip, σ, φ, r, s, hσ, -, -, -, -, -, -, -, -, -, -, -, hr, hs, -, -, -, hw⟩ := h
  refine ⟨σ, hσ, fun u hu => ?_⟩
  have hmem : !₂[u, (0 : ℝ)] ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_le] using hu
  have h1 := (hw _ hmem).2 1 ⟨le_rfl, by norm_num⟩
  rw [mul_one] at h1
  rw [h1, hr, hs, one_smul]
  simpa using hP.tube_eq_two k (circlePoint (σ * u))
    (by simp [norm_circlePoint]) ((2 : ℝ) • circlePoint 0)
    (by simp [norm_smul, norm_circlePoint])

/-- The attaching region lies in the thickening with rounded corners. -/
theorem attachingRegion_subset (h : C.IsAttachedAtTip P k) :
    C.attachingRegion ⊆ P.thickening := by
  obtain ⟨i, strip, σ, φ, r, s, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrs, hw⟩ := h
  rintro _ ⟨⟨x, w⟩, ⟨hx, hwball⟩, rfl⟩
  rw [← C.range_bound] at hx
  obtain ⟨θ, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 2, Circle.exp (Real.pi * t) = θ := by
    rcases le_or_gt 0 (Complex.arg θ) with ha | ha
    · refine ⟨Complex.arg θ / Real.pi, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_iff₀ Real.pi_pos]
        linarith [Complex.arg_le_pi (θ : ℂ), Real.pi_pos]
      · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
    · refine ⟨Complex.arg θ / Real.pi + 2, ⟨?_, ?_⟩, ?_⟩
      · rw [← sub_le_iff_le_add, le_div_iff₀ Real.pi_pos]
        linarith [Complex.neg_pi_lt_arg (θ : ℂ), Real.pi_pos]
      · linarith [div_neg_of_neg_of_pos ha Real.pi_pos]
      · rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero,
          show Real.pi * 2 = 2 * Real.pi by ring, Circle.exp_add, Circle.exp_two_pi, mul_one,
          Circle.exp_arg]
  rcases le_total t 1 with ht1 | ht1
  · rw [(hw w hwball).1 t ⟨ht.1, ht1⟩]
    exact Or.inl (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by simp [norm_circlePoint]⟩, rfl⟩)
  · rw [(hw w hwball).2 t ⟨ht1, ht.2⟩]
    obtain ⟨hr, hs, he⟩ := hrs t ⟨ht1, ht.2⟩
    refine Or.inr (mem_iUnion.2 ⟨k, (_, _), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩)
    · simpa [norm_smul, norm_circlePoint, abs_of_nonneg (zero_le_one.trans hr.1)] using hr
    · simpa [norm_smul, norm_circlePoint, abs_of_nonneg (zero_le_one.trans hs.1)] using hs
    · simp [norm_smul, norm_circlePoint, abs_of_nonneg (zero_le_one.trans hr.1),
        abs_of_nonneg (zero_le_one.trans hs.1), he]

end

/-- Non-example: an embedded handle is not a disc block. -/
theorem not_isDiscStage_standardHandle
    (P : Plumbing fun _ : Unit => FramedPieceSanity.standardHandle.tube) : ¬ P.IsDiscStage := by
  intro hP
  obtain ⟨k, -⟩ := hP.exists_plumbing ()
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := by simp
  have he : P.chart k false 0 = P.chart k true 0 := congrArg Prod.fst
    (FramedPieceSanity.standardHandle_injective (P.tube_eq k 0 h0 0 h0))
  refine Set.disjoint_left.1 (P.disjoint_chart (i := (k, false)) (j := (k, true)) (by simp))
    ⟨0, h0, rfl⟩ ⟨0, h0, ?_⟩
  simp only [he]

end TopologicalFour.DiscStageSanity

end
