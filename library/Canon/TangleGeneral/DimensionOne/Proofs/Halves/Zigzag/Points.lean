import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Placed
import Canon.TangleGeneral.Generation.Proofs.OpenCurve.Jets

/-!
# The horizontal points of the stages

At the time zero the horizontal points of the stages are minima and marked maxima, at the time
one there is none, and none over a selection with a single interval in some direction.

## Main results

* `TangleGeneral.DimensionOne.StageData.hasPoints_extremum`: at the time zero only extrema.
* `TangleGeneral.DimensionOne.StageData.hasPoints_noPoint`: at the time one none.
* `TangleGeneral.DimensionOne.hasPoints_noPoint_of_single`: none over a single interval.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

namespace ZigStage

variable (Z : ZigStage)

/-- **The second derivative at a critical point** has the sign of the parameter. -/
theorem exists_second_deriv {τ : ℝ} (h : zigSlope Z.mix Z.centre Z.factor τ = 0) :
    ∃ P, 0 < P ∧ iteratedDeriv 2 Z.height τ = τ * P := by
  obtain ⟨hm₀, hm₁⟩ := Z.isParams.mem
  obtain ⟨ha, ha'⟩ := Z.isParams.factor
  have e : iteratedDeriv 2 Z.height τ = deriv (zigSlope Z.mix Z.centre Z.factor) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv Z.height = zigSlope Z.mix Z.centre Z.factor from
        funext fun x ↦ (hasDerivAt_zigMix Z.mix Z.centre Z.factor x).deriv]
  rw [e]
  rcases hm₁.eq_or_lt with hm | hm
  · refine ⟨6 * Z.factor, by linarith, ?_⟩
    have hf : zigSlope Z.mix Z.centre Z.factor =
        fun x ↦ 3 * Z.factor * (x ^ 2 - Z.centre) := funext fun x ↦ by
      rw [zigSlope, hm]
      ring
    rw [hf, (((hasDerivAt_pow 2 τ).sub_const Z.centre).const_mul (3 * Z.factor)).deriv]
    norm_num
    ring
  · have hτ := Z.abs_eq_of_slope_eq_zero hm h
    refine ⟨4 * (1 - Z.mix) / (3 / 4) + 6 * Z.mix * Z.factor, by
      have := mul_nonneg hm₀ (show 0 ≤ Z.factor by linarith)
      linarith, ?_⟩
    have hz : HasDerivAt zigHeightSlope (4 * (τ / (3 / 4))) τ := by
      rcases eq_or_eq_neg_of_abs_eq hτ with rfl | rfl
      · refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ ↦ 4 * (x - 3 / 4)) ?_
          (Filter.mem_of_superset (Ioi_mem_nhds (show (1 / 8 : ℝ) < 3 / 4 by norm_num))
            fun x (hx : 1 / 8 < x) ↦ ?_)
        · simpa using ((hasDerivAt_id (3 / 4 : ℝ)).sub_const (3 / 4 : ℝ)).const_mul (4 : ℝ)
        · show zigHeightSlope x = _
          rw [zigHeightSlope_of_abs (hx.le.trans (le_abs_self x)), abs_of_pos (by linarith)]
      · refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ ↦ 4 * (-x - 3 / 4)) ?_
          (Filter.mem_of_superset (Iio_mem_nhds (show (-(3 / 4) : ℝ) < -(1 / 8) by norm_num))
            fun x (hx : x < -(1 / 8)) ↦ ?_)
        · exact (((hasDerivAt_id _).neg.sub_const (3 / 4 : ℝ)).const_mul (4 : ℝ)).congr_deriv
            (by norm_num)
        · show zigHeightSlope x = _
          rw [zigHeightSlope_of_abs ((show (1 / 8 : ℝ) ≤ -x by linarith).trans (neg_le_abs x)),
            abs_of_neg (by linarith)]
    refine ((hz.const_mul (1 - Z.mix)).add ((((hasDerivAt_pow 2 τ).sub_const
      Z.centre).const_mul (3 * Z.factor)).const_mul Z.mix) |>.deriv).trans ?_
    norm_num
    ring

/-- The horizontal coordinate has the sign of the parameter. -/
theorem mul_cross_nonneg (τ : ℝ) : 0 ≤ τ * Z.cross τ := by
  have h0 : birthAcross 0 = 0 := by
    rw [birthAcross, show ((0 : ℝ) + 2) / 4 = 1 / 2 by norm_num,
      Canon.smoothTransition_half, sub_self]
  have hb : 0 ≤ τ * birthAcross τ := by
    rcases le_total 0 τ with h | h
    · exact mul_nonneg h (h0.symm.le.trans (monotone_birthAcross h))
    · exact mul_nonneg_of_nonpos_of_nonpos h ((monotone_birthAcross h).trans h0.le)
  rw [cross, mul_add, ← mul_assoc, ← mul_assoc, mul_comm τ Z.fade, mul_assoc, mul_comm τ Z.tilt,
    mul_assoc]
  exact add_nonneg (mul_nonneg Z.fade_mem.1 hb) (mul_nonneg Z.tilt_nonneg (mul_self_nonneg τ))

end ZigStage

/-- **Over a single interval in some direction a placed curve has no horizontal point.** -/
theorem hasPoints_noPoint_of_single {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    {C : OpenCurve I} (hI : C.IsPlaced) (σ : MarkedSimplex kk l)
    (hσ : σ.toTangSimplex = C.tangle hI)
    (h : ∃ i, ∀ s, (I i).b (Fin.last _) s ≤ (I i).b 0 s) : σ.HasPoints noPoint := by
  intro x hx hh
  rw [hσ] at hh
  have hx' : x ∈ (C.tangle hI).M := hσ ▸ hx
  obtain ⟨hd, he⟩ := C.coord_spec hx'
  have hv := (C.isHorizontal_iff hI hx').1 hh
  have hbox : (C.path (C.coord x.2, x.2.2.1), x.2.2) ∈ boxFamily I := he ▸ hx'.1
  obtain ⟨i, hi⟩ := h
  have hi' := (hbox i).2.trans_le (hi x.2.2)
  cases i using Fin.lastCases with
  | cast i => exact lt_irrefl _ ((hI.avoid _ _ hd hbox i 0 (hbox i.castSucc).1.le).trans hi')
  | last => exact hI.transverse _ _ hd hbox 0 (hbox _).1.le hi'.le hv

/-- Beside the maximum the cutoffs, times the sign, are nonnegative and are one at the extremum. -/
theorem mul_zigCutoff_of_mul_neg {σ a τ : ℝ} (hs : σ * σ = 1) (hτ : σ * τ < 0) (hX : 0 ≤ τ * a) :
    0 ≤ σ * zigCutoff σ a ∧ (|a| = 1 / 4 → σ * zigCutoff σ a = 1) := by
  unfold zigCutoff
  rw [mul_add, mul_left_comm, hs, mul_one]
  rcases mul_self_eq_one_iff.1 hs with e | e
  · rw [e, one_mul]
    refine ⟨add_nonneg (le_max_left _ _) (le_max_left _ _), fun h0 ↦ ?_⟩
    have : a = -(1 / 4) := by
      rcases eq_or_eq_neg_of_abs_eq h0 with h' | h'
      · exfalso
        rw [e, one_mul] at hτ
        nlinarith
      · exact h'
    rw [this]
    norm_num
  · have ha : 0 ≤ a := by
      rw [e] at hτ
      by_contra hn
      nlinarith
    rw [max_eq_left (b := 1 - 16 * (a + 1 / 4) ^ 2) (by nlinarith), mul_zero, add_zero]
    refine ⟨le_max_left _ _, fun h0 ↦ ?_⟩
    rw [show a = 1 / 4 by rw [← h0, abs_of_nonneg ha]]
    norm_num

namespace StageData

variable (D : StageData k l) {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- The factor of the mark on the stage. -/
theorem markFactor_path (τ : ℝ) (s : ExtSimplex l) : D.markFactor (D.path (τ, s.1), s) =
    (1 - smoothTransition (2 * D.straight s.1)) * (1 - smoothTransition (3 * D.time s.1)) *
        zigCutoff D.sign ((D.stage s.1).across τ / max (1 / 2) (D.stage s.1).span) +
      smoothTransition (2 * D.straight s.1) * D.sign := by
  have hd : D.dir s.1 ⬝ᵥ D.dir s.1 ≠ 0 := D.member.dotProduct_dir_ne_zero s
  have ha : D.member.along (D.path (τ, s.1), s.1) = (D.stage s.1).across τ := by
    rw [Member.along_val, show D.member.dir s.1 = D.dir s.1 from rfl]
    simp only [path_castSucc]
    rw [show (fun i ↦ D.acrossAt (τ, s.1) * D.dir s.1 i) = D.acrossAt (τ, s.1) • D.dir s.1 from
      rfl, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hd, mul_one]
    rfl
  rw [markFactor, ha]

/-- At the time zero no critical point is at the parameter zero. -/
theorem ne_zero_of_slope_eq_zero {τ : ℝ} {s : ExtSimplex l} (ht : D.time s.1 = 0)
    (hz : zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ = 0) : τ ≠ 0 := by
  intro e
  rw [e, zigSlope] at hz
  have hc' : 0 < (D.stage s.1).centre := by
    show 0 < stageCentre (D.time s.1, D.straight s.1)
    rw [ht]
    exact (stageCentre_ends _).1
  have hh0 := zigHeightSlope_le (τ := 0) (by norm_num)
  obtain ⟨hm₀, hm₁⟩ := (D.stage s.1).isParams.mem
  have hac : 0 < (D.stage s.1).factor * (D.stage s.1).centre :=
    mul_pos (by linarith [(D.stage s.1).isParams.factor.1]) hc'
  rcases hm₀.eq_or_lt with hm | hm
  · rw [← hm] at hz
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hh0 (sub_nonneg.2 hm₁), mul_pos hm hac]

/-- At the time zero the mark at a critical point of the sign of a maximum does not vanish. -/
theorem sign_mul_markFactor_pos {τ : ℝ} {s : ExtSimplex l} (ht : D.time s.1 = 0)
    (h : zigSlope (D.stage s.1).mix (D.stage s.1).centre (D.stage s.1).factor τ = 0)
    (hτ : D.sign * τ < 0) : 0 < D.sign * D.markFactor (D.path (τ, s.1), s) := by
  have hV₀ := smoothTransition.nonneg (2 * D.straight s.1)
  have hV₁ := smoothTransition.le_one (2 * D.straight s.1)
  set V := smoothTransition (2 * D.straight s.1) with hV
  have hspan : (D.stage s.1).span = 1 := by
    simp [stage, stageAt, stageSpan, ht]
  have hmix : (D.stage s.1).mix = V := by
    simp [stage, stageAt, stageMix, ht, hV]
  rw [markFactor_path, ht, mul_zero, smoothTransition.zero, sub_zero, mul_one, hspan,
    max_eq_right (by norm_num), div_one, ← hV, mul_add, ← mul_assoc, mul_comm D.sign,
    mul_assoc, ← mul_assoc D.sign, mul_comm D.sign V, mul_assoc V, D.sign_mul_sign, mul_one]
  rcases hV₁.eq_or_lt with h1 | h1
  · rw [h1]
    norm_num
  have hm : (D.stage s.1).mix < 1 := hmix ▸ h1
  have hz : |τ| = 3 / 4 := (D.stage s.1).abs_eq_of_slope_eq_zero hm h
  have hX : 0 ≤ τ * (D.stage s.1).across τ ∧
      (V = 0 → |(D.stage s.1).across τ| = 1 / 4) := by
    rw [ZigStage.across, hspan, one_mul, hmix]
    have e₁ : zigAcross (3 / 4) = 1 / 4 := by
      rw [zigAcross, bend_of_half_le (τ := 3 / 4 + 3 / 4) (by norm_num), sub_self,
        bend_eq_self (τ := 0) (by norm_num)]
      norm_num
    have e₂ : zigAcross (-(3 / 4)) = -(1 / 4) := by
      rw [zigAcross, bend_of_le_neg_half (τ := -(3 / 4) - 3 / 4) (by norm_num),
        bend_eq_self (τ := -(3 / 4) + 3 / 4) (by norm_num)]
      norm_num
    have hc := mul_nonneg hV₀ ((D.stage s.1).mul_cross_nonneg τ)
    rcases eq_or_eq_neg_of_abs_eq hz with rfl | rfl
    · rw [e₁]
      refine ⟨by linarith, fun h0 ↦ by rw [h0]; norm_num⟩
    · rw [e₂]
      refine ⟨by linarith, fun h0 ↦ by rw [h0]; norm_num⟩
  have hcut := mul_zigCutoff_of_mul_neg D.sign_mul_sign hτ hX.1
  rcases hV₀.eq_or_lt with h0 | h0
  · rw [hcut.2 (hX.2 h0.symm), ← h0]
    norm_num
  · nlinarith [mul_nonneg (sub_nonneg.2 hV₁) hcut.1]

/-- **At the time zero the horizontal points are minima and marked maxima.** -/
theorem hasPoints_extremum (hI : (D.curve I).IsPlaced)
    (ht : ∀ s : ExtSimplex l, D.time s.1 = 0) : (D.marked hI).HasPoints extremumPoint := by
  intro x hx hh
  obtain ⟨-, he⟩ := (D.curve I).coord_spec hx
  set τ := (D.curve I).coord x.2 with hτdef
  have hz := (D.velocity_last_eq_zero_iff I τ x.2.2).1 (((D.curve I).isHorizontal_iff hI hx).1 hh)
  obtain ⟨P, hP, h2⟩ := (D.stage x.2.2.1).exists_second_deriv hz
  have hc := (D.curve I).isCurveAt hI hx
  have hj : heightDeriv ((D.curve I).parameterAt x) 2 = D.sign * (τ * P) := by
    rw [OpenCurve.heightDeriv_parameterAt, ← hτdef, ← h2]
    have e : (fun t ↦ (D.curve I).path (t, x.2.2.1) (Fin.last k)) =
        fun t ↦ D.offset x.2.2.1 + D.sign * (D.stage x.2.2.1).height t :=
      funext fun t ↦ (D.path_last t x.2.2.1).trans (add_comm _ _)
    rw [e, iteratedDeriv_const_add (by norm_num : 0 < 2), iteratedDeriv_const_mul_field]
  have hτ0 : τ ≠ 0 := D.ne_zero_of_slope_eq_zero (ht x.2.2) hz
  rcases lt_or_gt_of_ne (mul_ne_zero D.sign_ne_zero hτ0) with h | h
  · refine Or.inr ⟨hh, _, hc, by rw [hj, ← mul_assoc]; exact mul_neg_of_neg_of_pos h hP, ?_⟩
    have hpath : x.2.1 = D.path (τ, x.2.2.1) := he
    show (D.markAtPoint (x.2.1, x.2.2)) ⬝ᵥ _ ≠ 0
    have hd : deriv ((D.curve I).parameterAt x) 0 = (D.curve I).velocity (τ, x.2.2.1) := by
      refine HasDerivAt.deriv ?_
      exact ((D.contDiff_path.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (f := fun t : ℝ ↦ ((τ + t, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)))
        (((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 x.2.2.1)) (by simp))
    rw [hd, velocity_curve, markAtPoint, hpath, smul_dotProduct, smul_eq_mul]
    refine mul_ne_zero (fun e0 ↦ ?_) ?_
    · have := D.sign_mul_markFactor_pos (ht x.2.2) hz h
      rw [e0, mul_zero] at this
      exact lt_irrefl _ this
    · simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul,
        add_zero, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_left_comm (D.dir x.2.2.1 i) _ _, ← Finset.mul_sum]
      exact mul_ne_zero ((D.stage x.2.2.1).deriv_across_pos_of_slope_eq_zero hz).ne'
        (D.member.dotProduct_dir_ne_zero x.2.2)
  · exact Or.inl ⟨hh, _, hc, by rw [hj, ← mul_assoc]; exact mul_pos h hP⟩

/-- **At the time one there is no horizontal point.** -/
theorem hasPoints_noPoint (hI : (D.curve I).IsPlaced)
    (ht : ∀ s : ExtSimplex l, D.time s.1 = 1) : (D.marked hI).HasPoints noPoint := by
  intro x hx hh
  have hz := (D.velocity_last_eq_zero_iff I _ x.2.2).1 (((D.curve I).isHorizontal_iff hI hx).1 hh)
  have hm : (D.stage x.2.2.1).mix = 1 := by
    simp [stage, stageAt, stageMix, ht,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 by norm_num)]
  have hc : (D.stage x.2.2.1).centre < 0 := by
    show stageCentre (D.time x.2.2.1, D.straight x.2.2.1) < 0
    rw [ht]
    exact (stageCentre_ends _).2
  rw [hm, zigSlope, sub_self, zero_mul, zero_add, one_mul] at hz
  nlinarith [(D.stage x.2.2.1).isParams.factor.1, sq_nonneg ((D.curve I).coord x.2)]

end StageData

end TangleGeneral.DimensionOne
