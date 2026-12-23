/-
Tests for smooth unit-speed curves.
-/
import Canon.Published2.UnitSpeedCurve
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `Published2.UnitSpeedCurve`

* Properties: on an interval the length of the curve between two parameters is their difference,
  which is Mathlib's `HasUnitSpeedOn`.
* Examples: the unit circle, and lines with a unit direction.
* Non-examples: a circle run through at double speed, a constant curve, a curve leaving the set, and
  the absolute value, which is not smooth.
-/

namespace Published2.UnitSpeedCurveSanity

open UnitSpeedCurve
open scoped ContDiff Topology
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {J : Set ℝ} {γ : ℝ → E}

/-- On an open set of parameters the velocity is the ordinary derivative. -/
theorem isUnitSpeed_iff_of_isOpen (hJ : IsOpen J) :
    IsUnitSpeed S J γ ↔ ContDiffOn ℝ ∞ γ J ∧ (∀ t ∈ J, γ t ∈ S) ∧ ∀ t ∈ J, ‖deriv γ t‖ = 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht => by rw [← derivWithin_of_isOpen hJ ht, h3 t ht]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht => by rw [derivWithin_of_isOpen hJ ht, h3 t ht]⟩

/-- A unit-speed curve does not move its points faster than its parameters. -/
theorem lipschitzOnWith (h : IsUnitSpeed S J γ) (hJ : Convex ℝ J) : LipschitzOnWith 1 γ J :=
  hJ.lipschitzOnWith_of_nnnorm_derivWithin_le (h.contDiffOn.differentiableOn (by simp))
    fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, h.norm_derivWithin t ht, NNReal.coe_one]

/-- A Lipschitz curve with right derivatives of norm one is at least as long as its interval of
parameters. -/
private theorem sub_le_variation {x y : ℝ} (hxy : x ≤ y) (hL : LipschitzOnWith 1 γ (Icc x y))
    (hd : ∀ t ∈ Ico x y, ∃ v : E, HasDerivWithinAt γ v (Ioi t) t ∧ ‖v‖ = 1) :
    ENNReal.ofReal (y - x) ≤ eVariationOn γ (Icc x y) := by
  have hb : LocallyBoundedVariationOn γ (Icc x y) := hL.locallyBoundedVariationOn
  have hxI : x ∈ Icc x y := left_mem_Icc.2 hxy
  set v : ℝ → ℝ := variationOnFromTo γ (Icc x y) x with hv
  have h1 : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      v b - v a = (eVariationOn γ (Icc x y ∩ Icc a b)).toReal := fun a ha b hb' hab => by
    rw [← variationOnFromTo.eq_of_le _ _ hab, hv, ← variationOnFromTo.add hb hxI ha hb',
      add_sub_cancel_left]
  have h2 : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b → v b - v a ≤ b - a := fun a ha b hb' hab => by
    rw [h1 a ha b hb' hab]
    refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) ?_
    have h3 := hL.comp_eVariationOn_le (g := id) (s := Icc x y ∩ Icc a b) inter_subset_left
    rw [ENNReal.coe_one, one_mul] at h3
    exact h3.trans_eq ((monotone_id.monotoneOn _).eVariationOn_eq ha hb')
  have h3 : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b → ‖γ b - γ a‖ ≤ v b - v a :=
    fun a ha b hb' hab => by
      rw [h1 a ha b hb' hab, ← dist_eq_norm, dist_edist]
      exact ENNReal.toReal_mono (hb a b ha hb') (eVariationOn.edist_le γ
        ⟨hb', hab, le_rfl⟩ ⟨ha, le_rfl, hab⟩)
  have hvL : LipschitzOnWith 1 v (Icc x y) := LipschitzOnWith.of_dist_le_mul fun a ha b hb' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hab
    · have h4 := (norm_nonneg _).trans (h3 a ha b hb' hab)
      rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg h4, abs_of_nonneg (sub_nonneg.2 hab)]
      exact h2 a ha b hb' hab
    · have h4 := (norm_nonneg _).trans (h3 b hb' a ha hab)
      rw [abs_of_nonneg h4, abs_of_nonneg (sub_nonneg.2 hab)]
      exact h2 b hb' a ha hab
  have hc : ContinuousOn (fun z => z - x - v z) (Icc x y) :=
    (continuousOn_id.sub continuousOn_const).sub hvL.continuousOn
  have h4 : y - x - v y ≤ 0 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun z => z - x - v z)
      (B := fun _ => 0) (B' := fun _ => 0) hc ?_ continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) (fun t ht r hr => ?_) (right_mem_Icc.2 hxy)
    · simp [hv, variationOnFromTo.self]
    · obtain ⟨w, hw, hw1⟩ := hd t ht
      have h5 : Tendsto (fun z => 1 - ‖slope γ t z‖) (𝓝[>] t) (𝓝 0) := by
        have h6 := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hw).norm.const_sub 1
        rwa [hw1, sub_self] at h6
      refine Eventually.frequently ?_
      filter_upwards [h5.eventually (gt_mem_nhds hr), Ioc_mem_nhdsGT ht.2] with z hz hz'
      refine lt_of_le_of_lt ?_ hz
      have h6 : 0 < z - t := sub_pos.2 hz'.1
      have h7 := h3 t ⟨ht.1, ht.2.le⟩ z ⟨ht.1.trans hz'.1.le, hz'.2⟩ hz'.1.le
      have h8 : ‖slope γ t z‖ = ‖γ z - γ t‖ / (z - t) := by
        rw [slope_def_module, norm_smul, norm_inv, Real.norm_of_nonneg h6.le, inv_mul_eq_div]
      rw [h8, slope_def_field, div_le_iff₀ h6, sub_mul, one_mul, div_mul_cancel₀ _ h6.ne']
      linarith
  have h5 : v y = (eVariationOn γ (Icc x y)).toReal := by
    rw [hv, variationOnFromTo.eq_of_le _ _ hxy, inter_self]
  rw [h5] at h4
  exact ENNReal.ofReal_le_of_le_toReal (by linarith)

/-- On an interval, the length of a unit-speed curve between two parameters is their difference. -/
theorem hasUnitSpeedOn (h : IsUnitSpeed S J γ) (hJ : J.OrdConnected) : HasUnitSpeedOn γ J := by
  refine hasConstantSpeedOnWith_iff_ordered.2 fun x hx y hy hxy => ?_
  have hI : Icc x y ⊆ J := hJ.out hx hy
  rw [inter_eq_right.2 hI, NNReal.coe_one, one_mul]
  have hL := (lipschitzOnWith h hJ.convex).mono hI
  refine le_antisymm ?_ (sub_le_variation hxy hL fun t ht => ?_)
  · have h3 := hL.comp_eVariationOn_le (g := id) (s := Icc x y) (mapsTo_id _)
    rw [ENNReal.coe_one, one_mul] at h3
    refine h3.trans_eq ?_
    have h4 := (monotone_id.monotoneOn (Icc x y)).eVariationOn_eq (left_mem_Icc.2 hxy)
      (right_mem_Icc.2 hxy)
    rwa [inter_self] at h4
  · have ht' : t ∈ J := hI ⟨ht.1, ht.2.le⟩
    have h3 := ((h.contDiffOn.differentiableOn (by simp)) t ht').hasDerivWithinAt
    refine ⟨_, ?_, h.norm_derivWithin t ht'⟩
    exact h3.mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsGT ht.2)
      fun z hz => hI ⟨ht.1.trans hz.1.le, hz.2⟩)

/-- The derivative of the circle at speed `c`. -/
private theorem hasDerivAt_circle (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * t * Complex.I))
      (Complex.exp (c * t * Complex.I) * (c * Complex.I)) t := by
  have h := (((hasDerivAt_id t).ofReal_comp.const_mul c).mul_const Complex.I).cexp
  simpa using h

/-- The unit circle is a unit-speed curve. -/
theorem isUnitSpeed_circle :
    IsUnitSpeed (Metric.sphere (0 : ℂ) 1) univ fun t : ℝ => Complex.exp (t * Complex.I) := by
  refine ⟨(Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contDiffOn, fun t _ => ?_,
    fun t _ => ?_⟩
  · simp [Complex.norm_exp_ofReal_mul_I]
  · have h := hasDerivAt_circle 1 t
    simp only [one_mul] at h
    rw [derivWithin_univ, h.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_mul]

/-- The circle at double speed is not a unit-speed curve. -/
theorem not_isUnitSpeed_double :
    ¬ IsUnitSpeed (Metric.sphere (0 : ℂ) 1) univ
      fun t : ℝ => Complex.exp (2 * t * Complex.I) := by
  intro h
  have h1 := h.norm_derivWithin 0 (mem_univ _)
  rw [derivWithin_univ, (hasDerivAt_circle 2 0).deriv] at h1
  norm_num at h1

/-- A curve that stands still is not a unit-speed curve. -/
theorem not_isUnitSpeed_const : ¬ IsUnitSpeed univ univ (fun _ : ℝ => (0 : ℝ)) := fun h => by
  simpa using h.norm_derivWithin 0 (mem_univ _)

/-- The identity of the line is a unit-speed curve in the line only, not in a part of it. -/
theorem isUnitSpeed_id_iff {S : Set ℝ} : IsUnitSpeed S univ (id : ℝ → ℝ) ↔ S = univ := by
  refine ⟨fun h => eq_univ_of_forall fun t => h.mapsTo (mem_univ t), ?_⟩
  rintro rfl
  exact ⟨contDiff_id.contDiffOn, mapsTo_univ _ _, fun t _ => by simp⟩

/-- The absolute value has speed one away from zero but is not smooth. -/
theorem not_isUnitSpeed_abs : ¬ IsUnitSpeed univ univ (fun t : ℝ => |t|) := fun h =>
  not_differentiableAt_abs_zero
    ((h.contDiffOn.differentiableOn (by simp)).differentiableAt univ_mem)

end Published2.UnitSpeedCurveSanity
