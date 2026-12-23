import Canon.Topology.Plane.JordanCurve
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Topology Metric

namespace Schoenflies

/-- The unit circle is a Jordan curve. -/
theorem isJordan_unitCircle : IsJordan (sphere (0 : ℂ) 1) :=
  ⟨(↑), continuous_subtype_val, Subtype.val_injective, by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simpa using Circle.norm_coe w
    · intro h
      exact ⟨⟨z, h⟩, rfl⟩⟩

/-- The inside of the unit circle is the open unit ball. -/
theorem ins_unitCircle : ins (sphere (0 : ℂ) 1) = ball 0 1 := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff]
    by_contra hlt
    have h1 : 1 < ‖z‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hz)
    have hray : IsPreconnected ((fun t : ℝ => (t : ℂ) * z) '' Ici 1) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hsub : (fun t : ℝ => (t : ℂ) * z) '' Ici 1 ⊆ connectedComponentIn (sphere 0 1)ᶜ z := by
      refine hray.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, by simp⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (mem_Ici.1 ht))]
      nlinarith [mem_Ici.1 ht]
    obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall 0
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans h1
    have := hR ⟨(|R| + 1 + ‖z‖) / ‖z‖, by
      rw [mem_Ici, le_div_iff₀ hz0]; linarith [abs_nonneg R], rfl⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hz0.ne'] at this
    linarith [le_abs_self R]
  · intro hz
    rw [mem_ball_zero_iff] at hz
    refine ⟨fun h => by rw [mem_sphere_zero_iff_norm] at h; linarith, ?_⟩
    have hsub : connectedComponentIn (sphere 0 1)ᶜ z ⊆ ball (0 : ℂ) 1 := by
      refine IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn
        isOpen_ball ⟨z, mem_connectedComponentIn (by simp [hz.ne]), mem_ball_zero_iff.2 hz⟩ ?_
      intro w ⟨hw, hwc⟩
      have hw1 : ‖w‖ ≤ 1 := by
        simpa using closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := 1) hw
      have hw2 : ‖w‖ ≠ 1 := by
        have := connectedComponentIn_subset _ _ hwc
        simpa using this
      simpa using lt_of_le_of_ne hw1 hw2
    exact isBounded_ball.subset hsub

/-- The segment `[0, 1]` is an arc from `0` to `1`. -/
theorem isArc_segment : IsArc (segment ℝ (0 : ℂ) 1) 0 1 := by
  refine ⟨fun t => ((t : ℝ) : ℂ), by fun_prop, fun s t h => ?_, ?_, by simp, by simp⟩
  · exact Subtype.ext (Complex.ofReal_injective h)
  · rw [segment_eq_image_lineMap]
    ext z
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by simp [AffineMap.lineMap_apply]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by simp [AffineMap.lineMap_apply]⟩

/-- A point is not an arc. -/
theorem not_isArc_singleton (p a b : ℂ) : ¬ IsArc {p} a b := by
  rintro ⟨γ, -, hi, hr, -, -⟩
  have h0 : γ 0 ∈ ({p} : Set ℂ) := hr ▸ mem_range_self 0
  have h1 : γ 1 ∈ ({p} : Set ℂ) := hr ▸ mem_range_self 1
  have := hi (h0.trans h1.symm)
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- The point `1` is accessible from the inside of the unit circle, along `[0, 1]`. -/
theorem accessible_unitCircle_one : Accessible (sphere (0 : ℂ) 1) 1 := by
  refine ⟨0, zero_ne_one, ?_⟩
  rw [ins_unitCircle, segment_eq_image_lineMap]
  rintro _ ⟨⟨t, ⟨h0, h1⟩, rfl⟩, hne⟩
  have ht : t ≠ 1 := fun h => hne (by simp [h])
  rw [mem_ball_zero_iff]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.real_smul]
  rw [abs_of_nonneg h0]
  exact lt_of_le_of_ne h1 ht

/-- The inside of the segment `[0, 1]` is empty: rays from the origin leave it. -/
theorem ins_segment_eq_empty : ins (segment ℝ (0 : ℂ) 1) = ∅ := by
  have hseg : segment ℝ (0 : ℂ) 1 = (fun s : ℝ => (s : ℂ)) '' Icc 0 1 := by
    rw [segment_eq_image_lineMap]
    ext w
    simp [AffineMap.lineMap_apply]
  refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hb⟩ => ?_
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz (by rw [h]; exact left_mem_segment ℝ _ _)
  have hray : IsPreconnected ((fun t : ℝ => (t : ℂ) * z) '' Ici 1) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hsub : (fun t : ℝ => (t : ℂ) * z) '' Ici 1 ⊆
      connectedComponentIn (segment ℝ (0 : ℂ) 1)ᶜ z := by
    refine hray.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, by simp⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ hm
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
    rw [hseg] at hm
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hm
    apply hz
    rw [hseg]
    refine ⟨s / t, ⟨div_nonneg hs0 ht0.le, (div_le_one ht0).2 (hs1.trans ht)⟩, ?_⟩
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    simp only at hs ⊢
    rw [Complex.ofReal_div, hs, mul_div_cancel_left₀ _ ht']
  obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall 0
  have := hR ⟨(|R| + 1 + ‖z‖) / ‖z‖, by
    rw [mem_Ici, le_div_iff₀ hz0]; linarith [abs_nonneg R], rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_mul_cancel₀ _ hz0.ne'] at this
  linarith [le_abs_self R]

/-- The point `1` is not accessible from the inside of the segment `[0, 1]`, which is empty. -/
theorem not_accessible_segment : ¬ Accessible (segment ℝ (0 : ℂ) 1) 1 := by
  rintro ⟨w, hw, h⟩
  rw [ins_segment_eq_empty] at h
  exact h ⟨left_mem_segment ℝ w 1, hw⟩

/-- The segment `[0, 1]` is not a Jordan curve: a parametrization of it would be a continuous
injective loop with values in the real line, but any continuous map from the circle to
the real line takes equal values at some pair of antipodal points. -/
theorem not_isJordan_segment : ¬ IsJordan (segment ℝ (0 : ℂ) 1) := by
  rintro ⟨γ, hc, hi, hr⟩
  have him : ∀ x, (γ x).im = 0 := by
    intro x
    have hx : γ x ∈ segment ℝ (0 : ℂ) 1 := hr ▸ mem_range_self x
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, -, ht⟩ := hx
    rw [← ht]
    simp [AffineMap.lineMap_apply]
  set f : ℝ → ℝ := fun θ => (γ (Circle.exp θ)).re - (γ (Circle.exp (θ + Real.pi))).re with hf
  have hfc : Continuous f := by
    have := Circle.exp.continuous
    fun_prop
  have hfπ : f Real.pi = -f 0 := by
    simp only [hf, zero_add, ← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    ring
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hfc.continuousOn
    (show (0 : ℝ) ∈ uIcc (f 0) (f Real.pi) by
      rw [hfπ, mem_uIcc]
      rcases le_total (f 0) 0 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩)
  have heq := hi (Complex.ext (sub_eq_zero.1 hθ) ((him _).trans (him _).symm))
  have h2 := congrArg (fun z : Circle => (z : ℂ)) heq
  simp only [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I] at h2
  have h3 : Complex.exp (θ * Complex.I) = 0 := by linear_combination h2 / 2
  exact Complex.exp_ne_zero _ h3

/-- The segment `[-1, 1]` is the image of `[-1, 1] ⊆ ℝ`. -/
theorem segment_neg_one_one :
    segment ℝ (-1 : ℂ) 1 = (fun s : ℝ => (s : ℂ)) '' Icc (-1) 1 := by
  have := image_segment ℝ (Complex.ofRealCLM.toLinearMap.toAffineMap) (-1 : ℝ) 1
  simp only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply,
    Complex.ofReal_neg, Complex.ofReal_one, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at this
  exact this.symm

/-- The half circle `{‖z‖ = 1, 0 ≤ s · im z}` for `s = ±1` is an arc from `1` to `-1`. -/
theorem isArc_halfCircle (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsArc {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ s * z.im} 1 (-1) := by
  refine ⟨fun t => ((1 - 2 * (t : ℝ) : ℝ) : ℂ) + ((s * √(1 - (1 - 2 * (t : ℝ)) ^ 2) : ℝ) : ℂ)
    * Complex.I, by fun_prop, fun t t' h => ?_, ?_, by simp, by norm_num⟩
  · have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero] at this
    exact Subtype.ext (by linarith)
  · have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    ext z
    simp only [mem_range]
    constructor
    · rintro ⟨⟨t, h0, h1⟩, rfl⟩
      have hq : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_def, Complex.normSq_add_mul_I, mul_pow, hs2, one_mul,
          Real.sq_sqrt hq]
        simp
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
          mul_one, zero_add, ← mul_assoc, ← sq, hs2, one_mul]
        positivity
    · rintro ⟨hz, him⟩
      have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [hz, Complex.normSq_apply] at this
        nlinarith
      have hre : |z.re| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      refine ⟨⟨(1 - z.re) / 2, by constructor <;> linarith [abs_le.1 hre]⟩, ?_⟩
      conv_rhs => rw [← Complex.re_add_im z]
      have h1 : 1 - z.re ^ 2 = z.im ^ 2 := by linarith
      have h2 : 1 - 2 * ((1 - z.re) / 2) = z.re := by ring
      simp only [h2, h1, Real.sqrt_sq_eq_abs]
      congr 3
      rcases hs with rfl | rfl
      · rw [one_mul] at him; rw [one_mul, abs_of_nonneg him]
      · rw [abs_of_nonpos (by linarith)]; ring

/-- The upper half circle is an arc from `1` to `-1`. -/
theorem isArc_upperHalfCircle : IsArc {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} 1 (-1) := by
  simpa using isArc_halfCircle 1 (Or.inl rfl)

/-- The lower half circle is an arc from `1` to `-1`. -/
theorem isArc_lowerHalfCircle : IsArc {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} 1 (-1) := by
  simpa using isArc_halfCircle (-1) (Or.inr rfl)

/-- The diameter `[-1, 1]` is a crosscut of the unit circle. -/
theorem isCrosscut_diameter : IsCrosscut (sphere (0 : ℂ) 1) (segment ℝ (-1) 1) (-1) 1 := by
  refine ⟨⟨fun t => ((2 * (t : ℝ) - 1 : ℝ) : ℂ), by fun_prop, fun t t' h => ?_, ?_, by simp,
    by norm_num⟩, by simp, by simp, ?_⟩
  · exact Subtype.ext (by have := Complex.ofReal_injective h; linarith)
  · rw [segment_neg_one_one]
    ext z
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨⟨t, h0, h1⟩, rfl⟩
      exact ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨⟨(s + 1) / 2, by constructor <;> linarith⟩, by congr 1; ring⟩
  · rw [ins_unitCircle, segment_neg_one_one]
    rintro _ ⟨⟨s, ⟨h0, h1⟩, rfl⟩, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · exact lt_of_le_of_ne h0 fun h => hne.1 (by rw [← h]; simp)
    · exact lt_of_le_of_ne h1 fun h => hne.2 (by rw [h]; simp)

/-- The upper half circle, an arc from `1` to `-1` lying on the unit circle, is not a crosscut:
its interior points are not inside the circle. -/
theorem not_isCrosscut_outside :
    ¬ IsCrosscut (sphere (0 : ℂ) 1) {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} 1 (-1) := by
  rintro ⟨-, -, -, h⟩
  have hI : Complex.I ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} \ {1, -1} := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => by simpa using congrArg Complex.re h,
      fun h => by simpa using congrArg Complex.im h⟩
  have := h hI
  rw [ins_unitCircle, mem_ball_zero_iff, Complex.norm_I] at this
  exact lt_irrefl _ this

/-- The unit circle splits into its upper and lower halves at `1` and `-1`. -/
theorem isSplit_halfCircles : IsSplit (sphere (0 : ℂ) 1) {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im}
    {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} 1 (-1) := by
  refine ⟨isArc_upperHalfCircle, isArc_lowerHalfCircle, ?_, ?_⟩
  · ext z
    simp only [mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total 0 z.im with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hz, h1⟩, -, h2⟩
      have him : z.im = 0 := le_antisymm h2 h1
      have hre : |z.re| = 1 := by
        rw [← hz, ← Complex.re_add_im z, him]
        simp
      rcases abs_eq (zero_le_one' ℝ) |>.1 hre with h | h
      · exact Or.inl (Complex.ext h him)
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [him]))
    · rintro (rfl | rfl) <;> simp

/-- Two copies of the same arc do not split it: they overlap away from the ends. -/
theorem not_isSplit_overlap :
    ¬ IsSplit (segment ℝ (0 : ℂ) 1) (segment ℝ (0 : ℂ) 1) (segment ℝ (0 : ℂ) 1) 0 1 := by
  rintro ⟨-, -, -, h⟩
  have hm : ((1 / 2 : ℝ) : ℂ) ∈ segment ℝ (0 : ℂ) 1 := by
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [AffineMap.lineMap_apply]⟩
  rw [inter_self] at h
  have := h ▸ hm
  simp only [mem_insert_iff, mem_singleton_iff] at this
  rcases this with h | h
  · norm_num at h
  · have := congrArg Complex.re h
    norm_num at this

end Schoenflies

