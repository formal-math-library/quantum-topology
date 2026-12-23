import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The Möbius bundle over the circle

The real line bundle over the circle with two charts, one away from `1` and one away from
`-1`, that agree over the upper half of the circle and differ by the sign over the lower
half. Its fibres carry the inner product of `ℝ¹`, which the changes of charts preserve, and
it has no continuous section of unit vectors: the bundle is not trivial.

## Main definitions and results

* `Bundle.Mobius.core`: the bundle, given by its two charts.
* `Bundle.MobiusLine`: its fibres, with their inner products.
* `Bundle.Mobius.not_exists_continuous_unit_section`: there is no continuous section of unit
  vectors.
-/

open Bundle

namespace Bundle.Mobius

/-- A point of the circle with vanishing imaginary part is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero {z : Circle} (hz : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have h1 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  rw [hz, mul_zero, add_zero] at h1
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · left
    exact Circle.ext (Complex.ext (by simpa using h) (by simpa using hz))
  · right
    exact Circle.ext (Complex.ext (by simpa using h) (by simpa using hz))

open Classical in
/-- The sign by which the two charts of the Möbius bundle differ: `1` over the closed upper
half of the circle and `-1` over the open lower half. -/
noncomputable def sign (z : Circle) : ℝ := if 0 ≤ (z : ℂ).im then 1 else -1

/-- The sign has square `1`. -/
theorem sign_mul_sign (z : Circle) : sign z * sign z = 1 := by
  unfold sign
  split_ifs <;> norm_num

/-- The sign is locally constant away from `1` and `-1`. -/
theorem continuousOn_sign : ContinuousOn sign {z : Circle | z ≠ 1 ∧ z ≠ -1} := by
  intro z hz
  have him : (z : ℂ).im ≠ 0 := fun h =>
    (eq_one_or_eq_neg_one_of_im_eq_zero h).elim hz.1 hz.2
  have hcont : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne him with h | h
  · have : ∀ᶠ w in nhds z, sign w = -1 := by
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h] with w hw
      exact if_neg (not_le.mpr hw)
    exact (continuousAt_const.congr (Filter.EventuallyEq.symm this))
  · have : ∀ᶠ w in nhds z, sign w = 1 := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h] with w hw
      exact if_pos hw.le
    exact (continuousAt_const.congr (Filter.EventuallyEq.symm this))

open Classical in
/-- The Möbius bundle over the circle: the real line bundle with a chart away from `1` and a
chart away from `-1` that agree over the upper half of the circle and differ by the sign over
the lower half. -/
noncomputable def core : VectorBundleCore ℝ Circle (EuclideanSpace ℝ (Fin 1)) Bool where
  baseSet i := if i then {z | z ≠ -1} else {z | z ≠ 1}
  isOpen_baseSet i := by
    cases i
    · exact isOpen_ne
    · exact isOpen_ne
  indexAt z := decide (z = 1)
  mem_baseSet_at z := by
    by_cases hz : z = 1
    · subst hz
      simpa using (Circle.neg_ne_self 1).symm
    · simp [hz]
  coordChange i j z :=
    if i = j then ContinuousLinearMap.id ℝ _ else sign z • ContinuousLinearMap.id ℝ _
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simp only [hij, if_true]
      exact continuousOn_const
    · simp only [hij, if_false]
      refine ContinuousOn.smul (continuousOn_sign.mono ?_) continuousOn_const
      rintro z ⟨hi, hj⟩
      cases i <;> cases j <;> simp_all
  coordChange_comp i j k x _ v := by
    have h := sign_mul_sign x
    cases i <;> cases j <;> cases k <;> simp [smul_smul, h]

end Bundle.Mobius

namespace Bundle

/-- The fibres of the Möbius bundle over the circle. -/
abbrev MobiusLine (z : Circle) : Type := Mobius.core.Fiber z

namespace Mobius

/-- The fibres of the Möbius bundle carry the norm of `ℝ¹`. -/
noncomputable instance instNormedAddCommGroup (z : Circle) :
    NormedAddCommGroup (MobiusLine z) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1)))

/-- The fibres of the Möbius bundle carry the inner product of `ℝ¹`. -/
noncomputable instance instInnerProductSpace (z : Circle) :
    InnerProductSpace ℝ (MobiusLine z) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 1)))

/-- The changes of coordinates of the Möbius bundle preserve the inner product. -/
theorem inner_coordChange (i j : Bool) (z : Circle) (v w : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (core.coordChange i j z v) (core.coordChange i j z w) = inner ℝ v w := by
  change inner ℝ
    ((if i = j then ContinuousLinearMap.id ℝ _ else sign z • ContinuousLinearMap.id ℝ _) v)
    ((if i = j then ContinuousLinearMap.id ℝ _ else sign z • ContinuousLinearMap.id ℝ _) w) =
      inner ℝ v w
  split_ifs
  · rfl
  · simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [← mul_assoc, sign_mul_sign, one_mul]

/-- The inner product of the fibres of the Möbius bundle varies continuously: the two charts
differ by a sign, which preserves it. -/
instance isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) MobiusLine := by
  refine ⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hopen : (trivializationAt (EuclideanSpace ℝ (Fin 1)) MobiusLine x).baseSet ∈ nhds x :=
    (trivializationAt (EuclideanSpace ℝ (Fin 1)) MobiusLine x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
  refine (continuousAt_const (y := innerSL ℝ)).congr ?_
  filter_upwards [hopen] with y hy
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hy1 : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (fun x => MobiusLine x →L[ℝ] ℝ) x).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, Set.mem_univ y⟩
  rw [core.trivializationAt_symmL hy,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy1,
    hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  have hy' : y ∈ (trivializationAt ℝ (Bundle.Trivial Circle ℝ) x).baseSet := Set.mem_univ y
  rw [core.trivializationAt_symmL hy,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy']
  exact (inner_coordChange _ _ y v w).symm

end Mobius

end Bundle

namespace Bundle.Mobius

/-! ### The Möbius bundle has no section of unit vectors -/

/-- A real function on an interval that is continuous and has square `1` takes the same value
at the two ends. -/
theorem eq_of_continuousOn_of_mul_self_eq_one {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc a b)) (h1 : ∀ t ∈ Set.uIcc a b, g t * g t = 1) :
    g a = g b := by
  by_contra hne
  have ha := mul_self_eq_one_iff.mp (h1 a Set.left_mem_uIcc)
  have hb := mul_self_eq_one_iff.mp (h1 b Set.right_mem_uIcc)
  have h0 : (0 : ℝ) ∈ Set.uIcc (g a) (g b) := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, Set.mem_uIcc]; right; constructor <;> norm_num
    · rw [ha, hb, Set.mem_uIcc]; left; constructor <;> norm_num
    · exact absurd (ha.trans hb.symm) hne
  obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hg h0
  have := h1 t ht
  rw [ht0] at this
  norm_num at this

/-- The coordinate of a unit vector of `ℝ¹` has square `1`. -/
theorem apply_zero_mul_self_of_norm_eq_one (v : EuclideanSpace ℝ (Fin 1)) (hv : ‖v‖ = 1) :
    v 0 * v 0 = 1 := by
  have h := real_inner_self_eq_norm_sq v
  rw [hv, PiLp.inner_apply, Fin.sum_univ_one] at h
  exact mul_self_eq_one_iff.mpr (by simpa using h)

/-- The coordinate of a vector of a fibre of the Möbius bundle. -/
noncomputable def coord {z : Circle} (v : MobiusLine z) : ℝ :=
  EuclideanSpace.proj (0 : Fin 1) v

/-- The coordinate of a vector of the fibre over `z` in the chart `i`: the coordinate of the
vector if `i` is the preferred chart at `z`, and `sign z` times it otherwise. -/
theorem localTriv_apply_zero (i : Bool) (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine) :
    (core.localTriv i p).2 0 =
      (if core.indexAt p.proj = i then 1 else sign p.proj) * coord p.2 := by
  rw [VectorBundleCore.localTriv_apply]
  change ((if core.indexAt p.proj = i then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    else sign p.proj • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) p.2) 0 = _
  split_ifs
  · rw [one_mul]
    rfl
  · rfl

/-- The real part of a point of the circle with angle `t`. -/
theorem re_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_re t

/-- The imaginary part of a point of the circle with angle `t`. -/
theorem im_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_im t

/-- A point of the left half of the circle is not `1`. -/
theorem exp_ne_one_of_cos_nonpos {t : ℝ} (h : Real.cos t ≤ 0) : Circle.exp t ≠ 1 := by
  intro h1
  have h2 := re_exp t
  rw [h1, Circle.coe_one, Complex.one_re] at h2
  linarith

/-- A point of the right half of the circle is not `-1`. -/
theorem exp_ne_neg_one_of_cos_nonneg {t : ℝ} (h : 0 ≤ Real.cos t) : Circle.exp t ≠ -1 := by
  intro h1
  have h2 := re_exp t
  rw [h1, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h2
  linarith

/-- The sign is `1` over the upper half of the circle. -/
theorem sign_exp_of_sin_nonneg {t : ℝ} (h : 0 ≤ Real.sin t) : sign (Circle.exp t) = 1 := by
  unfold sign
  rw [if_pos (by rw [im_exp]; exact h)]

/-- The sign is `-1` over the open lower half of the circle. -/
theorem sign_exp_of_sin_neg {t : ℝ} (h : Real.sin t < 0) : sign (Circle.exp t) = -1 := by
  unfold sign
  rw [if_neg (by rw [im_exp]; exact not_le.mpr h)]

/-- Away from `1` the preferred chart of the Möbius bundle is the first one. -/
theorem indexAt_of_ne {z : Circle} (hz : z ≠ 1) : core.indexAt z = false := by
  classical
  exact decide_eq_false hz

/-- The Möbius bundle has no continuous section of unit vectors. -/
theorem not_exists_continuous_unit_section :
    ¬ ∃ σ : Circle → TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine,
      Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1 := by
  rintro ⟨σ, hσ, hσz⟩
  have hcont : ∀ i, ContinuousOn (fun z => (core.localTriv i (σ z)).2 0) (core.baseSet i) := by
    intro i
    have h1 : ContinuousOn (fun z => core.localTriv i (σ z)) (core.baseSet i) :=
      (core.localTriv i).continuousOn.comp hσ.continuousOn
        (fun z hz => (core.mem_localTriv_source i (σ z)).mpr (by rw [(hσz z).1]; exact hz))
    exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn h1)
  have hval : ∀ i z, (core.localTriv i (σ z)).2 0 =
      (if core.indexAt z = i then 1 else sign z) * coord (σ z).2 := by
    intro i z
    rw [localTriv_apply_zero, (hσz z).1]
  have hsq : ∀ z, coord (σ z).2 * coord (σ z).2 = 1 := fun z =>
    apply_zero_mul_self_of_norm_eq_one _ (hσz z).2
  have hsq' : ∀ i z, (core.localTriv i (σ z)).2 0 * (core.localTriv i (σ z)).2 0 = 1 := by
    intro i z
    rw [hval]
    split_ifs
    · rw [one_mul]
      exact hsq z
    · rw [mul_mul_mul_comm, sign_mul_sign, one_mul]
      exact hsq z
  have hpi := Real.pi_pos
  -- the left half of the circle lies in the first chart
  have h0 := eq_of_continuousOn_of_mul_self_eq_one
    (a := Real.pi / 2) (b := 3 * Real.pi / 2)
    (g := fun t => (core.localTriv false (σ (Circle.exp t))).2 0)
    ((hcont false).comp Circle.exp.continuous.continuousOn (fun t ht => by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact exp_ne_one_of_cos_nonpos
        (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))))
    (fun t _ => hsq' false _)
  -- the right half of the circle lies in the second chart
  have h1 := eq_of_continuousOn_of_mul_self_eq_one
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (g := fun t => (core.localTriv true (σ (Circle.exp t))).2 0)
    ((hcont true).comp Circle.exp.continuous.continuousOn (fun t ht => by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact exp_ne_neg_one_of_cos_nonneg (Real.cos_nonneg_of_mem_Icc ht)))
    (fun t _ => hsq' true _)
  have hw : Circle.exp (3 * Real.pi / 2) = Circle.exp (-(Real.pi / 2)) := by
    rw [← Circle.exp_sub_two_pi]
    congr 1
    ring
  have hu1 : Circle.exp (Real.pi / 2) ≠ 1 :=
    exp_ne_one_of_cos_nonpos (by rw [Real.cos_pi_div_two])
  have hw1 : Circle.exp (-(Real.pi / 2)) ≠ 1 :=
    exp_ne_one_of_cos_nonpos (by rw [Real.cos_neg, Real.cos_pi_div_two])
  have hsu : sign (Circle.exp (Real.pi / 2)) = 1 :=
    sign_exp_of_sin_nonneg (by rw [Real.sin_pi_div_two]; norm_num)
  have hsw : sign (Circle.exp (-(Real.pi / 2))) = -1 :=
    sign_exp_of_sin_neg (by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num)
  simp only [hval, hw] at h0 h1
  rw [if_pos (indexAt_of_ne hu1), if_pos (indexAt_of_ne hw1), one_mul, one_mul] at h0
  rw [indexAt_of_ne hu1, indexAt_of_ne hw1, if_neg Bool.false_ne_true,
    if_neg Bool.false_ne_true, hsu, hsw, one_mul] at h1
  have h2 := hsq (Circle.exp (Real.pi / 2))
  have h3 : coord (σ (Circle.exp (Real.pi / 2))).2 = 0 := by linarith
  rw [h3] at h2
  norm_num at h2

end Bundle.Mobius
