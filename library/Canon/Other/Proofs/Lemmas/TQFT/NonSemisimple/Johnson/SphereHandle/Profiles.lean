import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Boxes
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The radii of the two pieces of a level cut along a circle

The part of the slice outside the unit circle is the plane off a point, the part inside is the
sphere off a point, by radial maps which are the identity far from the circle and are read near the
new points as the polar coordinates of the two meridian discs.

## Main results

* `Canon.SphereHandle.radialMap_chart`
* `Canon.SphereHandle.tube_slice_zero`, `Canon.SphereHandle.tube_slice_half`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radius in the squeezed disc. -/
def discRadius (r : ℝ) : ℝ := 1 / 2 * (√(1 + r ^ 2))⁻¹ * r

lemma discRadius_lt (r : ℝ) : discRadius r < 1 / 2 := by
  have h : r < √(1 + r ^ 2) := (le_abs_self r).trans_lt (by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith))
  have h0 : 0 < √(1 + r ^ 2) := by positivity
  rw [discRadius, mul_assoc, inv_mul_eq_div]
  nlinarith [(div_lt_one h0).2 h]

lemma discRadius_pos {r : ℝ} (h : 0 < r) : 0 < discRadius r := by unfold discRadius; positivity

lemma discRadius_le {r : ℝ} (h : 0 ≤ r) : discRadius r ≤ r / 2 := by
  have : (√(1 + r ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
  unfold discRadius
  nlinarith

lemma contDiff_discRadius : ContDiff ℝ ∞ discRadius := by
  unfold discRadius
  refine ((contDiff_const).mul ((ContDiff.sqrt (by fun_prop) fun r ↦ ?_).inv fun r ↦ ?_)).mul
    contDiff_id <;> positivity

lemma deriv_discRadius_pos (r : ℝ) : ∃ c, 0 < c ∧ HasDerivAt discRadius c r := by
  have h : HasDerivAt (fun r : ℝ ↦ √(1 + r ^ 2)) (2 * r / (2 * √(1 + r ^ 2))) r := by
    simpa using (((hasDerivAt_id r).fun_pow 2).const_add 1).sqrt (by positivity)
  have h' := ((h.inv (by positivity)).const_mul (1 / 2)).mul (hasDerivAt_id r)
  refine ⟨_, ?_, h'⟩
  have h0 : 0 < √(1 + r ^ 2) := by positivity
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + r ^ 2 by positivity)
  simp only [Pi.inv_apply, id_eq, mul_one]
  field_simp
  nlinarith

/-- A function agreeing with `a` up to `l` and with `b` from `l + 1 / k` on. -/
def blend (k l : ℝ) (a b : ℝ → ℝ) (s : ℝ) : ℝ :=
  a s + Real.smoothTransition (k * (s - l)) * (b s - a s)

lemma blend_of_le {k l s : ℝ} (hk : 0 ≤ k) (h : s ≤ l) (a b : ℝ → ℝ) : blend k l a b s = a s := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul, add_zero]

lemma blend_of_ge {k l s : ℝ} (h : 1 ≤ k * (s - l)) (a b : ℝ → ℝ) : blend k l a b s = b s := by
  rw [blend, Real.smoothTransition.one_of_one_le h]; ring

lemma blend_mem {k l s lo hi : ℝ} {a b : ℝ → ℝ} (ha : k * (s - l) < 1 → a s ∈ Ioo lo hi)
    (hb : 0 < k * (s - l) → b s ∈ Ioo lo hi) : blend k l a b s ∈ Ioo lo hi := by
  rcases le_or_gt (k * (s - l)) 0 with h | h
  · rw [blend, Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    exact ha (h.trans_lt one_pos)
  rcases le_or_gt 1 (k * (s - l)) with h' | h'
  · rw [blend_of_ge h']; exact hb h
  obtain ⟨ha₁, ha₂⟩ := ha h'
  obtain ⟨hb₁, hb₂⟩ := hb h
  have h0 := Real.smoothTransition.pos_of_pos h
  have h1 := Real.smoothTransition.lt_one_of_lt_one h'
  constructor <;> simp only [blend] <;> nlinarith

lemma exists_deriv_blend_pos {k l s a' b' : ℝ} {a b : ℝ → ℝ} (hk : 0 < k) (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (ha' : 0 < a') (hb' : 0 < b')
    (hab : k * (s - l) ∈ Icc (0 : ℝ) 1 → a s ≤ b s) :
    ∃ c, 0 < c ∧ HasDerivAt (blend k l a b) c s := by
  set t := k * (s - l)
  have hχ : HasDerivAt (fun s ↦ Real.smoothTransition (k * (s - l)))
      (deriv Real.smoothTransition t * k) s := by
    have h1 : HasDerivAt (fun s ↦ k * (s - l)) k s := by
      simpa using ((hasDerivAt_id s).sub_const l).const_mul k
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt.comp
      s h1
  refine ⟨_, ?_, ha.add (hχ.mul (hb.sub ha))⟩
  have hm : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  have hχ' : 0 ≤ deriv Real.smoothTransition t * k * (b s - a s) := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact mul_nonneg (mul_nonneg hm hk.le) (sub_nonneg.2 (hab ht))
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.1 ht with h | h <;> push Not at h
        · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := (eventually_lt_nhds h).mono
            fun u hu ↦ Real.smoothTransition.zero_of_nonpos hu.le
          exact he.deriv_eq.trans (deriv_const _ _)
        · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := (eventually_gt_nhds h).mono
            fun u hu ↦ Real.smoothTransition.one_of_one_le hu.le
          exact he.deriv_eq.trans (deriv_const _ _)
      simp [h0]
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  rcases h0.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; linarith

/-- The radius outside the circle. -/
def outerRadius : ℝ → ℝ := blend 5 (8 / 5) (fun s ↦ 1 + discRadius s) id

/-- The radius inside the circle. -/
def innerRadius : ℝ → ℝ := blend 20 (3 / 4) id fun s ↦ 1 - discRadius (1 / 4 / s)

lemma outerRadius_of_le {s : ℝ} (h : s ≤ 8 / 5) : outerRadius s = 1 + discRadius s :=
  blend_of_le (by norm_num) h _ _

lemma outerRadius_of_ge {s : ℝ} (h : 9 / 5 ≤ s) : outerRadius s = s :=
  blend_of_ge (by linarith) _ _

lemma innerRadius_of_le {s : ℝ} (h : s ≤ 3 / 4) : innerRadius s = s :=
  blend_of_le (by norm_num) h _ _

lemma innerRadius_of_ge {s : ℝ} (h : 4 / 5 ≤ s) : innerRadius s = 1 - discRadius (1 / 4 / s) :=
  blend_of_ge (by linarith) _ _

lemma one_lt_outerRadius {s : ℝ} (hs : 0 < s) : 1 < outerRadius s :=
  (blend_mem (a := fun s ↦ 1 + discRadius s) (b := id) (hi := s + 3)
    (fun _ ↦ ⟨by linarith [discRadius_pos hs], by linarith [discRadius_lt s]⟩)
    fun h ↦ ⟨by show 1 < s; linarith, by show s < s + 3; linarith⟩).1

lemma innerRadius_mem {s : ℝ} (hs : 0 < s) : innerRadius s ∈ Ioo (0 : ℝ) 1 := by
  have hr : 0 < 1 / 4 / s := by positivity
  exact blend_mem (fun h ↦ ⟨hs, by show s < 1; linarith⟩)
    fun _ ↦ ⟨by linarith [discRadius_lt (1 / 4 / s)], by linarith [discRadius_pos hr]⟩

lemma exists_deriv_outerRadius_pos (s : ℝ) : ∃ c, 0 < c ∧ HasDerivAt outerRadius c s := by
  obtain ⟨c, hc, h⟩ := deriv_discRadius_pos s
  refine exists_deriv_blend_pos (by norm_num) (h.const_add 1) (hasDerivAt_id s) hc one_pos ?_
  intro ht
  simp only [id_eq]
  linarith [discRadius_lt s, ht.1]

lemma exists_deriv_innerRadius_pos {s : ℝ} (hs : 0 < s) :
    ∃ c, 0 < c ∧ HasDerivAt innerRadius c s := by
  obtain ⟨c, hc, h⟩ := deriv_discRadius_pos (1 / 4 / s)
  have h' := (h.comp s (((hasDerivAt_inv hs.ne').const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
    (f₁ := fun s ↦ 1 / 4 / s) (.of_forall fun u ↦ div_eq_mul_inv _ _))).const_sub 1
  refine exists_deriv_blend_pos (by norm_num) (hasDerivAt_id s) h' one_pos ?_ ?_
  · have : 0 < (s ^ 2)⁻¹ := by positivity
    nlinarith [mul_pos hc this]
  · intro ht
    simp only [id_eq]
    have h1 := discRadius_le (show 0 ≤ 1 / 4 / s by positivity)
    have h2 : 1 / 4 / s ≤ 1 / 3 := by rw [div_le_iff₀ hs]; linarith [ht.1]
    linarith [ht.2]

lemma contDiffAt_outerRadius (s : ℝ) : ContDiffAt ℝ ∞ outerRadius s :=
  ((contDiff_const.add contDiff_discRadius).add
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (contDiff_id.sub (contDiff_const.add contDiff_discRadius)))).contDiffAt

lemma contDiffAt_innerRadius {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ innerRadius s :=
  contDiffAt_id.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.mul
    ((contDiffAt_const.sub (contDiff_discRadius.contDiffAt.comp s
      (contDiffAt_const.div contDiffAt_id hs.ne'))).sub contDiffAt_id))

lemma image_outerRadius : outerRadius '' Ioi 0 = Ioi 1 := by
  refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact one_lt_outerRadius hs) fun ρ hρ ↦ ?_
  have hρ' : 0 < ρ - 1 := sub_pos.2 hρ
  have hlo : 0 < min 1 (ρ - 1) := lt_min one_pos hρ'
  have h1 : outerRadius (min 1 (ρ - 1)) ≤ ρ := by
    rw [outerRadius_of_le (by linarith [min_le_left (1 : ℝ) (ρ - 1)])]
    linarith [discRadius_le hlo.le, min_le_right (1 : ℝ) (ρ - 1)]
  have h2 : ρ ≤ outerRadius (max 2 ρ) := by
    rw [outerRadius_of_ge (by linarith [le_max_left (2 : ℝ) ρ])]
    exact le_max_right _ _
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc
    (by linarith [le_max_left (2 : ℝ) ρ, min_le_left (1 : ℝ) (ρ - 1)])
    (fun s _ ↦ (contDiffAt_outerRadius s).continuousAt.continuousWithinAt) ⟨h1, h2⟩
  exact ⟨s, hlo.trans_le hs.1, e⟩

lemma image_innerRadius : innerRadius '' Ioi 0 = Ioo 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact innerRadius_mem hs) fun ρ hρ ↦ ?_
  have hlo : 0 < min ρ (3 / 4) := lt_min hρ.1 (by norm_num)
  set hi := max 1 (1 / 4 / (1 - ρ))
  have h1 : innerRadius (min ρ (3 / 4)) ≤ ρ := by
    rw [innerRadius_of_le (min_le_right _ _)]; exact min_le_left _ _
  have hhi : 0 < hi := one_pos.trans_le (le_max_left _ _)
  have h2 : ρ ≤ innerRadius hi := by
    rw [innerRadius_of_ge (by linarith [le_max_left (1 : ℝ) (1 / 4 / (1 - ρ))])]
    have : 1 / 4 / hi ≤ 1 - ρ := by
      have h : 1 / 4 / (1 - ρ) ≤ hi := le_max_right _ _
      rw [div_le_iff₀ (by linarith [hρ.2])] at h
      rw [div_le_iff₀ hhi]
      linarith
    linarith [discRadius_le (show 0 ≤ 1 / 4 / hi by positivity), hρ.2]
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc
    (by linarith [min_le_right ρ (3 / 4), le_max_left (1 : ℝ) (1 / 4 / (1 - ρ))])
    (fun s hs ↦ (contDiffAt_innerRadius (hlo.trans_le hs.1)).continuousAt.continuousWithinAt)
    ⟨h1, h2⟩
  exact ⟨s, hlo.trans_le hs.1, e⟩

/-- The radial map with the given radius. -/
def radialMap (ρ : ℝ → ℝ) : E2 → E2 := PuncturedSum.radial 1 fun s ↦ ρ s / s

lemma radialMap_apply (ρ : ℝ → ℝ) (x : E2) : radialMap ρ x = (ρ ‖x‖ / ‖x‖) • x := rfl

lemma radialMap_zero (ρ : ℝ → ℝ) : radialMap ρ 0 = 0 := by simp [radialMap_apply]

lemma radialMap_of_eq {ρ : ℝ → ℝ} {x : E2} (h : ρ ‖x‖ = ‖x‖) : radialMap ρ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact radialMap_zero ρ
  · rw [radialMap_apply, h, div_self (norm_ne_zero_iff.2 hx), one_smul]

lemma norm_radialMap {ρ : ℝ → ℝ} {x : E2} (hx : x ≠ 0) (hρ : 0 ≤ ρ ‖x‖) :
    ‖radialMap ρ x‖ = ρ ‖x‖ := by
  rw [radialMap_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

lemma exists_radialMap_eq {ρ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hρ : 0 < ρ s) {z : E2}
    (hz : ‖z‖ = ρ s) : ∃ x, ‖x‖ = s ∧ radialMap ρ x = z := by
  refine ⟨(s / ρ s) • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hz, div_mul_cancel₀ _ hρ.ne']
  · have h : ‖(s / ρ s) • z‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hz, div_mul_cancel₀ _ hρ.ne']
    rw [radialMap_apply, h, smul_smul, div_mul_div_cancel₀ hs.ne', div_self hρ.ne', one_smul]

lemma radialMap_injOn {ρ : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < ρ s)
    (hder : ∀ s, 0 < s → ∃ c, 0 < c ∧ HasDerivAt ρ c s) : InjOn (radialMap ρ) {0}ᶜ := by
  have hm : StrictMonoOn ρ (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ (hder s hs).choose_spec.2.continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Ioi] at hs
      rw [(hder s hs).choose_spec.2.deriv]
      exact (hder s hs).choose_spec.1
  intro x (hx : x ≠ 0) y (hy : y ≠ 0) h
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  have hn := congrArg norm h
  rw [norm_radialMap hx (hpos _ hx').le, norm_radialMap hy (hpos _ hy').le] at hn
  have e := hm.injOn hx' hy' hn
  rw [radialMap_apply, radialMap_apply, ← e] at h
  exact (smul_right_injective E2 (by have := hpos _ hx'; positivity)) h

/-- A radial map with increasing positive radius is a positive chart off the origin. -/
theorem radialMap_chart {ρ : ℝ → ℝ} {x : E2} (hx : x ≠ 0) (hpos : 0 < ρ ‖x‖)
    (hder : ∃ c, 0 < c ∧ HasDerivAt ρ c ‖x‖) (hρ : ∀ s, 0 < s → ContDiffAt ℝ ∞ ρ s) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (radialMap ρ) x ∧
      PreservesOrientationAt (standardOrientation 2) (standardOrientation 2) (radialMap ρ) x := by
  obtain ⟨c, hc, hd⟩ := hder
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hF := PuncturedSum.hasFDerivAt_radial 1 (g := fun s ↦ ρ s / s) hx
    (hd.div (hasDerivAt_id _) hn)
  have hdet := PuncturedSum.det_radial 1 (g := fun s ↦ ρ s / s)
    (g' := (c * ‖x‖ - ρ ‖x‖ * 1) / ‖x‖ ^ 2) hx (div_pos hpos (norm_pos_iff.2 hx)).ne'
  set T := (ρ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ E2 +
    (((c * ‖x‖ - ρ ‖x‖ * 1) / ‖x‖ ^ 2) • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x
  have hT : 0 < LinearMap.det T.toLinearMap := by
    refine lt_of_lt_of_eq ?_ hdet.symm
    have e : ρ ‖x‖ / ‖x‖ + (c * ‖x‖ - ρ ‖x‖ * 1) / ‖x‖ ^ 2 * ‖x‖ = c := by
      field_simp; ring
    rw [e]; positivity
  have hb : Bijective T.toLinearMap :=
    ((LinearMap.isUnit_iff_range_eq_top _).trans LinearMap.range_eq_top).1
      (LinearMap.isUnit_iff_isUnit_det _ |>.2 hT.ne'.isUnit) |> fun h ↦
      ⟨LinearMap.injective_iff_surjective.2 h, h⟩
  refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_compl_singleton (fun y hy ↦ ?_) hx ?_,
    PuncturedSum.preservesOrientationAt_of_hasFDerivAt 1 hF hT⟩
  · exact (PuncturedSum.contMDiffAt_radial 1 hy ((hρ _ (norm_pos_iff.2 hy)).div contDiffAt_id
      (norm_ne_zero_iff.2 hy))).contMDiffWithinAt
  · rw [mfderiv_eq_fderiv, show fderiv ℝ (radialMap ρ) x = T from hF.fderiv]
    exact hb

/-- A point of the plane as a complex number. -/
def toComplex (x : E2) : ℂ := ⟨x 0, x 1⟩

lemma exists_polar {x : E2} (hx : x ≠ 0) : ∃ r u : ℝ, 0 < r ∧ ‖x‖ = r ∧
    x = r • !₂[Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u)] ∧
    toComplex x = r * unitPoint u := by
  have hz : toComplex x ≠ 0 := fun h ↦ hx (by
    ext i
    fin_cases i <;> simpa [toComplex, Complex.ext_iff] using (by first
      | exact congrArg Complex.re h | exact congrArg Complex.im h))
  obtain ⟨r, u, hr, e⟩ := exists_eq_mul_unitPoint hz
  have he := e
  rw [SliceBox.coe_unitPoint, Complex.ext_iff] at he
  simp [toComplex, -Complex.ofReal_cos, -Complex.ofReal_sin] at he
  have hx' : x = r • !₂[Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u)] := by
    ext i; fin_cases i <;> simp [he.1, he.2]
  refine ⟨r, u, hr, ?_, hx', e⟩
  rw [hx', norm_smul, Real.norm_of_nonneg hr.le, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- The part of the tube over the angle zero is the slice outside the circle. -/
lemma tube_slice_zero {x : E2} (hx : x ≠ 0) :
    ∃ r u : ℝ, 0 < r ∧ toComplex x = r * unitPoint u ∧
      SliceBox.tube (u, r * unitPoint 0) = slice (radialMap (fun s ↦ 1 + discRadius s) x) := by
  obtain ⟨r, u, hr, hn, hx', e⟩ := exists_polar hx
  refine ⟨r, u, hr, e, ?_⟩
  rw [SliceBox.tube, squeeze_eq (by norm_num), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, unitPoint, Circle.norm_coe, mul_one, radialMap_apply, hn,
    slice_apply, hx']
  ext i
  fin_cases i <;> simp [SliceBox.cylinder, discRadius] <;> field_simp

/-- The part of the tube over the angle one half is the slice inside the circle. -/
lemma tube_slice_half {x : E2} (hx : x ≠ 0) :
    ∃ r u : ℝ, 0 < r ∧ toComplex x = r * unitPoint u ∧
      SliceBox.tube (u, r * unitPoint (1 / 2)) =
        slice (radialMap (fun s ↦ 1 - discRadius s) x) := by
  obtain ⟨r, u, hr, hn, hx', e⟩ := exists_polar hx
  refine ⟨r, u, hr, e, ?_⟩
  have hh : unitPoint (1 / 2) = -1 := by
    rw [SliceBox.coe_unitPoint, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp
  rw [SliceBox.tube, squeeze_eq (by norm_num), hh, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, norm_neg, norm_one, mul_one, radialMap_apply, hn,
    slice_apply, hx']
  ext i
  fin_cases i <;> simp [SliceBox.cylinder, discRadius] <;> field_simp <;> ring

end Canon.SphereHandle

end
