import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscTangle
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Turn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The inversion in the unit cylinder

The inversion in the unit cylinder of space, preceded by a short shift of the axis inside a
smaller cylinder, carries what lies inside the cylinder and off the shifted axis outside it. It
commutes with vertical translations, so it keeps vertical vectors, fibres and the regularity of
shadows, and it reverses the radial segments that cross the cylinder at height zero.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vertical translation of a point does not move its axis distance. -/
lemma axisDistSq_add_vertical (q : E3) (s : ℝ) : axisDistSq (q + s • vertical) = axisDistSq q := by
  simp [axisDistSq, vertical]

/-- The inversion in the unit cylinder. -/
def cylinderInversion (q : E3) : E3 := !₂[q 0 / axisDistSq q, q 1 / axisDistSq q, q 2]

/-- The inversion inverts the squared distance from the axis. -/
lemma axisDistSq_cylinderInversion {q : E3} (h : axisDistSq q ≠ 0) :
    axisDistSq (cylinderInversion q) = (axisDistSq q)⁻¹ := by
  simp only [axisDistSq, cylinderInversion, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [axisDistSq] at h
  field_simp

/-- The inversion is an involution off the axis. -/
lemma cylinderInversion_cylinderInversion {q : E3} (h : axisDistSq q ≠ 0) :
    cylinderInversion (cylinderInversion q) = q := by
  ext i
  fin_cases i <;>
    simp [cylinderInversion, axisDistSq] <;> simp only [axisDistSq] at h <;> field_simp

/-- The inversion is smooth off the axis. -/
lemma contDiffAt_cylinderInversion {q : E3} (h : axisDistSq q ≠ 0) :
    ContDiffAt ℝ ∞ cylinderInversion q := by
  refine (contDiffAt_piLp 2).2 fun i => ?_
  have hc : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 => x k) q := fun k => by fun_prop
  fin_cases i <;> simp [cylinderInversion]
  · exact (hc 0).div contDiff_axisDistSq.contDiffAt h
  · exact (hc 1).div contDiff_axisDistSq.contDiffAt h
  · exact hc 2

/-- The inversion is immersive off the axis. -/
lemma injective_fderiv_cylinderInversion {q : E3} (h : axisDistSq q ≠ 0) :
    Injective (fderiv ℝ cylinderInversion q) := by
  have h' : axisDistSq (cylinderInversion q) ≠ 0 := by
    rw [axisDistSq_cylinderInversion h]; exact inv_ne_zero h
  have he : cylinderInversion ∘ cylinderInversion =ᶠ[𝓝 q] id :=
    (contDiff_axisDistSq.continuous.continuousAt.eventually_ne h).mono fun x hx =>
      cylinderInversion_cylinderInversion hx
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q ((contDiffAt_cylinderInversion h').differentiableAt (by simp))
    ((contDiffAt_cylinderInversion h).differentiableAt (by simp)), fderiv_id] at hd
  intro a b hab
  have ha := DFunLike.congr_fun hd a
  have hb := DFunLike.congr_fun hd b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

/-- The weight of a shift of the axis supported in the cylinder of radius `r`. -/
def axisWeight (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2)

/-- The weight of a shift is smooth. -/
lemma contDiff_axisWeight (r : ℝ) : ContDiff ℝ ∞ (axisWeight r) := by
  unfold axisWeight
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- A shift of the axis supported in the cylinder of radius `r`. -/
def axisShift (r : ℝ) (v : ℝ × ℝ) (q : E3) : E3 :=
  q + axisWeight r (planeProj q) • !₂[v.1, v.2, 0]

/-- A shift fixes the points outside its cylinder. -/
lemma axisShift_eq_self {r : ℝ} (hr : r ≠ 0) (v : ℝ × ℝ) {q : E3} (h : r ^ 2 ≤ axisDistSq q) :
    axisShift r v q = q := by
  rw [axisShift, axisWeight, Real.smoothTransition.zero_of_nonpos, zero_smul, add_zero]
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- The weight is one near the axis. -/
lemma axisWeight_eq_one {r : ℝ} (hr : r ≠ 0) {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 / 2) :
    axisWeight r z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

/-- A shift is smooth. -/
lemma contDiff_axisShift (r : ℝ) (v : ℝ × ℝ) : ContDiff ℝ ∞ (axisShift r v) :=
  contDiff_id.add (((contDiff_axisWeight r).comp contDiff_planeProj).smul contDiff_const)

/-- A shift commutes with vertical translations. -/
lemma axisShift_add_vertical (r : ℝ) (v : ℝ × ℝ) (q : E3) (s : ℝ) :
    axisShift r v (q + s • vertical) = axisShift r v q + s • vertical := by
  simp only [axisShift, show planeProj (q + s • vertical) = planeProj q by
    simp [planeProj, vertical]]
  abel

/-- A short shift of the axis is injective with injective differential. -/
theorem exists_injective_axisShift {r : ℝ} (hr : r ≠ 0) :
    ∃ ε > 0, ∀ v : ℝ × ℝ, ‖v‖ < ε →
      Injective (axisShift r v) ∧ ∀ q, Injective (fderiv ℝ (axisShift r v) q) := by
  have hsupp : HasCompactSupport (axisWeight r) := by
    refine HasCompactSupport.intro (K := Metric.closedBall 0 |r|) (isCompact_closedBall _ _)
      fun z hz => Real.smoothTransition.zero_of_nonpos ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
      ← sq_le_sq, ← sq_le_sq, not_and_or, not_le, not_le] at hz
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    rcases hz with h | h <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hd : ContDiff ℝ ∞ (axisWeight r ∘ planeProj) :=
    (contDiff_axisWeight r).comp contDiff_planeProj
  obtain ⟨B, hB⟩ :=
    ((contDiff_axisWeight r).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  set P : E3 →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hP : planeProj = P := funext fun q => rfl
  set C := |B| * ‖P‖ + 1
  have hbound : ∀ q, ‖fderiv ℝ (axisWeight r ∘ planeProj) q‖ ≤ C := fun q => by
    rw [hP, fderiv_comp q ((contDiff_axisWeight r).differentiable (by simp) _)
      P.differentiableAt, P.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right ((hB (P q)).trans (le_abs_self B)) (norm_nonneg P)
    linarith
  refine ⟨1 / (2 * C), by positivity, fun v hv => ?_⟩
  set w : E3 := !₂[v.1, v.2, 0]
  have hw : ‖w‖ ≤ 2 * ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp [w]
    nlinarith [norm_fst_le v, norm_snd_le v, Real.norm_eq_abs v.1, Real.norm_eq_abs v.2,
      sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2, norm_nonneg v]
  have hCw : C * ‖w‖ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hv
    nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ C by positivity)]
  have hlip : ∀ a b, ‖(axisWeight r ∘ planeProj) a - (axisWeight r ∘ planeProj) b‖ ≤ C * ‖a - b‖ :=
    fun a b => Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd.differentiable (by simp) x) (fun x _ => hbound x) convex_univ (mem_univ b)
      (mem_univ a)
  refine ⟨fun a b hab => ?_, fun q x y hxy => ?_⟩
  · have he : a - b = ((axisWeight r ∘ planeProj) b - (axisWeight r ∘ planeProj) a) • w := by
      simp only [axisShift] at hab
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      simpa [w, add_comm] using hab
    have h1 : ‖a - b‖ ≤ C * ‖w‖ * ‖a - b‖ := by
      conv_lhs => rw [he, norm_smul]
      refine (mul_le_mul_of_nonneg_right (hlip b a) (norm_nonneg w)).trans_eq ?_
      rw [norm_sub_rev b a]
      ring
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (a - b)]))
  · have hf : HasFDerivAt (axisShift r v) (ContinuousLinearMap.id ℝ E3 +
        (fderiv ℝ (axisWeight r ∘ planeProj) q).smulRight w) q :=
      (hasFDerivAt_id q).add ((hd.differentiable (by simp) q).hasFDerivAt.smul_const w)
    rw [hf.fderiv] at hxy
    have he : x - y = -(fderiv ℝ (axisWeight r ∘ planeProj) q (x - y)) • w := by
      simp only [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply] at hxy
      rw [map_sub, neg_smul, sub_smul, neg_sub, sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hxy
    have h1 : ‖x - y‖ ≤ C * ‖w‖ * ‖x - y‖ := by
      conv_lhs => rw [he, norm_smul, norm_neg]
      refine (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg _))) (norm_nonneg w)).trans_eq ?_
      ring
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

/-- The inversion in the unit cylinder after a shift of the axis. -/
def outerMap (r : ℝ) (v : ℝ × ℝ) (q : E3) : E3 := cylinderInversion (axisShift r v q)

/-- The tangent map of the inversion after a shift of the axis. -/
def outerPoint (r : ℝ) (v : ℝ × ℝ) (z : TangentBundle (𝓡 3) E3) : TangentBundle (𝓡 3) E3 :=
  ⟨outerMap r v z.proj, fderiv ℝ (outerMap r v) z.proj z.2⟩

/-- The shifted inversion commutes with vertical translations. -/
lemma outerMap_add_vertical (r : ℝ) (v : ℝ × ℝ) (q : E3) (s : ℝ) :
    outerMap r v (q + s • vertical) = outerMap r v q + s • vertical := by
  rw [outerMap, axisShift_add_vertical, cylinderInversion, axisDistSq_add_vertical, outerMap,
    cylinderInversion]
  ext i
  fin_cases i <;> simp [vertical]

variable {r : ℝ} {v : ℝ × ℝ} {q : E3}

/-- Outside the cylinder of the shift the shifted inversion is the inversion. -/
lemma outerMap_eq_of_le (hr : r ≠ 0) (h : r ^ 2 ≤ axisDistSq q) :
    outerMap r v q = cylinderInversion q := by
  rw [outerMap, axisShift_eq_self hr v h]

/-- The shifted inversion is smooth off the shifted axis. -/
lemma contDiffAt_outerMap (hq : axisDistSq (axisShift r v q) ≠ 0) :
    ContDiffAt ℝ ∞ (outerMap r v) q :=
  (contDiffAt_cylinderInversion hq).comp q (contDiff_axisShift r v).contDiffAt

/-- The shifted inversion is immersive off the shifted axis. -/
lemma injective_fderiv_outerMap (hi : ∀ x, Injective (fderiv ℝ (axisShift r v) x))
    (hq : axisDistSq (axisShift r v q) ≠ 0) : Injective (fderiv ℝ (outerMap r v) q) := by
  have e : fderiv ℝ (outerMap r v) q =
      (fderiv ℝ cylinderInversion (axisShift r v q)).comp (fderiv ℝ (axisShift r v) q) :=
    fderiv_comp q ((contDiffAt_cylinderInversion hq).differentiableAt (by simp))
      ((contDiff_axisShift r v).differentiable (by simp) q)
  rw [e]
  exact (injective_fderiv_cylinderInversion hq).comp (hi q)

/-- The shifted inversion keeps the vertical direction. -/
lemma fderiv_outerMap_vertical (hq : axisDistSq (axisShift r v q) ≠ 0) :
    fderiv ℝ (outerMap r v) q vertical = vertical := by
  have hline : ∀ a : E3, HasDerivAt (fun s : ℝ => a + s • vertical) vertical 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add a
  have h1 : HasDerivAt (fun s : ℝ => outerMap r v (q + s • vertical))
      (fderiv ℝ (outerMap r v) q vertical) 0 :=
    ((contDiffAt_outerMap hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hline q) (by simp)
  simp only [outerMap_add_vertical] at h1
  exact h1.unique (hline _)

/-- What lies inside the cylinder and off the shifted axis is carried outside. -/
lemma one_lt_axisDistSq_outerMap (hr : r ≠ 0) (hr1 : r ^ 2 < 1)
    (hinj : Injective (axisShift r v)) (h1 : axisDistSq q < 1)
    (hq : axisDistSq (axisShift r v q) ≠ 0) : 1 < axisDistSq (outerMap r v q) := by
  rw [outerMap, axisDistSq_cylinderInversion hq]
  refine (one_lt_inv₀ (lt_of_le_of_ne (by rw [axisDistSq]; positivity) (Ne.symm hq))).2 ?_
  rcases lt_or_ge (axisDistSq (axisShift r v q)) (r ^ 2) with h | h
  · exact h.trans hr1
  · rwa [hinj (axisShift_eq_self hr v h)]

/-- The shifted inversion is injective over the plane. -/
lemma planeProj_eq_of_outerMap (hinj : Injective (axisShift r v)) {q' : E3}
    (hq : axisDistSq (axisShift r v q) ≠ 0) (hq' : axisDistSq (axisShift r v q') ≠ 0)
    (h : planeProj (outerMap r v q) = planeProj (outerMap r v q')) :
    planeProj q = planeProj q' := by
  have e : outerMap r v q =
      outerMap r v (q' + (outerMap r v q 2 - outerMap r v q' 2) • vertical) := by
    rw [outerMap_add_vertical]
    simp only [planeProj, Prod.ext_iff] at h
    ext i
    fin_cases i <;> simp [vertical, h.1, h.2]
  have e' := congrArg cylinderInversion e
  simp only [outerMap] at e'
  rw [cylinderInversion_cylinderInversion hq, cylinderInversion_cylinderInversion
    (by rw [axisShift_add_vertical, axisDistSq_add_vertical]; exact hq')] at e'
  rw [hinj e']
  simp [planeProj, vertical]

/-- The shifted inversion keeps bands. -/
lemma isBandAt_outerPoint (hi : ∀ x, Injective (fderiv ℝ (axisShift r v) x))
    {P : ℝ → TangentBundle (𝓡 3) E3} {t : ℝ} (hP : IsBandAt P t)
    (hq : axisDistSq (axisShift r v (P t).proj) ≠ 0) :
    IsBandAt (fun u => outerPoint r v (P u)) t := by
  have hf := contDiffAt_outerMap hq
  have h1 : ContDiffAt ℝ ∞ (fun u => (P u).proj) t := contMDiffAt_iff_contDiffAt.1
    (((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)) _).comp t hP.smooth)
  have h2 : ContDiffAt ℝ ∞ (fun u => ((P u).2 : E3)) t := contMDiffAt_iff_contDiffAt.1
    (((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3) (n := ∞)) _).comp t hP.smooth)
  set γ : ℝ → E3 := fun u => (P u).proj
  set w : ℝ → E3 := fun u => (P u).2
  have hG : ContDiffAt ℝ ∞ (fun u => (outerMap r v (γ u), fderiv ℝ (outerMap r v) (γ u) (w u))) t :=
    (ContDiffAt.comp t (g := outerMap r v) (f := γ) hf h1).prodMk
      ((ContDiffAt.comp t (g := fderiv ℝ (outerMap r v)) (f := γ)
        (hf.fderiv_right (m := ∞) (by simp)) h1).clm_apply h2)
  refine ⟨((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).contMDiffAt.comp t
    hG.contMDiffAt :), ?_⟩
  have hd : HasDerivAt (fun u => outerMap r v (γ u))
      (fderiv ℝ (outerMap r v) (γ t) (deriv γ t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) (l := outerMap r v) t
      (hf.differentiableAt (by simp)).hasFDerivAt (h1.differentiableAt (by simp)).hasDerivAt
  have hvel : ∀ η : ℝ → E3, (curveVelocity (𝓡 3) η t : E3) = deriv η t := fun η => by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := η) (x := t)
  have hi' : LinearIndependent ℝ (M := E3) ![(curveVelocity (𝓡 3) γ t : E3), w t] :=
    hP.independent
  rw [hvel] at hi'
  show LinearIndependent ℝ ![(curveVelocity (𝓡 3) (fun u => outerMap r v (γ u)) t : E3),
    fderiv ℝ (outerMap r v) (γ t) (w t)]
  rw [hvel, hd.deriv]
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hi' a b ?_
  refine injective_fderiv_outerMap hi hq ?_
  show fderiv ℝ (outerMap r v) (γ t) (a • deriv γ t + b • w t : E3) =
    fderiv ℝ (outerMap r v) (γ t) (0 : E3)
  rw [map_zero, map_add, map_smul, map_smul]
  exact hab

/-- The differential of the projection to the plane is the projection. -/
lemma differential_planeProj (q ξ : E3) :
    differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q ξ = planeProj ξ := by
  let P : E3 →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have h : HasFDerivAt planeProj P q := P.hasFDerivAt
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q ξ = _
  rw [h.hasMFDerivAt.mfderiv]
  rfl

/-- The shifted inversion keeps bands with immersed shadow. -/
lemma isShadowBandAt_outerPoint (hi : ∀ x, Injective (fderiv ℝ (axisShift r v) x))
    {P : ℝ → TangentBundle (𝓡 3) E3} {t : ℝ} (hP : IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj P t)
    (hq : axisDistSq (axisShift r v (P t).proj) ≠ 0) :
    IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj (fun u => outerPoint r v (P u)) t := by
  refine ⟨isBandAt_outerPoint hi hP.band hq, fun h0 => hP.shadow ?_⟩
  set γ : ℝ → E3 := fun u => (P u).proj
  have hvel : ∀ η : ℝ → E3, (curveVelocity (𝓡 3) η t : E3) = deriv η t := fun η => by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := η) (x := t)
  have h1 : ContDiffAt ℝ ∞ γ t := contMDiffAt_iff_contDiffAt.1
    (((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)) _).comp t hP.band.smooth)
  have hd : HasDerivAt (fun u => outerMap r v (γ u))
      (fderiv ℝ (outerMap r v) (γ t) (deriv γ t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) (l := outerMap r v) t
      ((contDiffAt_outerMap hq).differentiableAt (by simp)).hasFDerivAt
      (h1.differentiableAt (by simp)).hasDerivAt
  refine (differential_planeProj _ _).trans ?_
  replace h0 : planeProj (curveVelocity (𝓡 3) (fun u => outerMap r v (γ u)) t : E3) = 0 :=
    (differential_planeProj _ _).symm.trans h0
  rw [hvel, hd.deriv] at h0
  rw [hvel]
  set x : E3 := fderiv ℝ (outerMap r v) (γ t) (deriv γ t) with hx
  have hxz : x = x 2 • vertical := by
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    ext i
    fin_cases i <;> simp [vertical, h0.1, h0.2]
  have he : deriv γ t = x 2 • vertical := by
    refine injective_fderiv_outerMap hi hq ?_
    show x = fderiv ℝ (outerMap r v) (γ t) (x 2 • vertical)
    rw [map_smul, fderiv_outerMap_vertical hq]
    exact hxz
  simp [he, planeProj, vertical]

/-- A point of the radial segment through a point of the unit circle, with the vertical vector. -/
def spokePoint (θ : ℝ × ℝ) (τ : ℝ) : TangentBundle (𝓡 3) E3 :=
  ⟨!₂[Real.exp τ * θ.1, Real.exp τ * θ.2, 0], vertical⟩

variable {θ : ℝ × ℝ} {τ : ℝ}

/-- The squared distance of a point of a spoke from the axis. -/
lemma axisDistSq_spokePoint (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) :
    axisDistSq (spokePoint θ τ).proj = Real.exp (2 * τ) := by
  simp only [axisDistSq, spokePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.exp (2 * τ) = Real.exp τ * Real.exp τ by rw [← Real.exp_add]; ring_nf]
  linear_combination Real.exp τ * Real.exp τ * hθ

/-- The inversion reverses the radial segments outside the support of the shift. -/
lemma outerPoint_spokePoint (hr : r ≠ 0) (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1)
    (h : r ^ 2 ≤ Real.exp (2 * τ)) :
    outerPoint r v (spokePoint θ τ) = spokePoint θ (-τ) := by
  have hd := axisDistSq_spokePoint (τ := τ) hθ
  have hle : r ^ 2 ≤ axisDistSq (spokePoint θ τ).proj := hd ▸ h
  have hq : axisDistSq (axisShift r v (spokePoint θ τ).proj) ≠ 0 := by
    rw [axisShift_eq_self hr v hle, hd]; exact (Real.exp_pos _).ne'
  have hproj : outerMap r v (spokePoint θ τ).proj = (spokePoint θ (-τ)).proj := by
    rw [outerMap_eq_of_le hr hle, cylinderInversion, hd]
    have he : Real.exp (-τ) = Real.exp τ / Real.exp (2 * τ) := by
      rw [← Real.exp_sub]; ring_nf
    ext i
    fin_cases i <;> simp [spokePoint, he] <;> ring
  unfold outerPoint
  rw [hproj, show fderiv ℝ (outerMap r v) (spokePoint θ τ).proj (spokePoint θ τ).2 = vertical from
    fderiv_outerMap_vertical hq]
  rfl

end Canon.Skein

end
