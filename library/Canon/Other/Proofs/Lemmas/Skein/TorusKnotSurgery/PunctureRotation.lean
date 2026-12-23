import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PunctureCircles

/-!
# The rotation of the three punctures

The homography of order three that permutes the punctures and infinity cyclically gives a
diffeomorphism of the product of the circle and the plane without the punctures, preserving the
orientation and carrying the coordinate at each puncture to one at the next.

## Main definitions

* `Canon.Skein.PantsCircle.rotate`

## Main results

* `Canon.Skein.PantsCircle.eventually_punctureChart_rotate`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Filter
open Canon.SolidTorus (cover coverManifoldOrientation coverOrientation)

namespace Canon.Skein.PantsCircle

/-- The homography that takes `-2` to `2`, `2` to infinity and infinity to `-2`. -/
def rotatePlane (z : ℂ) : ℂ := 2 * (z + 6) / (2 - z)

/-- The rotation of the product of the circle and the plane. -/
def rotate (x : Circle × ℂ) : Circle × ℂ := (x.1, rotatePlane x.2)

/-- The change of the coordinates at the punctures under the rotation. -/
def rotateChart : Fin 3 → ℂ → ℂ :=
  ![fun w => 4 * w / (4 - w), fun w => -w / (2 * (8 + w)), fun w => 16 * w / (2 * w - 1)]

/-- The rotation keeps the product over the plane without the punctures. -/
lemma rotate_mem_ambient {x : Circle × ℂ} (hx : x ∈ ambient) : rotate x ∈ ambient := by
  obtain ⟨h₁, h₂⟩ := hx
  have h : 2 - x.2 ≠ 0 := fun h => h₂ (by linear_combination -h)
  refine ⟨?_, ?_⟩
  · rw [show (rotate x).2 + 2 = 16 / (2 - x.2) by simp only [rotate, rotatePlane]; field_simp; ring]
    exact div_ne_zero (by norm_num) h
  · rw [show (rotate x).2 - 2 = 4 * (x.2 + 2) / (2 - x.2) by
      simp only [rotate, rotatePlane]; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) h₁) h

/-- The rotation is injective off the punctures. -/
lemma rotate_injOn : InjOn rotate (ambient : Set (Circle × ℂ)) := fun x hx y hy h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine Prod.ext h₁ ?_
  have hx' : 2 - x.2 ≠ 0 := fun h => hx.2 (by linear_combination -h)
  have hy' : 2 - y.2 ≠ 0 := fun h => hy.2 (by linear_combination -h)
  simp only [rotate, rotatePlane] at h₂
  rw [div_eq_div_iff hx' hy'] at h₂
  linear_combination h₂ / 16

/-- The real derivative of a map with a nonzero complex derivative has positive determinant. -/
lemma det_fderiv_pos_of_hasDerivAt {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a z) (ha : a ≠ 0) :
    0 < LinearMap.det (fderiv ℝ f z).toLinearMap := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [← neg_lt_iff_pos_add]
  have : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  rw [Complex.normSq_apply] at this
  linarith

/-- The derivative of the rotation. -/
lemma hasDerivAt_rotatePlane {z : ℂ} (h : 2 - z ≠ 0) :
    HasDerivAt rotatePlane (16 / (2 - z) ^ 2) z := by
  refine ((((hasDerivAt_id z).add_const 6).const_mul 2).fun_div ((hasDerivAt_id z).const_sub 2)
    h).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- A map of the plane with a nonzero complex derivative, times the circle, preserves the
orientation of the solid torus. -/
lemma contMDiffAt_prodMk_snd_and_preservesOrientationAt {h : ℂ → ℂ} {a : ℂ} {x : Circle × ℂ}
    (hs : ContDiffAt ℝ ∞ h x.2) (hh : HasDerivAt h a x.2) (ha : a ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : Circle × ℂ => (p.1, h p.2)) x ∧
      PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation
        (fun p : Circle × ℂ => (p.1, h p.2)) x := by
  have hsm : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : Circle × ℂ => (p.1, h p.2)) x :=
    contMDiffAt_fst.prodMk (hs.contMDiffAt.comp x contMDiffAt_snd)
  refine ⟨hsm, ?_⟩
  obtain ⟨y, rfl⟩ := SolidTorus.surjective_cover x
  set g : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, h w.2)
  have hd : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ h y.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) y :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := h) (f := fun w : ℝ × ℂ => w.2) y
      (hs.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd)
  refine PreservesOrientationAt.of_comp_right (f := cover) (x := y) (o := coverManifoldOrientation)
    (SolidTorus.preserves_orientation_cover y) ?_ (hsm.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  rw [show (fun p : Circle × ℂ => (p.1, h p.2)) ∘ cover = cover ∘ g from rfl]
  refine PreservesOrientationAt.comp (o' := coverManifoldOrientation)
    (SolidTorus.preserves_orientation_cover _) ?_
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) g y).toLinearMap
    coverOrientation coverOrientation
  rw [differential, hd.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ coverOrientation).2 ?_
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ h y.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap =
      LinearMap.id.prodMap (fderiv ℝ h y.2).toLinearMap := by
    ext v <;> simp
  show 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _)
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact det_fderiv_pos_of_hasDerivAt hh ha

/-- The rotation is smooth and preserves the orientation off the punctures. -/
lemma contMDiffAt_rotate_and_preservesOrientationAt {x : Circle × ℂ} (hx : x ∈ ambient) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ rotate x ∧
      PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation rotate x := by
  have hz : 2 - x.2 ≠ 0 := fun h => hx.2 (by linear_combination -h)
  exact contMDiffAt_prodMk_snd_and_preservesOrientationAt
    (ContDiffAt.mul (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const))
      ((contDiffAt_const.sub contDiffAt_id).inv hz))
    (hasDerivAt_rotatePlane hz) (div_ne_zero (by norm_num) (pow_ne_zero 2 hz))

/-- The change of coordinates fixes the origin and is smooth with positive derivative there. -/
lemma rotateChart_spec (k : Fin 3) : rotateChart k 0 = 0 ∧
    (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ (rotateChart k) w) ∧
      0 < LinearMap.det (fderiv ℝ (rotateChart k) 0).toLinearMap := by
  have aux : ∀ {n d : ℂ → ℂ} {n' d' : ℂ}, ContDiff ℝ ∞ n → ContDiff ℝ ∞ d → n 0 = 0 → d 0 ≠ 0 →
      HasDerivAt n n' 0 → HasDerivAt d d' 0 → n' ≠ 0 → (fun w => n w / d w) 0 = 0 ∧
        (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ (fun w => n w / d w) w) ∧
          0 < LinearMap.det (fderiv ℝ (fun w => n w / d w) 0).toLinearMap := by
    intro n d n' d' hn hd hn0 hd0 hn' hd' h'
    refine ⟨by simp [hn0], ?_,
      det_fderiv_pos_of_hasDerivAt (hn'.fun_div hd' hd0) ?_⟩
    · filter_upwards [hd.continuous.continuousAt.eventually_ne hd0] with w hw
      exact hn.contDiffAt.mul (hd.contDiffAt.inv hw)
    · rw [hn0, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero h' hd0) (pow_ne_zero 2 hd0)
  fin_cases k
  · exact aux (n := fun w => 4 * w) (d := fun w => 4 - w) (n' := 4) (by fun_prop) (by fun_prop)
      (by simp) (by norm_num) (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 4)
      ((hasDerivAt_id (0 : ℂ)).const_sub 4) (by norm_num)
  · exact aux (n := fun w => -w) (d := fun w => 2 * (8 + w)) (n' := -1) (by fun_prop) (by fun_prop)
      (by simp) (by norm_num) (by simpa using (hasDerivAt_id (0 : ℂ)).fun_neg)
      (((hasDerivAt_id (0 : ℂ)).const_add 8).const_mul 2) (by norm_num)
  · exact aux (n := fun w => 16 * w) (d := fun w => 2 * w - 1) (n' := 16) (by fun_prop)
      (by fun_prop) (by simp) (by norm_num)
      (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul 16)
      (((hasDerivAt_id (0 : ℂ)).const_mul 2).sub_const 1) (by norm_num)

/-- The rotation carries the coordinate at a puncture to the changed one at the next. -/
lemma eventually_punctureChart_rotate (k : Fin 3) : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
    rotatePlane (punctureChart k w) = punctureChart (k + 1) (rotateChart k w) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (ε := 1 / 4) (by norm_num)),
    self_mem_nhdsWithin] with w hw h0
  rw [mem_ball_zero_iff] at hw
  change w ≠ 0 at h0
  have hne : ∀ {c : ℂ} {a : ℂ}, ‖a * w‖ < ‖c‖ → c + a * w ≠ 0 := fun {c a} h e => by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg] at h
    exact lt_irrefl _ h
  have h4 : 4 - w ≠ 0 := by
    rw [show 4 - w = 4 + (-1) * w by ring]; exact hne (by simp; linarith)
  have h8 : 8 + w ≠ 0 := by
    rw [show 8 + w = 8 + 1 * w by ring]; exact hne (by simp; linarith)
  have h1 : 2 * w - 1 ≠ 0 := by
    rw [show 2 * w - 1 = -1 + 2 * w by ring]; exact hne (by simp; linarith)
  fin_cases k <;> simp only [rotatePlane, punctureChart, rotateChart, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd]
  · rw [show 2 - (-2 + w) = 4 - w by ring]
    field_simp
    ring
  · rw [show 2 - (2 + w) = -w by ring, inv_div]
    field_simp
    ring
  · have e : 2 - w⁻¹ = (2 * w - 1) / w := by field_simp
    rw [e]
    field_simp
    ring

end Canon.Skein.PantsCircle

end
