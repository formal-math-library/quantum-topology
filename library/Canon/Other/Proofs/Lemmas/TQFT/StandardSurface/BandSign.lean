import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleModel
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.UpperSheet

/-!
# The signs of the bands across the holes

For the orientation of the standard surface given by its collar, the band across a hole on the
positive side of the first axis is positively oriented and the one on the negative side negatively.

## Main results

* `Canon.StandardSurface.isOrientationPreserving_arcBand_true`;
* `Canon.StandardSurface.isOrientationPreserving_arcBand_false`.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g k : ℕ}

/-- Halfway up a band across a hole the plane is turned as the side says. -/
private theorem det_plane_arcBand_quarter (hk : k < g) (s : Bool) :
    LinearMap.det (fderiv ℝ (plane ∘ arcBand g k s) (1 / 4, 0)).toLinearMap =
      sign s * (2 * arcRadius g k (holeAbscissa k)) := by
  set f : ℝ × ℝ → ℝ × ℝ := fun u =>
      (arcAbscissa k u.2, sign s * (arcMiddle g k (arcAbscissa k u.2) +
    arcRadius g k (arcAbscissa k u.2) * Real.cos (2 * Real.pi * u.1))) with hf
  have hfe : plane ∘ arcBand g k s = f := funext fun u => by
    simp [hf, plane, incl_arcBand hk, arcPoint, arcPlane]
  have hfd : DifferentiableAt ℝ f (1 / 4, 0) := by
    rw [← hfe]
    exact ((contMDiff_plane.comp (isAnnularBand_arcBand hk s).contMDiff).contDiff.differentiable
      (by simp)) _
  rw [hfe]
  set L := fderiv ℝ f (1 / 4, 0)
  have h0 : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
  have hx : HasDerivAt (fun x : ℝ => f (x, 0)) (L (1, 0)) (1 / 4) :=
    hfd.hasFDerivAt.comp_hasDerivAt (1 / 4 : ℝ)
      ((hasDerivAt_id' (1 / 4 : ℝ)).prodMk (hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)))
  have hx' : HasDerivAt (fun x : ℝ => f (x, 0))
      (0, -(sign s * (arcRadius g k (holeAbscissa k) * (2 * Real.pi)))) (1 / 4) := by
    refine HasDerivAt.prodMk (hasDerivAt_const (1 / 4 : ℝ) (arcAbscissa k (0 : ℝ))) ?_
    refine (((((hasDerivAt_id' (1 / 4 : ℝ)).const_mul (2 * Real.pi)).cos.const_mul
      (arcRadius g k (arcAbscissa k (0 : ℝ)))).const_add
      (arcMiddle g k (arcAbscissa k (0 : ℝ)))).const_mul (sign s)).congr_deriv ?_
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, h0]
    ring
  have hs' : (L (0, 1)).1 = 1 / Real.pi := by
    have h1 := (hasFDerivAt_fst (p := f (1 / 4, 0))).comp_hasDerivAt (0 : ℝ)
      (hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))))
    exact h1.unique ((((Real.hasDerivAt_arctan 0).div_const Real.pi)).const_add _ |>.congr_deriv
      (by simp))
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hx.unique hx', hs']
  field_simp

/-- Halfway up a band across a hole the upper sheet is flat. -/
private theorem flat_arcBand_quarter (hk : k < g) (s : Bool) :
    0 < incl (arcBand g k s (1 / 4, 0)) 2 ∧
      profile g =ᶠ[𝓝 (incl (arcBand g k s (1 / 4, 0)))] fun _ => edge := by
  have h0 : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
  have hc : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hs : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hk1 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have he : holeEdge k (holeAbscissa k) = 1 := by simp [holeEdge]
  set r := rim g (holeAbscissa k)
  have hr : r ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - holeAbscissa k ^ 2 :=
    Real.sq_sqrt (by simp [holeAbscissa]; nlinarith)
  have hr4 : 4 ≤ r := Real.le_sqrt_of_sq_le (by simp [holeAbscissa]; nlinarith)
  have hP : arcPlane g k (1 / 4, 0) = (holeAbscissa k, arcMiddle g k (holeAbscissa k)) := by
    simp only [arcPlane, h0, hc, mul_zero, add_zero]
  have hp : incl (arcBand g k s (1 / 4, 0)) =
      !₂[holeAbscissa k, sign s * arcMiddle g k (holeAbscissa k),
        arcRadius g k (holeAbscissa k) *
          √(arcStretch g k (holeAbscissa k, arcMiddle g k (holeAbscissa k)))] := by
    rw [incl_arcBand hk, arcPoint, hP]
    simp only [h0, hs, mul_one]
  obtain ⟨-, -, hR, hS⟩ := arcPlane_mem hk ((1 / 4, 0) : ℝ × ℝ)
  simp only [h0] at hR
  rw [hP] at hS
  rw [hp]
  refine ⟨by simpa using mul_pos hR (Real.sqrt_pos.2 hS), ?_⟩
  have hF : ∀ j, 1 / 2 < factor g j !₂[holeAbscissa k, sign s * arcMiddle g k (holeAbscissa k),
      arcRadius g k (holeAbscissa k) *
        √(arcStretch g k (holeAbscissa k, arcMiddle g k (holeAbscissa k)))] := fun j => by
    rcases j with _ | i
    · simp [factor, mul_pow, sign_sq, arcMiddle, he]
      nlinarith
    · simp [factor, mul_pow, sign_sq, arcMiddle, he]
      nlinarith [sq_nonneg (holeAbscissa k - 3 * (((i : ℕ) : ℝ) + 1))]
  filter_upwards [eventually_all.2 fun j =>
      ((contDiff_factor g j).continuous.continuousAt).eventually
    (eventually_gt_nhds (hF j))] with a ha
  exact profile_eq_edge fun j => (ha j).le

/-- The band across a hole on the positive side is positively oriented. -/
theorem isOrientationPreserving_arcBand_true (hk : k < g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (arcBand g k true) := by
  obtain ⟨hz, hflat⟩ := flat_arcBand_quarter hk true
  have hb := isAnnularBand_arcBand hk true
  have h : PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g)
      (arcBand g k true) (1 / 4, 0) := by
    refine (preservesOrientationAt_plane hz hflat).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation planeOrientation
    rw [differential, mfderiv_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [det_plane_arcBand_quarter hk true]
    have := (arcPlane_mem hk ((0, 0) : ℝ × ℝ)).2.2.1
    simpa [sign, arcAbscissa] using this
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.contMDiff.of_le (by simp)) y) (fun y _ => hb.bijective_mfderiv y)
    (mem_univ ((1 / 4, 0) : ℝ × ℝ)) h (mem_univ q)

/-- The band across a hole on the negative side is negatively oriented. -/
theorem isOrientationPreserving_arcBand_false (hk : k < g) :
    IsOrientationPreserving planeManifoldOrientation (-StandardCollar.orientation g)
      (arcBand g k false) := by
  obtain ⟨hz, hflat⟩ := flat_arcBand_quarter hk false
  have hb := isAnnularBand_arcBand hk false
  have h : PreservesOrientationAt planeManifoldOrientation (-StandardCollar.orientation g)
      (arcBand g k false) (1 / 4, 0) := by
    refine (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_plane hz hflat)
      ).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation (-planeOrientation)
    rw [differential, mfderiv_eq_fderiv]
    refine preservesOrientation_neg_of_det_neg ?_
    rw [det_plane_arcBand_quarter hk false]
    have := (arcPlane_mem hk ((0, 0) : ℝ × ℝ)).2.2.1
    simpa [sign, arcAbscissa] using this
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.contMDiff.of_le (by simp)) y) (fun y _ => hb.bijective_mfderiv y)
    (mem_univ ((1 / 4, 0) : ℝ × ℝ)) h (mem_univ q)

end Canon.StandardSurface

end
