import Canon.Other.Proofs.Lemmas.Knot.SphereFold
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The two stereographic charts of the sphere

Stereographic projection from the south pole is a positive chart off the south pole; composed with
the half turn about the first axis it is a positive chart about the south pole.

## Main results

* `Canon.SphereHandle.projection_chart`
* `Canon.SphereHandle.southChart_chart`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private instance : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- A parametrisation of the sphere with a left inverse which is positive at the origin is
positive, and the left inverse is a positive chart at its points. -/
theorem chart_of_leftInverse {J : E2 → E3} (hJ : ContDiff ℝ ∞ J) (hJs : ∀ w, J w ∈ sphere 0 1)
    {p : E3 → E2} (hp : ∀ w, DifferentiableAt ℝ p (J w)) (hpJ : ∀ w, p (J w) = w)
    (h0 : 0 < (Matrix.of ![(J 0).ofLp, (fderiv ℝ J 0 (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ J 0 (EuclideanSpace.single 1 1)).ofLp]).det) :
    let j : E2 → UnitSphere 2 := fun w ↦ ⟨J w, hJs w⟩
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j ∧
      IsOrientationPreserving (standardOrientation 2) (ManifoldOrientation.sphere 2) j ∧
      ∀ w, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v : UnitSphere 2 ↦ p v) (j w) ∧
        PreservesOrientationAt (ManifoldOrientation.sphere 2) (standardOrientation 2)
          (fun v : UnitSphere 2 ↦ p v) (j w) := by
  intro j
  have hj : ContMDiff (𝓡 2) (𝓡 2) ∞ j := hJ.contMDiff.codRestrict_sphere hJs
  have hval : ∀ w, (sphereIncl (j w)).comp (differential (𝓡 2) (𝓡 2) j w) = fderiv ℝ J w :=
    fun w ↦ by
      have h := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (E := E3) (n := 2)).mdifferentiableAt
        (x := j w) (by simp)) (hj.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      exact h.symm
  have hb : ∀ w, Bijective (differential (𝓡 2) (𝓡 2) j w) := fun w ↦ by
    have hid := ((hp w).hasFDerivAt.comp w (hJ.differentiable (by simp) w).hasFDerivAt).unique
      ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall fun u ↦ hpJ u))
    have hi : Injective (fderiv ℝ J w) := fun a b e ↦ by
      have ha := DFunLike.congr_fun hid a
      have hb := DFunLike.congr_fun hid b
      simp only [ContinuousLinearMap.comp_apply, e] at ha
      exact (ha.symm.trans hb : a = b)
    have hd : Injective (differential (𝓡 2) (𝓡 2) j w) := fun a b e ↦ hi (by
      rw [← hval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e])
    exact ⟨hd, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 2) (𝓡 2) j w).toLinearMap)).1 hd⟩
  have hl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j := isLocalDiffeomorph_of_bijective_mfderiv hj hb
  have h1 : PreservesOrientationAt (standardOrientation 2) (ManifoldOrientation.sphere 2) j 0 := by
    refine (preservesOrientationAt_or_neg (hb 0)).resolve_right fun hn ↦ ?_
    obtain ⟨h, hn⟩ := hn
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
    have hpos := (hn b).1 (isPositiveFrame_orientation_self b)
    refine IsPositiveFrame.not_neg (o := sphereTangentOrientation (j 0)) ?_ hpos
    refine (isPositiveFrame_sphereTangentOrientation_two (j 0) _).2 ?_
    have e : ∀ i : Fin 2, sphereIncl (j 0) (frameMap (differential (𝓡 2) (𝓡 2) j 0).toLinearMap h b
        (Fin.cast finrank_euclideanSpace_fin.symm i)) =
        fderiv ℝ J 0 (EuclideanSpace.single i 1) := fun i ↦ by
      rw [← hval, ContinuousLinearMap.comp_apply]
      simp [frameMap, b]
    rw [e, e]
    exact h0
  have ho : IsOrientationPreserving (standardOrientation 2) (ManifoldOrientation.sphere 2) j :=
    fun w ↦ PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ ↦ (hj y).of_le (by simp)) (fun y _ ↦ hb y) (mem_univ 0) h1 (mem_univ w)
  refine ⟨hl, ho, fun w ↦ ?_⟩
  have hc : (fun v : UnitSphere 2 ↦ p v) ∘ j =ᶠ[𝓝 w] id := .of_forall hpJ
  have hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v : UnitSphere 2 ↦ p v) (j w) :=
    (hl w).of_comp_right
      (((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph w).congr_of_eventuallyEq hc)
  exact ⟨hd, PreservesOrientationAt.of_comp_right (ho w) ((preservesOrientationAt_id w).congr hc)
    (hd.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))⟩

/-- The half turn about the first axis. -/
def halfTurn : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[v 0, -v 1, -v 2]
      map_add' := fun v v' ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

lemma halfTurn_apply (v : E3) : halfTurn v = !₂[v 0, -v 1, -v 2] := rfl

lemma halfTurn_halfTurn (v : E3) : halfTurn (halfTurn v) = v := by
  ext i; fin_cases i <;> simp [halfTurn_apply]

lemma norm_halfTurn (v : E3) : ‖halfTurn v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, halfTurn_apply]

/-- Stereographic projection from the north pole, made positive by a half turn. -/
def southChart (v : UnitSphere 2) : E2 := SpherePlane.projection (halfTurn v)

lemma fderiv_embedding_zero :
    fderiv ℝ SpherePlane.embedding 0 (EuclideanSpace.single 0 1) = !₂[2, 0, 0] ∧
      fderiv ℝ SpherePlane.embedding 0 (EuclideanSpace.single 1 1) = !₂[0, 2, 0] := by
  have hF := fun (c : Fin 3) ↦ ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : E2)
    ((SpherePlane.contDiff_embedding.differentiable (by simp) 0).hasFDerivAt))
  have hd := fun (c : Fin 3) (v : E2) ↦
    HasFDerivAt.hasLineDerivAt (hF c) v
  have h0 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2)) 2 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul 2).div
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1) (by simp)).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / (1 + s ^ 2)) 0 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_sub 1).div
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1) (by simp)).congr_deriv ?_
    simp
  constructor <;> ext c <;> refine (hd c _).unique ?_ <;> fin_cases c
  · exact h0.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [SpherePlane.embedding])
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp [SpherePlane.embedding])
  · exact h2.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [SpherePlane.embedding])
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp [SpherePlane.embedding])
  · exact h0.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [SpherePlane.embedding])
  · exact h2.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [SpherePlane.embedding])

lemma differentiableAt_projection {v : E3} (h : 1 + v 2 ≠ 0) :
    DifferentiableAt ℝ SpherePlane.projection v := by
  refine differentiableAt_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp [SpherePlane.projection] <;> fun_prop (disch := exact h)

lemma one_add_embedding_ne_zero (w : E2) : 1 + SpherePlane.embedding w 2 ≠ 0 := by
  rw [SpherePlane.one_add_embedding]
  exact (div_pos two_pos (SpherePlane.denominator_pos w)).ne'

/-- Stereographic projection from the south pole is a positive chart off the south pole. -/
theorem projection_chart {v : UnitSphere 2} (hv : v ≠ SphereCurves.southPole) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v : UnitSphere 2 ↦ SpherePlane.projection v) v ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 2) (standardOrientation 2)
        (fun v : UnitSphere 2 ↦ SpherePlane.projection v) v := by
  have h := (chart_of_leftInverse SpherePlane.contDiff_embedding SpherePlane.embedding_mem
    (fun w ↦ differentiableAt_projection (one_add_embedding_ne_zero w))
    SpherePlane.projection_embedding ?_).2.2 (SpherePlane.projection v)
  · have e : (⟨SpherePlane.embedding (SpherePlane.projection v), SpherePlane.embedding_mem _⟩ :
        UnitSphere 2) = v := Subtype.ext <| SpherePlane.embedding_projection
      (mem_sphere_zero_iff_norm.1 v.2) fun h ↦ hv ?_
    · simp only [e] at h
      exact h
    · have hs := SphereCurves.sum_sq v
      rw [h] at hs
      refine Subtype.ext (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp [SphereCurves.southPole, h] <;>
        nlinarith [sq_nonneg ((v : E3) 0), sq_nonneg ((v : E3) 1)]
  · rw [fderiv_embedding_zero.1, fderiv_embedding_zero.2, Matrix.det_fin_three]
    simp [SpherePlane.embedding, Matrix.cons_val]

/-- The chart about the south pole is positive off the north pole. -/
theorem southChart_chart {v : UnitSphere 2} (hv : (v : E3) 2 ≠ 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ southChart v ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 2) (standardOrientation 2) southChart
        v := by
  have hs : ∀ w, halfTurn (SpherePlane.embedding w) ∈ sphere (0 : E3) 1 := fun w ↦ by
    rw [mem_sphere_zero_iff_norm, norm_halfTurn, ← mem_sphere_zero_iff_norm]
    exact SpherePlane.embedding_mem w
  have h := (chart_of_leftInverse (halfTurn.contDiff.comp SpherePlane.contDiff_embedding) hs
    (p := fun v ↦ SpherePlane.projection (halfTurn v)) (fun w ↦
      (differentiableAt_projection (by
        simp only [comp_apply, halfTurn_halfTurn]; exact one_add_embedding_ne_zero w)).comp _
        halfTurn.differentiableAt)
    (fun w ↦ by simp only [comp_apply, halfTurn_halfTurn, SpherePlane.projection_embedding])
    ?_).2.2 (southChart v)
  · have e : (⟨halfTurn (SpherePlane.embedding (southChart v)), hs _⟩ : UnitSphere 2) = v := by
      refine Subtype.ext ?_
      show halfTurn (SpherePlane.embedding (SpherePlane.projection (halfTurn v))) = v
      rw [SpherePlane.embedding_projection
        ((norm_halfTurn _).trans (mem_sphere_zero_iff_norm.1 v.prop))
        (by simpa [halfTurn_apply] using hv), halfTurn_halfTurn]
    simp only [comp_apply, e] at h
    exact h
  · rw [fderiv_comp _ halfTurn.differentiableAt
      (SpherePlane.contDiff_embedding.differentiable (by simp) 0), halfTurn.fderiv]
    simp only [ContinuousLinearMap.comp_apply, comp_apply, fderiv_embedding_zero.1,
      fderiv_embedding_zero.2, halfTurn_apply, Matrix.det_fin_three]
    simp [SpherePlane.embedding, Matrix.cons_val]

end Canon.SphereHandle

end
