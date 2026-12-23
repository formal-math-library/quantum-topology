import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Arc

/-!
# The two hemispheres as images of the ball

The closed ball, turned half way about the vertical axis, goes by inverse stereographic projection
onto the southern hemisphere, preserving orientation; its reflection in the equator goes onto the
northern one, reversing it.

## Main definitions

* `Canon.DoubledBall.south`, `Canon.DoubledBall.mirror`: the map and the reflection.
-/

noncomputable section

open Set Function Module Metric Canon.Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.DoubledBall

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The ball onto the southern hemisphere. -/
def south (x : BallArc.domain.Space) : SphereThree :=
  toSphereThree (halfTurn (BallArc.domain.val x))

theorem coe_south (x : BallArc.domain.Space) :
    (south x).1 = spherePoint (halfTurn (BallArc.domain.val x)) := rfl

/-- The reflection in the equator. -/
def reflection : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ EuclideanSpace.single (3 : Fin 4) (1 : ℝ))ᗮ.reflection

theorem reflection_apply (p : E4) : reflection p = flip p := by
  rw [reflection, Submodule.reflection_orthogonal]
  show -((ℝ ∙ EuclideanSpace.single (3 : Fin 4) (1 : ℝ)).reflection p) = _
  rw [Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [flip, EuclideanSpace.inner_single_left]
  ring

/-- The reflection on the sphere. -/
def mirror : SphereThree ≃ₜ SphereThree := sphereIsometryMap (n := 3) reflection

theorem coe_mirror (q : SphereThree) : (mirror q).1 = flip q.1 := reflection_apply q.1

theorem flip_flip (p : E4) : flip (flip p) = p := by
  ext i; fin_cases i <;> simp [flip]

theorem mirror_mirror (q : SphereThree) : mirror (mirror q) = q := by
  refine Subtype.ext ?_
  rw [coe_mirror, coe_mirror, flip_flip]

theorem contMDiff_mirror : ContMDiff (𝓡 3) (𝓡 3) ∞ mirror :=
  contMDiff_sphereIsometryMap (n := 3) reflection

theorem isOrientationReversing_mirror :
    IsOrientationReversing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      mirror := by
  refine isOrientationReversing_sphereIsometryMap (n := 3) reflection ?_
  rw [reflection, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

theorem contMDiff_south : ContMDiff (collarModel 2) (𝓡 3) ∞ south :=
  contMDiff_toSphereThree.comp
    ((halfTurn.contDiff.contMDiff).comp BallArc.domain.contMDiff_val)

theorem injective_south : Injective south := fun x y h ↦ by
  have := congrArg halfTurn (toSphereThree_injective h)
  rw [halfTurn_halfTurn, halfTurn_halfTurn] at this
  exact BallArc.domain.val_injective this

theorem differential_coe_toSphereThree (v w : E3) :
    differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) (toSphereThree v)
      (differential (𝓡 3) (𝓡 3) toSphereThree v w) = pushVector v w := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp v
    ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := E4)).mdifferentiableAt
      (x := toSphereThree v) (by simp))
    (contMDiff_toSphereThree.mdifferentiableAt (by simp) (x := v))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h w).symm.trans (fderiv_spherePoint v w)

theorem differential_south (x : BallArc.domain.Space)
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) south x w =
      differential (𝓡 3) (𝓡 3) toSphereThree (halfTurn (BallArc.domain.val x))
        (halfTurn (differential (collarModel 2) (𝓡 3) BallArc.domain.val x w)) := by
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) BallArc.domain.val x :=
    BallArc.domain.contMDiff_val.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt (𝓡 3) (𝓡 3) halfTurn (BallArc.domain.val x) :=
    halfTurn.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have h1 := mfderiv_comp x hR hv
  rw [mfderiv_eq_fderiv, halfTurn.fderiv] at h1
  have h2 := mfderiv_comp x
    (contMDiff_toSphereThree.mdifferentiableAt (by simp)
      (x := halfTurn (BallArc.domain.val x))) (hR.comp x hv)
  exact (DFunLike.congr_fun h2 w).trans (congrArg _ (DFunLike.congr_fun h1 w))

theorem differential_coe_south (x : BallArc.domain.Space)
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) (south x)
        (differential (collarModel 2) (𝓡 3) south x w) =
      pushVector (halfTurn (BallArc.domain.val x))
        (halfTurn (differential (collarModel 2) (𝓡 3) BallArc.domain.val x w)) := by
  rw [differential_south]
  exact differential_coe_toSphereThree _ _

theorem injective_differential_south (x : BallArc.domain.Space) :
    Injective (differential (collarModel 2) (𝓡 3) south x) := fun v w h ↦ by
  rw [differential_south, differential_south] at h
  have h' := congrArg halfTurn (mfderiv_toSphereThree_injective _ h)
  rw [halfTurn_halfTurn, halfTurn_halfTurn] at h'
  exact (BallArc.domain.bijective_differential_val x).1 h'

theorem differential_coe_mirror (q : SphereThree) (v : E3) :
    differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) (mirror q)
        (differential (𝓡 3) (𝓡 3) mirror q v) =
      flip (differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) q v) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) (𝓡 4) ∞ (Subtype.val : SphereThree → E4) := contMDiff_coe_sphere
  have h := mfderiv_comp q ((hι (mirror q)).mdifferentiableAt (by simp))
    ((contMDiff_mirror q).mdifferentiableAt (by simp))
  have h' := mfderiv_comp q
    reflection.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((hι q).mdifferentiableAt (by simp))
  rw [(reflection.toContinuousLinearEquiv.hasFDerivAt (x := q.1)).hasMFDerivAt.mfderiv] at h'
  exact ((DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun h' v)).trans (reflection_apply _)

theorem injective_differential_mirror (q : SphereThree) :
    Injective (differential (𝓡 3) (𝓡 3) mirror q) := fun v w h ↦ by
  have := congrArg (differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) (mirror q)) h
  rw [differential_coe_mirror, differential_coe_mirror] at this
  have hF : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine injective_mvfderiv_subtypeVal_sphere q ?_
  have h2 := congrArg flip this
  rw [flip_flip, flip_flip] at h2
  exact h2

/-- The ball covers the southern hemisphere. -/
theorem range_south : range south = {q : SphereThree | q.1 3 ≤ 0} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    show spherePoint (halfTurn (BallArc.domain.val x)) 3 ≤ 0
    have h := mem_closedBall_zero_iff.1 (BallArc.domain.val_mem x)
    have e := EuclideanSpace.norm_sq_eq (BallArc.domain.val x)
    simp [Fin.sum_univ_three] at e
    rw [spherePoint_eq, sqLength_halfTurn]
    simp only [sqLength]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [norm_nonneg (BallArc.domain.val x)]
  · intro (hq : q.1 3 ≤ 0)
    have hn : q ≠ SphereThree.northPole := fun h ↦ by
      subst h
      simp [SphereThree.northPole, SphereThree.mk'] at hq; linarith
    set v := halfTurn (ofSphereThree q) with hv
    have he : toSphereThree (halfTurn v) = q := by
      rw [hv, halfTurn_halfTurn, toSphereThree_ofSphereThree hn]
    have hball : v ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff]
      have h3 : spherePoint (halfTurn v) 3 ≤ 0 := by
        show (toSphereThree (halfTurn v)).1 3 ≤ 0
        rw [he]; exact hq
      rw [spherePoint_eq, sqLength_halfTurn] at h3
      have e := EuclideanSpace.norm_sq_eq v
      simp [Fin.sum_univ_three] at e
      simp [sqLength] at h3
      have hp : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 1 := by positivity
      rw [div_nonpos_iff] at h3
      rcases h3 with ⟨-, h⟩ | ⟨h, -⟩ <;> nlinarith [norm_nonneg v]
    exact ⟨⟨v, hball⟩, he⟩

/-- The equator is the image of the boundary. -/
theorem south_apply_three (x : BallArc.domain.Space) :
    (south x).1 3 = 0 ↔ ‖BallArc.domain.val x‖ = 1 := by
  have e := EuclideanSpace.norm_sq_eq (BallArc.domain.val x)
  simp [Fin.sum_univ_three] at e
  have hp : (sqLength (BallArc.domain.val x) + 1) ≠ 0 := (sqLength_add_one_pos _).ne'
  rw [coe_south, spherePoint_eq, sqLength_halfTurn]
  simp [hp]
  simp only [sqLength]
  constructor <;> intro h <;> nlinarith [norm_nonneg (BallArc.domain.val x)]

/-- The ball goes onto the hemisphere preserving orientation. -/
theorem isOrientationPreserving_south :
    IsOrientationPreserving BallArc.domain.orientation (ManifoldOrientation.sphere 3) south := by
  have hR : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) halfTurn := by
    intro x
    have hd : differential (𝓡 3) (𝓡 3) halfTurn x = halfTurn :=
      mfderiv_eq_fderiv.trans halfTurn.fderiv
    rw [hd]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, halfTurn_apply]
  exact IsOrientationPreserving.comp preservesOrientationAt_toSphereThree
    (hR.comp BallArc.domain.isOrientationPreserving_val
      (halfTurn.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp))
      (BallArc.domain.contMDiff_val.mdifferentiable (by simp)))
    (contMDiff_toSphereThree.mdifferentiable (by simp))
    ((halfTurn.contDiff.contMDiff.comp BallArc.domain.contMDiff_val).mdifferentiable (n := ∞)
      (by simp))

end Canon.DoubledBall

end
