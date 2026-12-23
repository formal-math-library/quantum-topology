/-
Tests for the closed unit disc.
-/
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for the closed unit disc

* The points of the disc are exactly the points of the plane of norm at most one; the centre is
  an interior point and `1`, `-1`, `i` are boundary points.
* The disc is diffeomorphic to the closed ball `Manifold.ClosedBall 2` by the identification of
  `ℂ` with `ℝ²` by the basis `1, i`, and this diffeomorphism preserves the orientations.
-/

namespace TopologicalFour.ClosedDiscTests

open scoped Manifold ContDiff
open Module

noncomputable section

/-- The disc fills exactly the closed unit disc of the plane. -/
theorem range_val : Set.range ClosedDisc.val = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.norm_val_le, fun hz => ⟨ClosedDisc.mk z hz, rfl⟩⟩

/-- The centre is not a boundary point. -/
theorem not_isBoundaryPoint_centre :
    ¬ (𝓡∂ 2).IsBoundaryPoint (ClosedDisc.mk 0 (by simp)) := by
  simp [ClosedDisc.isBoundaryPoint_iff]

/-- The points `1`, `-1` and `i` are boundary points. -/
theorem isBoundaryPoint_one_negOne_I :
    (𝓡∂ 2).IsBoundaryPoint (ClosedDisc.mk 1 (by simp)) ∧
      (𝓡∂ 2).IsBoundaryPoint (ClosedDisc.mk (-1) (by simp)) ∧
      (𝓡∂ 2).IsBoundaryPoint (ClosedDisc.mk Complex.I (by simp)) := by
  simp [ClosedDisc.isBoundaryPoint_iff]

/-- The identification of `ℂ` with `ℝ²` by the basis `1, i`. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The disc is diffeomorphic to the closed ball of `ℝ²`. -/
def toBall : ClosedDisc ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Manifold.ClosedBall 2 where
  toFun x := Manifold.ClosedBall.mk (toPlane x.val) (by simpa using x.norm_val_le)
  invFun y := ClosedDisc.mk (toPlane.symm y.val) (by simpa using y.norm_val_le)
  left_inv x := by ext1; simp
  right_inv y := by ext1; simp
  contMDiff_toFun := Manifold.ClosedBall.contMDiff_mk
    (toPlane.toContinuousLinearEquiv.contDiff.contMDiff.comp ClosedDisc.contMDiff_val)
    fun x => by simpa using x.norm_val_le
  contMDiff_invFun := ClosedDisc.contMDiff_mk
    (toPlane.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      Manifold.ClosedBall.contMDiff_val) fun y => by simpa using y.norm_val_le

/-- The diffeomorphism is the identification of the planes. -/
theorem val_toBall (x : ClosedDisc) : (toBall x).val = toPlane x.val := rfl

/-- The identification of the planes preserves the orientations `1, i` and `e₀, e₁`. -/
theorem preserves_toPlane :
    Surface.CircleDomain.planeOrientation.Preserves (Manifold.Orientation.euclidean 2) toPlane := by
  intro z
  refine ⟨toPlane.toLinearEquiv, fun v => ?_, ?_⟩
  · have h := (toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt (x := z)).mfderiv
    exact (DFunLike.congr_fun h v).symm
  · have hmap : Complex.basisOneI.map toPlane.toLinearEquiv =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]
    simp only [Surface.CircleDomain.planeOrientation, Manifold.Orientation.euclidean,
      Manifold.Orientation.ofModel, Complex.orientation, Orientation.reindex_apply,
      Basis.orientation, ← hmap]
    rfl

/-- The inclusion in the plane preserves the orientations. -/
theorem preserves_val :
    ClosedDisc.orientation.Preserves Surface.CircleDomain.planeOrientation ClosedDisc.val :=
  Manifold.Orientation.preserves_comap Surface.CircleDomain.planeOrientation ClosedDisc.val
    (ClosedDisc.contMDiff_val.of_le (by simp)) ClosedDisc.bijective_mfderiv_val

/-- The diffeomorphism with the closed ball preserves the orientations. -/
theorem preserves_toBall :
    ClosedDisc.orientation.Preserves (Manifold.ClosedBall.orientation 2) toBall := by
  intro x
  have hval : ClosedDisc.orientation.PreservesAt Surface.CircleDomain.planeOrientation
      ClosedDisc.val x := preserves_val x
  have h1 : ClosedDisc.orientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (toPlane ∘ ClosedDisc.val) x :=
    (preserves_toPlane x.val).comp hval
      (toPlane.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero _)
      (ClosedDisc.contMDiff_val.mdifferentiable (by simp) _)
  have h2 : (Manifold.ClosedBall.orientation 2).PreservesAt (Manifold.Orientation.euclidean 2)
      Manifold.ClosedBall.val (toBall x) := Manifold.ClosedBall.preserves_val _
  have hbij : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) toBall x) := by
    rw [← toBall.mfderivToContinuousLinearEquiv_coe (x := x) (by simp)]
    exact (toBall.mfderivToContinuousLinearEquiv (by simp) x).bijective
  rcases Manifold.Orientation.preservesAt_or_neg ClosedDisc.orientation
      (Manifold.ClosedBall.orientation 2) hbij with h | h
  · exact h
  · exfalso
    have h3 := (Manifold.Orientation.preserves_comap (-Manifold.Orientation.euclidean 2)
      (Manifold.ClosedBall.val (n := 2)) (Manifold.ClosedBall.contMDiff_val.of_le (by simp))
      Manifold.ClosedBall.bijective_mfderiv_val (toBall x))
    rw [Manifold.Orientation.comap_neg] at h3
    exact h1.not_neg (h3.comp h (Manifold.ClosedBall.contMDiff_val.mdifferentiable (by simp) _)
      (toBall.contMDiff.mdifferentiable (by simp) _))

end

end TopologicalFour.ClosedDiscTests
