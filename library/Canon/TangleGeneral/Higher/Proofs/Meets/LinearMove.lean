import Canon.TangleGeneral.Higher.Proofs.Birth.MoveOfCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedMarks
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Higher.Proofs.SheetFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Isotopies by linear maps of the coordinates

A smooth family of invertible linear maps of the coordinates over parameters and stages, the
identity at the stage zero, is an isotopy of the positions which takes families to their images.
Labels follow the stages run back, and classes of scale invariant data are kept by the map at the
stage one when the last time stays.

## Main definitions

* `TangleGeneral.Higher.timesEuclid A`: a map of the times as a map of vectors.
* `TangleGeneral.Higher.linearMove A`: **the isotopy.**

## Main results

* `TangleGeneral.Higher.linearMove_backMaps`: the maps along which labels follow.
* `TangleGeneral.Higher.good_classCondition_linearPointTime`: classes kept by such moves.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff unitInterval Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

/-- A map of the times as a map of the vectors of times. -/
def timesEuclid {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  (euclidVectorL d).comp (A.comp (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (Sum.inr i)))

/-- The times of an image. -/
@[simp]
theorem timesEuclid_apply_inr {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) (i : Fin d) :
    timesEuclid A v (Sum.inr i) = A (fun j ↦ v (Sum.inr j)) i :=
  rfl

/-- The matrix of the map of vectors is that of the times. -/
theorem timesMatrix_timesEuclid {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    timesMatrix (timesEuclid A) = LinearMap.toMatrix' A.toLinearMap := by
  ext i j
  simp only [timesMatrix, Matrix.of_apply, timesEuclid_apply_inr, LinearMap.toMatrix'_apply]
  refine congrArg (fun w ↦ A w i) (funext fun r ↦ ?_)
  simp [Pi.single_apply]

/-- Maps of the times compose as maps of vectors. -/
theorem timesEuclid_mul {d : ℕ} (A B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    timesEuclid A * timesEuclid B = timesEuclid (A * B) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext (i | i)
  · exact i.elim0
  · simp [mul_apply_eq_comp]

/-- The identity as a map of vectors. -/
theorem timesEuclid_one {d : ℕ} : timesEuclid (1 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext (i | i)
  · exact i.elim0
  · simp

variable {d l m : ℕ}

/-- **The isotopy of a family of linear maps** over parameters and stages. -/
def linearMove (A : (Fin (l + 1) → ℝ) × ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hA : ContDiff ℝ ∞ A) (hu : ∀ w, IsUnit (A w)) (h₀ : ∀ u, A (u, 0) = 1) :
    AmbientMove 0 d l :=
  AmbientMove.ofCoordinates (fun q ↦ A q.2 q.1) (fun q ↦ Ring.inverse (A q.2) q.1)
    ((hA.comp contDiff_snd).clm_apply contDiff_fst)
    ((ContDiff.comp (g := fun w ↦ Ring.inverse (A w))
      (contDiff_iff_contDiffAt.2 fun w ↦ ContDiffAt.comp (g := Ring.inverse) (f := A) w
        ((hu w).unit_spec ▸ contDiffAt_ringInverse ℝ (hu w).unit) hA.contDiffAt)
      contDiff_snd).clm_apply contDiff_fst)
    (fun y w ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu w)) y)
    (fun y w ↦ DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu w)) y)
    fun y w ↦ by simp [h₀]

variable {A : (Fin (l + 1) → ℝ) × ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hA : ContDiff ℝ ∞ A)
  (hu : ∀ w, IsUnit (A w)) (h₀ : ∀ u, A (u, 0) = 1)

/-- The inverse at a stage is the map of that stage. -/
theorem invFun_linearMove (s : ExtSimplex l) (t : ℝ) :
    (linearMove A hA hu h₀).invFun s t = timesEuclid (A (s.1, t)) :=
  funext fun v ↦ by
    ext (i | i)
    · exact i.elim0
    · rfl

section Labels

variable {k n : ℕ} {A : (Fin (l + 1) → ℝ) × ℝ → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  (hA : ContDiff ℝ ∞ A) (hu : ∀ w, IsUnit (A w)) (h₀ : ∀ u, A (u, 0) = 1)

/-- **The maps along which labels follow** are the stages run back. -/
theorem linearMove_backMaps (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))
    (τ : I) :
    (linearMove A hA hu h₀).backMaps s v τ = timesEuclid (A (s.1, 1 - (τ : ℝ))) := by
  show fderiv ℝ ((linearMove A hA hu h₀).invFun s (1 - τ)) _ = _
  rw [invFun_linearMove, ContinuousLinearMap.fderiv]

/-- **A class of scale invariant data is kept** by a linear map which keeps the last time, with
the marks carried. -/
theorem good_classCondition_linearPointTime {Q : CobordismGeneral.CriticalData (n + 1) → Prop}
    {hQ : IsScaleInvariant Q} {B : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hB : IsUnit B)
    (hlast : ∀ y, B y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (U : Set (Canon.Bordism.Ambient (k + (n + 1)))) (e : Canon.Bordism.Ambient (k + (n + 1)))
    (v : Mark k n) (h : (classCondition k Q hQ).Good U e v) :
    (classCondition k Q hQ).Good (linearPointTime (LinearMap.toMatrix' B.toLinearMap) 0 '' U)
      (linearPointTime (LinearMap.toMatrix' B.toLinearMap) 0 e)
      ((markTwistAction k n).act (timesEuclid B) v) := by
  have hM : IsUnit (LinearMap.toMatrix' B.toLinearMap) := by
    refine (Matrix.mulVec_injective_iff_isUnit).1 fun x y hxy ↦ ?_
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact (ContinuousLinearMap.isUnit_iff_bijective.1 hB).1 hxy
  show HasFrameData Q _ _ (v.pushMatrix (timesMatrix (timesEuclid B)))
  rw [timesMatrix_timesEuclid]
  refine HasFrameData.linear hQ hM (fun z ↦ ?_) h
  set x := (LinearMap.toMatrix' B.toLinearMap)⁻¹ *ᵥ z with hx
  conv_rhs => rw [show z = B x by
    rw [hx, ← B.coe_coe, ← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM), Matrix.one_mulVec]]
  exact (hlast x).symm

end Labels

end TangleGeneral.Higher
