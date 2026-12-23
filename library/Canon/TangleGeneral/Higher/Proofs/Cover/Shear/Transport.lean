import Canon.TangleGeneral.Higher.Proofs.Birth.MovedData

/-!
# Data of marks under changes which keep the last time

A diffeomorphism of the times which keeps the last time carries the charts at a point to those at
the moved point, keeping the Hessian and the cubic term of the height.  So a condition on the data
of all orthonormal frames holds for the mark carried by the differential at the moved point exactly
when it holds at the point with the labels read in the carried frames.

## Main results

* `TangleGeneral.Higher.Mark.pushMatrix_inv`: carrying back gives back the mark.
* `TangleGeneral.Higher.fderiv_inverse_eq`: the differential of the inverse.
* `TangleGeneral.Higher.hasDataAt_changeTimes`: the data of one frame are carried.
* `TangleGeneral.Higher.forall_hasDataAt_changeTimes_iff`: conditions at moved points.
-/

open Set Filter Canon.Bordism CobordismGeneral HigherBord
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- Carrying back gives back the mark. -/
theorem Mark.pushMatrix_inv (hM : IsUnit M) (w : Mark k n) :
    (w.pushMatrix M).pushMatrix M⁻¹ = w := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · simp [Mark.pushMatrix, hM, Matrix.isUnit_nonsing_inv_iff, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd]
  · simp only [Mark.pushMatrix, InnerProduct.pushMatrix, Matrix.isUnit_nonsing_inv_iff, hM, dif_pos,
      Matrix.nonsing_inv_nonsing_inv _ hd]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hd, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd]
    simp

variable {Θ U : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ}

/-- The inverse has the inverse differential. -/
theorem fderiv_inverse_eq (hΘ : ContDiff ℝ ∞ Θ) (hU : ContDiff ℝ ∞ U) (hUΘ : ∀ y, U (Θ y) = y)
    (hM : IsUnit M) {y : Fin (k + (n + 1)) → ℝ} (hD : ∀ u, fderiv ℝ Θ y u = M *ᵥ u)
    (u : Fin (k + (n + 1)) → ℝ) : fderiv ℝ U (Θ y) u = M⁻¹ *ᵥ u := by
  have h := ((hU.differentiable (by simp) (Θ y)).hasFDerivAt.comp y
    (hΘ.differentiable (by simp) y).hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq (Eventually.of_forall hUΘ))
  have h' := DFunLike.congr_fun h (M⁻¹ *ᵥ u)
  rwa [ContinuousLinearMap.comp_apply, hD, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM), Matrix.one_mulVec] at h'

variable {L : Type} {Q Q' : CriticalData (n + 1) L → Prop}
  {A : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}

/-- **The data of a frame are carried** by a change undone by a smooth map which keeps the last
time, to any data with the same Hessian, cubic term and label. -/
theorem hasDataAt_changeTimes (hU : ContDiff ℝ ∞ U) (hUΘ : ∀ y, U (Θ y) = y)
    (hlast : ∀ y, U y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (hDU : ∀ u, fderiv ℝ U (Θ e.2) u = M⁻¹ *ᵥ u)
    (hQ : ∀ J J', J'.hessian = J.hessian → J'.cubic = J.cubic → J'.label = J.label → Q J → Q' J')
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {a : L}
    (hd : HasDataAt Q (prependTimesEquiv k (n + 1) '' A) (prependTimesEquiv k (n + 1) e)
      (fun i ↦ linearPointSpace M⁻¹ 0 (f i), a)) :
    HasDataAt Q' (prependTimesEquiv k (n + 1) '' (changeTimes Θ '' A))
      (prependTimesEquiv k (n + 1) (changeTimes Θ e)) (f, a) := by
  intro c hc hcrit
  have hx : coordVector (k := k) (prependTimesEquiv k (n + 1) (changeTimes Θ e)) = Θ e.2 := by
    simp [coordVector, changeTimes]
  have hc' := isFrameChart_changeSpace hU (M := M⁻¹) hc (fun u ↦ by rw [hx]; exact hDU u)
  have hback : ∀ p, changeTimes U (changeTimes Θ p) = p := fun p ↦ by simp [changeTimes, hUΘ]
  have himg : changeSpace U '' (prependTimesEquiv k (n + 1) '' (changeTimes Θ '' A)) =
      prependTimesEquiv k (n + 1) '' A := by
    simp only [image_image, changeSpace_prependTimesEquiv, hback]
  rw [himg, changeSpace_prependTimesEquiv, hback] at hc'
  have heq : ∀ ξ, (changeSpace U (c ξ)).2 (Fin.last n) = (c ξ).2 (Fin.last n) := fun ξ ↦ by
    show U (coordVector (c ξ)) (Fin.natAdd k (Fin.last n)) = _
    rw [hlast, coordVector_eq_append, Fin.append_right]
  have hfd : ∀ ξ, fderiv ℝ (fun η ↦ (changeSpace U (c η)).2 (Fin.last n)) ξ =
      fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ := fun ξ ↦ by simp only [heq]
  refine hQ (criticalData (fun ξ ↦ changeSpace U (c ξ)) a) _ ?_ ?_ rfl
    (hd _ hc' (by rw [hfd, hcrit]))
  · funext u v
    simp only [criticalData, hfd]
  · funext u
    simp only [criticalData, heq]

/-- Changes of the points of space by inverse matrices undo each other on vectors of space. -/
theorem linearPointSpace_linearPointSpace {N N' : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (h : N * N' = 1) {v : Canon.Bordism.Ambient (n + 1)} (hv : ∀ j, k ≤ j → v.1 j = 0) :
    linearPointSpace N 0 (linearPointSpace N' 0 v) = v := by
  have hc : coordVector (k := k) (linearPointSpace N 0 (linearPointSpace N' 0 v)) =
      coordVector v := by
    simp [coordVector_linearPointSpace, Matrix.mulVec_mulVec, h]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun a ↦ ?_)
  · by_cases hj : j < k
    · have := congrFun hc (Fin.castAdd (n + 1) ⟨j, hj⟩)
      simpa only [coordVector_eq_append, Fin.append_left] using this
    · simp [linearPointSpace, hj, hv j (not_lt.1 hj)]
  · have := congrFun hc (Fin.natAdd k a)
    simpa only [coordVector_eq_append, Fin.append_right] using this

/-- **A condition on all orthonormal frames at a moved point**, for the mark carried by the
differential, is the condition at the point with the labels of the carried frames. -/
theorem forall_hasDataAt_changeTimes_iff (hΘ : ContDiff ℝ ∞ Θ) (hU : ContDiff ℝ ∞ U)
    (hUΘ : ∀ y, U (Θ y) = y) (hΘU : ∀ y, Θ (U y) = y)
    (hlast : ∀ y, Θ y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (hM : IsUnit M) (hD : ∀ u, fderiv ℝ Θ e.2 u = M *ᵥ u)
    (hQ : ∀ J J', J'.hessian = J.hessian → J'.cubic = J.cubic → J'.label = J.label → Q J → Q J')
    (w : Mark k n) (l : (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) → L) :
    (∀ f, IsOrthoFrame (w.pushMatrix M).2.1 f → HasDataAt Q
        (prependTimesEquiv k (n + 1) '' (changeTimes Θ '' A))
        (prependTimesEquiv k (n + 1) (changeTimes Θ e)) (f, l f)) ↔
      ∀ f, IsOrthoFrame w.2.1 f → HasDataAt Q (prependTimesEquiv k (n + 1) '' A)
        (prependTimesEquiv k (n + 1) e) (f, l fun i ↦ linearPointSpace M 0 (f i)) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hMi : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv _ hd
  have hDU := fderiv_inverse_eq hΘ hU hUΘ hM hD
  have hlast' : ∀ y, U y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)) := fun y ↦ by
    conv_rhs => rw [← hΘU y, hlast]
  constructor
  · intro h f hf
    have hw : (w.pushMatrix M).pushMatrix M⁻¹ = w := Mark.pushMatrix_inv hM w
    obtain ⟨hf', -⟩ := isOrthoFrame_of_pushMatrix (Matrix.isUnit_nonsing_inv_iff.2 hM)
      (w := w.pushMatrix M) (f := f) (by rwa [hw])
    rw [hMi] at hf'
    have h' := hasDataAt_changeTimes (Θ := U) (U := Θ) (M := M⁻¹) (Q' := Q)
      (A := changeTimes Θ '' A) (e := changeTimes Θ e) (f := f) hΘ hΘU hlast
      (fun u ↦ by rw [show U (changeTimes Θ e).2 = e.2 from hUΘ _, hMi]; exact hD u) hQ
      (a := l fun i ↦ linearPointSpace M 0 (f i)) (by rw [hMi]; exact h _ hf')
    have hback : ∀ p, changeTimes U (changeTimes Θ p) = p := fun p ↦ by simp [changeTimes, hUΘ]
    have himg : changeTimes U '' (changeTimes Θ '' A) = A := by simp [image_image, hback]
    rwa [hback, himg] at h'
  · intro h f hf
    obtain ⟨hf', -⟩ := isOrthoFrame_of_pushMatrix hM hf
    refine hasDataAt_changeTimes hU hUΘ hlast' hDU hQ ?_
    have h' := h _ hf'
    rwa [funext fun i ↦ linearPointSpace_linearPointSpace (Matrix.mul_nonsing_inv _ hd)
      (hf.eq_zero i)] at h'

end TangleGeneral.Higher
