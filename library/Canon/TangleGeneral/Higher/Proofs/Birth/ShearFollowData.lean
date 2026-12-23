import Canon.TangleGeneral.Higher.Proofs.Birth.ContractData
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks
import Canon.TangleGeneral.Higher.Proofs.ShearFollow
import Canon.TangleGeneral.Higher.Proofs.TurnLoops

/-!
# The data of marks following the shear along an axis

Two sheets with the same horizontal velocities at points of their axes, whose vertical velocities
are multiples of the velocity of the coordinate left free, differ there by the shear between their
planes: it takes the one velocity to the other and keeps all coordinates but the last time.  So a
mark following this shear reads the second velocity as the mark reads the first, and the data with
corresponding second derivatives are in the class of births together.

## Main results

* `TangleGeneral.Higher.timesMatrix_shearPath_mulVec`: the shear takes velocity to velocity.
* `TangleGeneral.Higher.HasAxisValueAt.of_pushed`: the data of the following mark.
-/

open Set Matrix Function Canon.Bordism HigherBord CobordismGeneral CobordismGeneral.Generation
open TangleGeneral.Continuous (Plane)
open scoped ContDiff InnerProductSpace Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The shear between the planes takes the one velocity to the other** and keeps all coordinates
but the last. -/
theorem timesMatrix_shearPath_mulVec {P Q : Plane k (n + 1)}
    {A A' : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hP : P.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A).toLinearMap)
    (hQ : Q.toSubmoduleᗮ = LinearMap.range ((euclidVectorL (k + (n + 1))).comp A').toLinearMap)
    (hA : Injective ((horizontal k n).comp A)) (hA' : Injective ((horizontal k n).comp A'))
    {r : Fin (k + n)} (hr : ∃ u, A u r.castSucc ≠ 0)
    (hhor : ∀ u, horizontal k n (A' u) = horizontal k n (A u)) {a b : ℝ}
    (ha : ∀ u, A u (Fin.last (k + n)) = a * A u r.castSucc)
    (hb : ∀ u, A' u (Fin.last (k + n)) = b * A' u r.castSucc) :
    (∀ u, timesMatrix (shearPath (verticalVector k n) (horizontalVector r) P Q 0) *ᵥ A u =
        A' u) ∧
      ∀ z i, i ≠ Fin.last (k + n) →
        (timesMatrix (shearPath (verticalVector k n) (horizontalVector r) P Q 0) *ᵥ z) i = z i := by
  have hs : IsShearable (verticalVector k n) (horizontalVector r) P Q := by
    refine isShearable_of_velocity hP hQ hA hA' hr ?_ fun v _ ↦ ⟨v, hhor v⟩
    obtain ⟨u, hu⟩ := hr
    refine ⟨u, ?_⟩
    have h := congrFun (hhor u) r
    simp only [horizontal, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply] at h
    rwa [h]
  let E := euclidVectorL (k + (n + 1))
  have hrange : ∀ {R : Plane k (n + 1)} {B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)},
      R.toSubmoduleᗮ = LinearMap.range (E.comp B).toLinearMap →
      ∀ y, (1 - R.1) y = y ↔ ∃ u, (E.comp B).toLinearMap u = y := fun hR y ↦ by
    rw [← LinearMap.mem_range, ← hR, mem_orthogonal_toSubmodule_iff]
    simp
  have hE : ∀ (x : Fin (k + (n + 1)) → ℝ) (i : Fin (k + (n + 1))), E x (Sum.inr i) = x i :=
    fun x i ↦ by simp [E, euclidVectorL]
  have hlast : ∀ x, ⟪verticalVector k n, E x⟫_ℝ = x (Fin.last (k + n)) := fun x ↦ by
    rw [real_inner_comm, inner_verticalVector, hE]
  have hfree : ∀ x, ⟪horizontalVector r, E x⟫_ℝ = x r.castSucc := fun x ↦ by
    rw [inner_horizontalVector, hE]
  have hover : ∀ u, E (A u) - ⟪verticalVector k n, E (A u)⟫_ℝ • verticalVector k n =
      E (A' u) - ⟪verticalVector k n, E (A' u)⟫_ℝ • verticalVector k n := fun u ↦ by
    rw [hlast, hlast]
    refine PiLp.ext fun q ↦ ?_
    rcases q with i | i
    · exact i.elim0
    · induction i using Fin.lastCases with
      | last => simp [hE, verticalVector, lastUnit, euclidVectorL]
      | cast i =>
        have h := congrFun (hhor u) i
        simp only [horizontal, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply] at h
        simp [hE, verticalVector, lastUnit, euclidVectorL, Fin.castSucc_ne_last, h]
  have hef := inner_verticalVector_horizontalVector (k := k) (n := n) r
  have hha : ∀ u, ⟪verticalVector k n, (E.comp A).toLinearMap u⟫_ℝ =
      a * ⟪horizontalVector r, (E.comp A).toLinearMap u⟫_ℝ := fun u ↦
    (hlast _).trans ((ha u).trans (congrArg (a * ·) (hfree _).symm))
  have hhb : ∀ u, ⟪verticalVector k n, (E.comp A').toLinearMap u⟫_ℝ =
      b * ⟪horizontalVector r, (E.comp A').toLinearMap u⟫_ℝ := fun u ↦
    (hlast _).trans ((hb u).trans (congrArg (b * ·) (hfree _).symm))
  have h₀ : shearPath (verticalVector k n) (horizontalVector r) P Q 0 =
      graphShear (verticalVector k n) (horizontalVector r) (1 - P.1) (1 - Q.1) 1 := by
    show graphShear _ _ _ _ (1 - ((0 : unitInterval) : ℝ)) = _
    simp
  refine ⟨fun u ↦ funext fun i ↦ ?_, fun z i hi ↦ ?_⟩
  · have h := TangleGeneral.graphShear_apply_of_proportional norm_verticalVector hef
      P.2.1.one_sub Q.2.1.one_sub (inner_sub_ne_one norm_verticalVector hs.apply_source)
      (inner_sub_ne_one norm_verticalVector hs.apply_target) (inner_sub_ne_zero hs.axis_source)
      (inner_sub_ne_zero hs.axis_target) (hrange hP) (hrange hQ) hover hha hhb u
    have h' := congrArg (fun y : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) ↦ y (Sum.inr i)) h
    rw [← h₀] at h'
    simp only [apply_eq_timesMatrix_mulVec, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, hE] at h'
    exact h'
  · obtain ⟨c, hc⟩ := TangleGeneral.exists_graphShear_apply_eq_add_smul norm_verticalVector hef
      P.2.1.one_sub Q.2.1.one_sub (inner_sub_ne_zero hs.axis_source)
      (inner_sub_ne_zero hs.axis_target) (hrange hP) (hrange hQ) hover hha hhb (E z)
    have h' := congrArg (fun y : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) ↦ y (Sum.inr i)) hc
    rw [← h₀] at h'
    simp only [apply_eq_timesMatrix_mulVec, PiLp.add_apply, PiLp.smul_apply, hE] at h'
    simpa [verticalVector, E, euclidVectorL, lastUnit, hi] using h'

variable {ι : Type*} {j : ℕ} {p : Fin (n + 1)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {μ : Mark k n}
  {V V' : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f f' : Coord (n + 1) → ℝ}
  {X X' c c' : ℝ}

/-- **The data of a mark following a change of the last coordinate**: with Hessians which agree
up to a positive factor and third derivatives along the axes of one sign they are in the class of
births. -/
theorem HasAxisValueAt.of_pushed (h : HasAxisValueAt p (IsPairClass g j) μ V f X c)
    {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hD : IsUnit D)
    (hkeep : ∀ z i, i ≠ Fin.last (k + n) → (D *ᵥ z) i = z i) (hV : ∀ u, V' u = D *ᵥ V u)
    {m : ℝ} (hm : 0 < m)
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ f') (Pi.single p X') u v +
        (c' - deriv (deriv (axisRestriction f' p)) X') * (u p * v p) =
      m * (fderiv ℝ (fderiv ℝ f) (Pi.single p X) u v +
        (c - deriv (deriv (axisRestriction f p)) X) * (u p * v p)))
    (h₃ : ∀ b : ℝ, 0 < b * iteratedDeriv 3 (axisRestriction f p) X →
      0 < b * iteratedDeriv 3 (axisRestriction f' p) X') :
    HasAxisValueAt p (IsPairClass g j) (μ.pushMatrix D) V' f' X' c' := by
  intro N hN
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hD
  have hback : ∀ z, D⁻¹ *ᵥ (D *ᵥ z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hdet, Matrix.one_mulVec]
  have hcv : ∀ i, coordVector (k := k) (velocityFrame V' N i) =
      D *ᵥ coordVector (k := k) (velocityFrame V N i) := fun i ↦ by
    rw [coordVector_velocityFrame, coordVector_velocityFrame, hV]
  have hort : IsOrthoFrame μ.2.1 (velocityFrame V N) := by
    refine ⟨fun i r hr ↦ by simp [velocityFrame, prependTimesEquiv_fst, not_lt.2 hr], fun i r ↦ ?_⟩
    have e := hN.weightedDot_eq i r
    rwa [hcv, hcv, Mark.pushMatrix, weightedDot_pushMatrix hD, hback, hback] at e
  have hlabel : slopeLabels (μ.pushMatrix D) (velocityFrame V' N) =
      slopeLabels μ (velocityFrame V N) := by
    refine Prod.ext (funext fun r ↦ funext fun i ↦ ?_) (funext fun i ↦ funext fun r ↦ ?_)
    · simp only [slopeLabels, readLabels, Mark.pushMatrix, if_pos hD, hcv]
      rw [← Matrix.dotProduct_mulVec, hback]
    · simp only [slopeLabels, normalFrame, horizontal, ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.proj_apply, hcv, Mark.pushMatrix]
      rw [hkeep _ _ (Fin.castSucc_lt_last r).ne]
  set J₀ := ofJet (axisJet f p X (velocityTimes V) N (slopeLabels μ (velocityFrame V N)) c)
    with hJ₀
  refine IsPairClass.congr_sign
    (J := { J₀ with
      hessian := fun u v ↦ m * J₀.hessian u v
      cubic := fun u ↦ m * J₀.cubic u }) (fun u v ↦ ?_) hlabel (fun v b _ hb ↦ ?_)
    ((h N hort).of_smul hm (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl)
  · simp only [hJ₀, ofJet, axisJet_hessian]
    exact hH _ _
  · simp only [hJ₀, ofJet, axisJet_cubic] at hb ⊢
    rw [← mul_assoc, mul_comm b, mul_assoc] at hb
    have hb' := h₃ (b * frameMap N v p ^ 3)
      (by linarith [pos_of_mul_pos_right hb hm.le,
        show b * (iteratedDeriv 3 (axisRestriction f p) X * frameMap N v p ^ 3) =
          b * frameMap N v p ^ 3 * iteratedDeriv 3 (axisRestriction f p) X by ring])
    linarith [show b * (iteratedDeriv 3 (axisRestriction f' p) X' * frameMap N v p ^ 3) =
      b * frameMap N v p ^ 3 * iteratedDeriv 3 (axisRestriction f' p) X' by ring]

end TangleGeneral.Higher
