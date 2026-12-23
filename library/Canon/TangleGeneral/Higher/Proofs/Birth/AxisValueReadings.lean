import Canon.TangleGeneral.Higher.Proofs.Birth.ContractData
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear

/-!
# Data at points of axes with the same readings

A mark on velocities which reads a change of the coordinates keeping that of the axis as a second
mark reads other velocities gives the data of the second, when the Hessians agree up to a positive
factor and the third derivatives along the axes have one sign: the class of the births sees
nothing else.

## Main results

* `TangleGeneral.Higher.HasAxisValueAt.of_readings`: **the data from the readings.**
-/

open Matrix Canon.Bordism CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian axisJet_cubic)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {j : ℕ} {p : Fin (n + 1)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {μ μ' : Mark k n}
  {V V' : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f f' : Coord (n + 1) → ℝ}
  {X X' c c' : ℝ}

/-- **The data from the readings**: with the weights, products, covectors and horizontal parts of
the velocities read through a change of coordinates which keeps that of the axis, Hessians which
agree up to a positive factor and third derivatives of one sign. -/
theorem HasAxisValueAt.of_readings (h : HasAxisValueAt p (IsPairClass g j) μ V f X c)
    (R : Coord (n + 1) →L[ℝ] Coord (n + 1)) (hRp : ∀ u, R u p = u p) (hwt : μ'.2.2 = μ.2.2)
    (hdot : ∀ u v, weightedDot μ'.2.1 (V' u) (V' v) = weightedDot μ.2.1 (V (R u)) (V (R v)))
    (hcov : ∀ a u, μ'.1 a ⬝ᵥ V' u = μ.1 a ⬝ᵥ V (R u))
    (hhor : ∀ u, horizontal k n (V' u) = horizontal k n (V (R u))) {m : ℝ} (hm : 0 < m)
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ f') (Pi.single p X') u v +
        (c' - deriv (deriv (axisRestriction f' p)) X') * (u p * v p) =
      m * (fderiv ℝ (fderiv ℝ f) (Pi.single p X) (R u) (R v) +
        (c - deriv (deriv (axisRestriction f p)) X) * (u p * v p)))
    (h₃ : ∀ b : ℝ, 0 < b * iteratedDeriv 3 (axisRestriction f p) X →
      0 < b * iteratedDeriv 3 (axisRestriction f' p) X') :
    HasAxisValueAt p (IsPairClass g j) μ' V' f' X' c' := by
  intro N hN
  set M := fun i ↦ R (N i) with hMdef
  have hmap : ∀ u, frameMap M u = R (frameMap N u) := fun u ↦ by
    simp [frameMap_apply, map_sum, M]
  have hort : IsOrthoFrame μ.2.1 (velocityFrame V M) := by
    refine ⟨fun i r hr ↦ by simp [velocityFrame, prependTimesEquiv_fst, not_lt.2 hr], fun i r ↦ ?_⟩
    rw [coordVector_velocityFrame, coordVector_velocityFrame, ← hdot]
    simpa only [coordVector_velocityFrame] using hN.weightedDot_eq i r
  have hlabel : slopeLabels μ' (velocityFrame V' N) = slopeLabels μ (velocityFrame V M) := by
    refine Prod.ext (funext fun a ↦ funext fun i ↦ ?_) (funext fun i ↦ funext fun r ↦ ?_)
    · simp only [slopeLabels, readLabels, coordVector_velocityFrame]
      exact hcov a (N i)
    · simp only [slopeLabels, normalFrame, horizontal, ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.proj_apply, coordVector_velocityFrame, hwt]
      exact congrArg (_ * ·) (congrFun (hhor (N i)) r)
  set J₀ := ofJet (axisJet f p X (velocityTimes V) M (slopeLabels μ (velocityFrame V M)) c)
    with hJ₀
  refine IsPairClass.congr_sign
    (J := { J₀ with
      hessian := fun u v ↦ m * J₀.hessian u v
      cubic := fun u ↦ m * J₀.cubic u }) (fun u v ↦ ?_) hlabel (fun v b _ hb ↦ ?_)
    ((h M hort).of_smul hm (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl)
  · simp only [hJ₀, ofJet, axisJet_hessian, hmap, hRp]
    exact hH _ _
  · simp only [hJ₀, ofJet, axisJet_cubic, hmap, hRp] at hb ⊢
    rw [← mul_assoc, mul_comm b, mul_assoc] at hb
    have hb' := h₃ (b * frameMap N v p ^ 3)
      (by linarith [pos_of_mul_pos_right hb hm.le,
        show b * (iteratedDeriv 3 (axisRestriction f p) X * frameMap N v p ^ 3) =
          b * frameMap N v p ^ 3 * iteratedDeriv 3 (axisRestriction f p) X by ring])
    linarith [show b * (iteratedDeriv 3 (axisRestriction f' p) X' * frameMap N v p ^ 3) =
      b * frameMap N v p ^ 3 * iteratedDeriv 3 (axisRestriction f' p) X' by ring]

end TangleGeneral.Higher

end
