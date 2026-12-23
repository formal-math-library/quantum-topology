/-
The level of the plane on a shell from the decay on a ball.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreIntegral

/-!
# The level of the plane off a smaller ellipsoid

The boxes of a cover cannot follow a small ellipsoid: a box across its boundary is tested at its
worst point.  So the cover gives the level off an ellipsoid inside the image of a larger ball, and
on the shell between the smaller and the larger ball the decay of the potential gives the gap
below the value at the saddle.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneCertificate.shellTest`: the comparison.

## Main results

* `VolumeConjecture.ModularityAux.PlaneCertificate.plane_le_of_shell`: the gap off the smaller
  ellipsoid.
-/

noncomputable section

open Finset Matrix VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux.PlaneCertificate

variable {n : ℕ} {D : DilogData n}

/-- The decay `decay / 2 · |w|²` reaches the gap of the levels of the certificate off the ball
`|w|² ≤ radiusSq`. -/
def shellTest (C : PlaneCertificate n) (decay radiusSq : ℚ) : Bool :=
  decide (0 ≤ decay) &&
    decide (((C.saddleLevel : ℚ) - C.planeLevel) / 2 ^ 30 ≤ decay / 2 * radiusSq)

variable {C : PlaneCertificate n} {Q : PlaneProgram} {x₀ v x : Fin n → ℝ}

/-- **The gap off the smaller ball.** -/
theorem plane_le_of_shell (hC : C.valid D = true) (hQ : C.program D = Q)
    (hP : C.plane.Fits x₀ v) (hfar : C.farCheck Q = true)
    (hval : (C.saddleLevel : ℝ) / 2 ^ 30 ≤ (D.potential (complexPoint x₀ v)).re)
    {decay radiusSq : ℚ} (hshell : C.shellTest decay radiusSq = true)
    {B : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (hsub : C.core x₀ ⊆ planeEllipsoid x₀ B R)
    (hdecay : ∀ w, sqSum w ≤ R →
      (D.potential (complexPoint (x₀ + B *ᵥ w) (v + C.plane.slantMatrix *ᵥ (B *ᵥ w)))).re ≤
        (D.potential (complexPoint x₀ v)).re - (decay : ℝ) / 2 * sqSum w)
    (hx : x ∈ C.regionSet D) (hx' : x ∉ planeEllipsoid x₀ B radiusSq) :
    (D.potential (complexPoint x (v + C.plane.slantMatrix *ᵥ (x - x₀)))).re ≤
      (D.potential (complexPoint x₀ v)).re -
        (C.saddleLevel / 2 ^ 30 - C.planeLevel / 2 ^ 30) := by
  by_cases h : x ∈ C.core x₀
  swap
  · exact (far_le hC hQ hP hfar hx h).trans (by linarith)
  simp only [shellTest, Bool.and_eq_true, decide_eq_true_eq] at hshell
  obtain ⟨hd, hle⟩ := hshell
  obtain ⟨w, hwR, rfl⟩ := hsub h
  dsimp only at hx' ⊢
  have hr : (radiusSq : ℝ) ≤ sqSum w := by
    by_contra hlt
    exact hx' ⟨w, (not_le.1 hlt).le, rfl⟩
  have hle' := (Rat.cast_le (K := ℝ)).2 hle
  push_cast at hle'
  rw [sub_div] at hle'
  have := hdecay w hwR
  have hk : (decay : ℝ) / 2 * radiusSq ≤ (decay : ℝ) / 2 * sqSum w :=
    mul_le_mul_of_nonneg_left hr (div_nonneg (Rat.cast_nonneg.2 hd) two_pos.le)
  rw [add_sub_cancel_left]
  linarith

end VolumeConjecture.ModularityAux.PlaneCertificate

end
