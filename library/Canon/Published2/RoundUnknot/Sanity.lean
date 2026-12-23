/-
Tests for the round unknot.
-/
import Canon.Kontsevich.Integral.Sanity
import Canon.Published2.RoundUnknot

/-!
# Tests for the round unknot

The round unknot is isotopic to the circle of the horizontal plane, which is not in Morse position.
It is a Morse knot with two critical points of the height, and its Kontsevich integral is the unit;
the hump, an unknot with four critical points, has another one. All its points have distance one
from the origin, and it runs upwards at the point `(1, 0, 0)`.
-/

namespace Published2.RoundUnknotSanity

open scoped Manifold

/-- It is the round unknot with which the library computes the Kontsevich integral. -/
theorem roundUnknot_eq : roundUnknot = Kontsevich.roundUnknot :=
  rfl

/-- The round unknot is an unknot: it is isotopic to the unit circle of the horizontal plane. -/
theorem isUnknot_roundUnknot : roundUnknot.IsUnknot :=
  Kontsevich.IntegralSanity.unknot_isotopic_roundUnknot.symm

/-- It is in Morse position, which the circle of the horizontal plane is not. -/
theorem isMorse_roundUnknot : roundUnknot.IsMorse ∧ ¬ Knot.unknot.IsMorse :=
  ⟨Kontsevich.IntegralSanity.isMorse_roundUnknot, Knot.not_isMorse_unknot⟩

/-- The height has two critical points on it, a maximum and a minimum. -/
theorem numCritical_roundUnknot : Kontsevich.numCritical roundUnknot 0 = 2 :=
  Kontsevich.IntegralSanity.numCritical_roundUnknot

/-- Its Kontsevich integral is the unit of the algebra of chord diagrams. -/
theorem integral_roundUnknot : Kontsevich.integral roundUnknot = 1 :=
  Kontsevich.IntegralSanity.integral_roundUnknot

/-- The points of the round unknot are the points of length one in the plane `y = 0`. -/
theorem carrier_roundUnknot : roundUnknot.carrier = {p | ‖p‖ = 1 ∧ p 1 = 0} := by
  ext p
  have hn : ‖p‖ = 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg p) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, t, rfl⟩
    refine ⟨hn.2 ?_, rfl⟩
    change Real.cos t ^ 2 + 0 ^ 2 + Real.sin t ^ 2 = 1
    linear_combination Real.cos_sq_add_sin_sq t
  · rintro ⟨h1, h2⟩
    have h3 : p 0 ^ 2 + p 2 ^ 2 = 1 := by
      have := hn.1 h1
      rw [h2] at this
      linear_combination this
    have h4 : ‖(⟨p 0, p 2⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      linear_combination h3
    have h5 : (⟨p 0, p 2⟩ : ℂ) ≠ 0 := fun h => by simp [h] at h4
    refine Set.mem_iUnion.2 ⟨0, Complex.arg ⟨p 0, p 2⟩, ?_⟩
    ext k
    fin_cases k
    · exact (Complex.cos_arg h5).trans (by rw [h4, div_one]; rfl)
    · exact h2.symm
    · exact (Complex.sin_arg _).trans (by rw [h4, div_one]; rfl)

/-- The round unknot starts at the point `(1, 0, 0)`, where it runs upwards. -/
theorem deriv_roundUnknot_zero :
    roundUnknot 0 0 = !₂[1, 0, 0] ∧ deriv (roundUnknot 0) 0 = !₂[0, 0, 1] := by
  constructor
  · change Kontsevich.roundCurve 0 = _
    rw [Kontsevich.roundCurve, Real.cos_zero, Real.sin_zero]
  · change deriv Kontsevich.roundCurve 0 = _
    rw [(Kontsevich.hasDerivAt_roundCurve 0).deriv, Real.cos_zero, Real.sin_zero, neg_zero]

end Published2.RoundUnknotSanity
