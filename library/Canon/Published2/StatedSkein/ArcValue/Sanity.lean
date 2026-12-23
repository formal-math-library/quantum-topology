/-
Tests for the value of a trivial arc in the stated skein module.
-/
import Canon.Lemmas.Links2.Skein.TrivialArcValue
import Canon.Published2.StatedSkein.ArcValue
import Canon.Published2.StatedSkein.Pictures
import Canon.Skein.Stated.Basic

/-!
# Tests for the value of a trivial arc in the stated skein module

The value is compared with what it is a value of: a stated tangle of an arbitrary surface with a
trivial arc added is the value times the tangle without the arc, and in the bigon, whose stated
skein algebra is free, no other scalar has this property.  Then follow the four values, an example
with numbers, the value of the mirror image of a trivial arc, and the square of the matrix of the
values.  Last, the value is compared with the scalars under the same name in other presentations
of the stated skein algebra in the library.
-/

namespace Published2.StatedSkein.ArcValueSanity

open Skein
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- **A trivial arc can be removed.**  A stated tangle with a trivial arc is the value of the arc
times the tangle without it, for all states of the two ends. -/
theorem mk_isTrivialArcUnion (R : Type*) [CommRing R] (r : Rˣ) {μ ν : ℤˣ}
    {T T' : StatedSurfaceTangle I S} (h : IsTrivialArcUnion o μ ν T T') :
    StatedSkein.mk o R r T' = trivialArcValue r μ ν • StatedSkein.mk o R r T :=
  StatedSkein.mk_eq_arcCoeff_smul_of_isTrivialArcUnion R r h

end General

variable {R : Type*} [CommRing R] (r : Rˣ)

/-- **The value is determined by the arc.**  In the bigon, the trivial arc at the right edge is a
multiple of the empty tangle, and the coefficient is the value of the arc. -/
theorem mk_rightCapTangle_eq_smul_iff (σ : Bool → ℤˣ) (v : R) :
    StatedSkein.mk Bigon.orientation R r (Bigon.rightCapTangle σ) =
        v • (1 : StatedSkein Bigon.orientation R r) ↔
      v = trivialArcValue r (σ true) (σ false) := by
  rw [Bigon.mk_rightCapTangle, Bigon.smul_one_inj]
  exact eq_comm

/-- The four values, for `r = q^(1/2)`. -/
theorem trivialArcValue_values :
    trivialArcValue r 1 1 = (0 : R) ∧ trivialArcValue r (-1) (-1) = (0 : R) ∧
      trivialArcValue r 1 (-1) = ((r⁻¹ : Rˣ) : R) ∧
      trivialArcValue r (-1) 1 = -(((r⁻¹ : Rˣ) : R) ^ 5) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [← Units.val_pow_eq_pow_val]
  rfl

/-- For `q = 4` and `q^(1/2) = 2` the values are `1/2` and `-1/32`. -/
theorem trivialArcValue_two :
    trivialArcValue (Units.mk0 (2 : ℚ) two_ne_zero) 1 (-1) = 1 / 2 ∧
      trivialArcValue (Units.mk0 (2 : ℚ) two_ne_zero) (-1) 1 = -1 / 32 := by
  obtain ⟨-, -, h1, h2⟩ := trivialArcValue_values (Units.mk0 (2 : ℚ) two_ne_zero)
  rw [h1, h2]
  norm_num

/-- The mirror image of the standard trivial arc of the half-plane, in which the higher end comes
first in the direction of the boundary, has `-q³` times the value of the trivial arc. -/
theorem mk_mirrorTangle (μ ν : ℤˣ) :
    StatedSkein.mk halfPlaneOrientation R r (mirrorTangle μ ν) =
      (-((r : R) ^ 6) * trivialArcValue r μ ν) •
        StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  rw [StatedSkein.mk_mirrorTangle, returnValue_inv_eq_mul_arcCoeff, Units.val_pow_eq_pow_val]
  rfl

/-- The square of the matrix of the values is `-q⁻³` times the identity matrix: the inverse of the
matrix `C` is `-q³ C`. -/
theorem sum_trivialArcValue_mul (μ ρ : ℤˣ) :
    ∑ ν, (r : R) ^ 6 * (trivialArcValue r μ ν * trivialArcValue r ν ρ) =
      if μ = ρ then -1 else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := trivialArcValue_values r
  have e : (r : R) ^ 6 * ((r⁻¹ : Rˣ) : R) ^ 6 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ρ with rfl | rfl <;>
    simp only [h1, h2, h3, h4, mul_zero, zero_mul, add_zero, zero_add]
  · rw [if_pos trivial]
    linear_combination -e
  · rw [if_neg (by decide)]
  · rw [if_neg (by decide)]
  · rw [if_pos trivial]
    linear_combination -e

/-! ### Other presentations of the stated skein algebra -/

/-- The value is the scalar of the trivial arc relation of `Kauffman.StatedSkeinAlgebra`. -/
theorem cMatrix_eq (μ ν : ℤˣ) : Kauffman.cMatrix R r μ ν = trivialArcValue r μ ν := by
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl <;>
    rfl

end Published2.StatedSkein.ArcValueSanity
