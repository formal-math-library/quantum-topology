/-
Tests of the weights of the corners of a coloured crossing.
-/
import Canon.BorderedKnot.KauffmanState.Sanity
import Canon.Published3.Alexander.ColouredCornerWeight
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the weights of the corners of a coloured crossing

* The weight is a monomial: its sign is given by the Maslov contribution of the corner and its
  exponents by the refined grading; for one colour the exponent is the Alexander contribution.
* The closure of `σ₁³` has the state sum `t - 1 + t⁻¹`.
* The closure of `σ₁²` with two colours has the state sum `x - x⁻¹`: its potential function is
  `1`.
* Two crossings of opposite signs, one above the other, cancel.
-/

namespace Published3

namespace ColouredCornerWeightSanity

open BorderedKnot

variable {R : Type*} [CommRing R]

/-- The weight of a corner of a positive crossing is the monomial of its refined grading, with
the sign of its Maslov contribution; at a negative crossing it is the inverse. -/
theorem eq_gradings (ε : ℤˣ) (u v : Rˣ) (S : Finset ℕ) (i : ℕ) (hi : i ∈ S) (hi' : i + 1 ∈ S)
    (q : Corner) :
    colouredCornerWeight ε u v q =
      ((-1) ^ q.maslov S i * (u ^ (-q.grading.1) * v ^ (-q.grading.2))) ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> cases q <;>
    simp [colouredCornerWeight, Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign,
      Corner.grading, hi, hi', div_eq_mul_inv, mul_comm]

/-- For one colour the exponent is four times the Alexander contribution. -/
theorem eq_alexander (u : Rˣ) (S : Finset ℕ) (i : ℕ) (hi : i ∈ S) (hi' : i + 1 ∈ S) (q : Corner)
    (n : ℤ) (hn : (n : ℚ) = 4 * q.alexander S i) :
    colouredCornerWeight 1 u u q = (-1) ^ q.maslov S i * u ^ n := by
  have : n = -q.grading.1 + -q.grading.2 := by
    have : (n : ℚ) = ((-q.grading.1 + -q.grading.2 : ℤ) : ℚ) := by
      rw [hn, Corner.alexander, if_pos hi, if_pos hi']
      push_cast
      ring
    exact_mod_cast this
  rw [eq_gradings 1 u u S i hi hi' q, this, zpow_add]
  simp

/-- The state sum of the closure of `σ₁³`, with `t = u⁴`: the Alexander polynomial of the
trefoil. -/
theorem trefoil (u : Rˣ) :
    ∑ᶠ q ∈ {q | KauffmanStateSanity.trefoil.IsKauffmanState q},
        ((q.map (colouredCornerWeight 1 u u)).prod : R) =
      (u : R) ^ 4 - 1 + ((u⁻¹ : Rˣ) : R) ^ 4 := by
  have h : {q | KauffmanStateSanity.trefoil.IsKauffmanState q} =
      ↑({[.east, .north, .north], [.south, .east, .north], [.south, .south, .east]} :
        Finset (List Corner)) := by
    ext q
    simp [KauffmanStateSanity.isKauffmanState_iff]
  rw [h, finsum_mem_coe_finset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [colouredCornerWeight]
  ring

/-- The state sum of the closure of `σ₁²` with the variables `u²` and `v²`, marked on the left
strand below both crossings.  The two states mark the region between the crossings and the one
to their right. -/
theorem hopf (u v : Rˣ) :
    (colouredCornerWeight 1 v u .south * colouredCornerWeight 1 u v .east : R) +
        colouredCornerWeight 1 v u .east * colouredCornerWeight 1 u v .north =
      (u : R) ^ 2 - ((u⁻¹ : Rˣ) : R) ^ 2 := by
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := v.mul_inv
  simp [colouredCornerWeight, div_eq_mul_inv]
  linear_combination ((u : R) ^ 2 - ((u⁻¹ : Rˣ) : R) ^ 2) * hv

/-- A positive crossing above a negative one, with the colours of the strands.  The region
between them is marked at one of the two.  The states that also mark the region on the same side
cancel; in the others the second corner lies above or below both crossings, and the weight is the
one of two strands without crossings. -/
theorem cancel (u v : Rˣ) :
    (colouredCornerWeight (-1) u v .east * colouredCornerWeight 1 v u .south : R) +
          colouredCornerWeight (-1) u v .north * colouredCornerWeight 1 v u .east = 0 ∧
      (colouredCornerWeight (-1) u v .west * colouredCornerWeight 1 v u .south : R) +
          colouredCornerWeight (-1) u v .north * colouredCornerWeight 1 v u .west = 0 ∧
      colouredCornerWeight (-1) u v .south * colouredCornerWeight 1 v u .south = 1 ∧
      colouredCornerWeight (-1) u v .north * colouredCornerWeight 1 v u .north = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [colouredCornerWeight, div_eq_mul_inv, mul_comm]
  · simp [colouredCornerWeight, div_eq_mul_inv, mul_comm]
  · simp [colouredCornerWeight, mul_comm v u]
  · simp [colouredCornerWeight, mul_comm v u]

end ColouredCornerWeightSanity

end Published3
