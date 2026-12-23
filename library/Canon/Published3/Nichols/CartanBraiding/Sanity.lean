/-
Tests for the braiding matrix of a Cartan datum.
-/
import Canon.Published3.Nichols.CartanBraiding
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.Tactic.NormNum

/-!
# The braiding matrix of a Cartan datum, tested

The braiding matrix is symmetric and of Cartan type, for the given Cartan matrix.  Its entries are
the scalars by which the torus elements `K_i` of the quantum group commute with the generators
`E_j`.  For `q = 2` the matrix is computed in the types `A₂`, `B₂` and `G₂`.
-/

namespace Published3.Nichols.CartanBraidingSanity

open QuantumGroup

section General

variable {k I : Type*} [CommRing k] (C : CartanDatum I) (q : kˣ)

/-- Value: the diagonal entries are `q ^ (2 d_i)`. -/
theorem cartanBraiding_self (i : I) : cartanBraiding C q i i = q ^ (2 * C.d i) := by
  rw [cartanBraiding, CartanDatum.pairing, C.cartan_diag, mul_comm, ← zpow_natCast]
  norm_cast

/-- Property: the braiding matrix is symmetric. -/
theorem cartanBraiding_comm (i j : I) : cartanBraiding C q i j = cartanBraiding C q j i :=
  congrArg (q ^ ·) (C.symm i j)

/-- Property: the braiding is of Cartan type with the Cartan matrix of the datum. -/
theorem cartanBraiding_mul_swap (i j : I) :
    cartanBraiding C q i j * cartanBraiding C q j i = cartanBraiding C q i i ^ C.cartan i j := by
  rw [cartanBraiding_comm C q j i, cartanBraiding_self, cartanBraiding, ← zpow_add,
    ← zpow_natCast, ← zpow_mul, CartanDatum.pairing]
  congr 1
  push_cast
  ring

end General

/-- Property: in the quantum group `K_i E_j = q_ij E_j K_i`. -/
theorem K_mul_E {k I : Type*} [Field k] (C : CartanDatum I) (q : kˣ) (i j : I) :
    Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) *
        Uq.E k q (RootDatum.rootLattice C) j =
      (cartanBraiding C q i j : k) • (Uq.E k q (RootDatum.rootLattice C) j *
        Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) := by
  have h := LatticeDatum.pairing_root (RootDatum.rootLattice C) i j
  have h' : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  rw [h'] at h
  rw [Uq.K_mul_E, h]
  rfl

/-- Example: in type `A₂` with `q = 2` the diagonal entries are `4` and the others `1/2`. -/
theorem typeA_two :
    ((cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero) 0 0 : ℚˣ) : ℚ) = 4 ∧
      ((cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero) 0 1 : ℚˣ) : ℚ) =
        1 / 2 := by
  have h0 : (CartanDatum.typeA 2).pairing 0 0 = 2 := by decide
  have h1 : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  rw [cartanBraiding, cartanBraiding, h0, h1]
  norm_num

/-- Example: in type `B₂` with `q = 2`, the first simple root short, the diagonal entries are `4`
and `16` and the others `1/4`. -/
theorem typeB_two :
    ((cartanBraiding CartanDatum.typeB2 (Units.mk0 (2 : ℚ) two_ne_zero) 0 0 : ℚˣ) : ℚ) = 4 ∧
      ((cartanBraiding CartanDatum.typeB2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 : ℚˣ) : ℚ) = 16 ∧
      ((cartanBraiding CartanDatum.typeB2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 : ℚˣ) : ℚ) =
        1 / 4 := by
  have h0 : CartanDatum.typeB2.pairing 0 0 = 2 := by decide
  have h1 : CartanDatum.typeB2.pairing 1 1 = 4 := by decide
  have h2 : CartanDatum.typeB2.pairing 1 0 = -2 := by decide
  rw [cartanBraiding, cartanBraiding, cartanBraiding, h0, h1, h2]
  norm_num

/-- Example: in type `G₂` with `q = 2`, the first simple root short, the diagonal entries are `4`
and `64` and the others `1/8`. -/
theorem typeG_two :
    ((cartanBraiding CartanDatum.typeG2 (Units.mk0 (2 : ℚ) two_ne_zero) 0 0 : ℚˣ) : ℚ) = 4 ∧
      ((cartanBraiding CartanDatum.typeG2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 : ℚˣ) : ℚ) = 64 ∧
      ((cartanBraiding CartanDatum.typeG2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 : ℚˣ) : ℚ) =
        1 / 8 := by
  have h0 : CartanDatum.typeG2.pairing 0 0 = 2 := by decide
  have h1 : CartanDatum.typeG2.pairing 1 1 = 6 := by decide
  have h2 : CartanDatum.typeG2.pairing 1 0 = -3 := by decide
  rw [cartanBraiding, cartanBraiding, cartanBraiding, h0, h1, h2]
  norm_num

end Published3.Nichols.CartanBraidingSanity
