/-
Tests of the Rouquier complex of a single crossing.
-/
import Canon.Published3.Soergel.CrossingComplex
import Canon.Soergel.Rouquier.Sanity

/-!
# The Rouquier complex of a crossing, tested

The terms and the differentials of the two complexes, the cancellation of a crossing with its
inverse, the triply graded homology of a crossing on two strands, and the Rouquier complex of a
braid word as the product of the complexes of its letters.
-/

namespace Published3.CrossingComplexSanity

open Soergel TensorProduct

section

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The Rouquier complex of a braid word is built from the complexes of its letters. -/
theorem rouquierEH_cons (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    rouquierEH k n (x :: w) = (crossingComplex k n x).tensor (rouquierEH k n w) :=
  rfl

/-- The Rouquier complex of a word of one letter is, up to homotopy equivalence, the complex of the
letter. -/
theorem rouquierEH_singleton (x : Fin (n - 1) × Bool) :
    (rouquierEH k n [x]).HomotopyEquivalent (crossingComplex k n x) :=
  (BimoduleComplex.HtpyEquiv.rightUnit (crossingComplex k n x)).homotopyEquivalent

/-- The differential of the complex of a generator multiplies the two factors of `B_i`. -/
theorem d_generator (g h f : MvPolynomial (Fin n) k) :
    (crossingComplex k n (i, true)).d (g ⊗ₜ[invariants k n i] h, f) = (0, g * h) :=
  RouquierSanity.positiveEH_d_tmul i g h f

/-- The differential of the complex of the inverse of a generator sends `f` to the element
`f x_i ⊗ 1 - f ⊗ x_(i+1)` of `B_i`. -/
theorem d_inverse (f : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (crossingComplex k n (i, false)).d (f, t) =
      (0, (f * MvPolynomial.X (lo n i)) ⊗ₜ[invariants k n i] 1 -
        f ⊗ₜ[invariants k n i] MvPolynomial.X (hi n i)) := by
  have h : (f ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i =
      (f * MvPolynomial.X (lo n i)) ⊗ₜ[invariants k n i] 1 -
        f ⊗ₜ[invariants k n i] MvPolynomial.X (hi n i) := by
    rw [unitElement, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]
  exact (RouquierSanity.negativeEH_d_apply i f t).trans (congrArg (Prod.mk 0) h)

/-- The complex of a generator lies in homological degrees `0` and `1`. -/
theorem piece_generator_eq_bot (a b : ℤ) (hb : b < 0 ∨ 1 < b) :
    (crossingComplex k n (i, true)).piece a b = ⊥ :=
  RouquierSanity.positiveEH_piece_eq_bot i a b hb

/-- The complex of the inverse of a generator lies in homological degrees `-1` and `0`. -/
theorem piece_inverse_eq_bot (a b : ℤ) (hb : b < -1 ∨ 0 < b) :
    (crossingComplex k n (i, false)).piece a b = ⊥ :=
  RouquierSanity.negativeEH_piece_eq_bot i a b hb

/-- The complexes of a generator and of its inverse cancel up to homotopy. -/
theorem tensor_inverse :
    ((crossingComplex k n (i, true)).tensor (crossingComplex k n (i, false))).HomotopyEquivalent
      (regular k n) :=
  (htpyEquiv_positiveEH_tensor_negativeEH k n i).homotopyEquivalent

/-- The complexes of two neighbouring generators satisfy the braid relation up to homotopy. -/
theorem tensor_braid (j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    (((crossingComplex k n (i, true)).tensor (crossingComplex k n (j, true))).tensor
      (crossingComplex k n (i, true))).HomotopyEquivalent
      (((crossingComplex k n (j, true)).tensor (crossingComplex k n (i, true))).tensor
        (crossingComplex k n (j, true))) :=
  (htpyEquiv_positiveEH_tensor_braid k n i j hij).homotopyEquivalent

end

/-- The triply graded homology of the generator on two strands is that of the unknot, shifted by
`Q⁻¹ T`. -/
theorem finrank_HHH_generator (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (crossingComplex k 2 (0, true)) a j b) =
      if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0 := by
  rw [← (rouquierEH_singleton k 2 (0, true)).finrank_HHH_eq]
  exact Crossing.finrank_HHH_rouquierEH_crossing k a j b

/-- The triply graded homology of the inverse of the generator on two strands is that of the unknot,
shifted by `Q⁻³ A`. -/
theorem finrank_HHH_inverse (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (crossingComplex k 2 (0, false)) a j b) =
      if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0 := by
  rw [← (rouquierEH_singleton k 2 (0, false)).finrank_HHH_eq]
  exact Crossing.finrank_HHH_rouquierEH_inverse_crossing k a j b

/-- The complexes of a generator and of its inverse are not homotopy equivalent. -/
theorem not_homotopyEquivalent (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (crossingComplex k 2 (0, true)).HomotopyEquivalent (crossingComplex k 2 (0, false)) :=
  fun h => by
    have h0 := h.finrank_HHH_eq (-1) 1 0
    rw [finrank_HHH_generator, finrank_HHH_inverse] at h0
    simp at h0

end Published3.CrossingComplexSanity
