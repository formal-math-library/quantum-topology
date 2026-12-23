/-
Tests for complexes of graded bimodules that are inverse to each other.
-/
import Canon.Lemmas.Links3.Soergel.ShiftedRing
import Canon.Lemmas.Soergel.Cartan.Inverse
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.Symmetrizer.Invertible
import Canon.Published3.Soergel.InverseComplexes

/-!
# Tests for `Published3.InverseComplexes`

* Rouquier's complexes of a simple reflection are inverse to each other.
* The shifts `R[1]` and `R[-1]` are inverse to each other, `R[1]` and `R` are not.
* The inverse is unique up to homotopy equivalence.
-/

namespace Published3.InverseComplexes.Sanity

open Soergel Soergel.BimoduleComplex

/-- Rouquier's complexes `F_s` and `F_s⁻¹` of a simple reflection are inverse to each other. -/
theorem areInverse_rouquier (k : Type) [Field k] [CharZero k] {n : ℕ}
    (C : QuantumGroup.CartanDatum (Fin n)) (i : Fin n) :
    AreInverse (cartanPositive k (C.rootRealization k) i)
      (cartanNegative k (C.rootRealization k) i) :=
  ⟨(cartanPositive_tensor_cartanNegative k C i).homotopyEquivalent,
    (cartanNegative_tensor_cartanPositive k C i).homotopyEquivalent⟩

variable {k : Type} [CommRing k] {n : ℕ} {M N N' : BimoduleComplex k n}

theorem areInverse_comm : AreInverse M N ↔ AreInverse N M :=
  and_comm

/-- A complex is invertible if and only if it has an inverse. -/
theorem isInvertible_iff : IsInvertible M ↔ ∃ N, AreInverse M N := by
  simp only [IsInvertible, AreInverse, htpyEquiv_iff_homotopyEquivalent, and_comm]

/-- The inverse is unique up to homotopy equivalence. -/
theorem homotopyEquivalent_of_areInverse (h : AreInverse M N) (h' : AreInverse M N') :
    N.HomotopyEquivalent N' := by
  simp only [AreInverse, ← htpyEquiv_iff_homotopyEquivalent] at h h' ⊢
  exact (HtpyEquiv.rightUnit N).symm.trans ((((HtpyEquiv.refl N).tensor h'.1.symm).trans
    (HtpyEquiv.assoc N M N').symm).trans
      ((h.2.tensor (HtpyEquiv.refl N')).trans (HtpyEquiv.leftUnit N')))

/-- The shifts of the ring by `1` and `-1` are inverse to each other. -/
theorem areInverse_shift :
    AreInverse ((regular ℚ 1).shift 0 1) ((regular ℚ 1).shift 0 (-1)) := by
  have h (a b : ℤ) (hab : b + a = 0) : HtpyEquiv
      (((regular ℚ 1).shift 0 a).tensor ((regular ℚ 1).shift 0 b)) (regular ℚ 1) :=
    (HtpyEquiv.shift_tensor_shift _ _ 0 a 0 b (add_zero 0) hab).trans
      ((HtpyEquiv.shift_zero _).trans (HtpyEquiv.leftUnit _))
  exact ⟨(h 1 (-1) (by norm_num)).homotopyEquivalent, (h (-1) 1 (by norm_num)).homotopyEquivalent⟩

/-- The shift of the ring by `1` and the ring are not inverse to each other. -/
theorem not_areInverse_shift_regular :
    ¬ AreInverse ((regular ℚ 1).shift 0 1) (regular ℚ 1) := by
  rintro ⟨h, -⟩
  rw [← htpyEquiv_iff_homotopyEquivalent] at h
  exact not_homotopyEquivalent_shift_regular one_ne_zero
    ((HtpyEquiv.rightUnit _).symm.trans h).homotopyEquivalent

end Published3.InverseComplexes.Sanity
