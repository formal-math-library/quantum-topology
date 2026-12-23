import Canon.Lemmas.Soergel.TwistedRing
import Canon.Soergel.CompleteHomogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Tests for complete homogeneous polynomials in two elements

The first values, the value on the diagonal, the divided-difference identity and the comparison
with Mathlib's complete homogeneous symmetric polynomials in two variables.
-/

namespace Soergel.CompleteHomogeneousSanity

open Soergel MvPolynomial

/-- The polynomial with index `0` vanishes and the one with index `1` is `1`. -/
theorem hTwo_zero_one {A : Type*} [Ring A] (x y : A) : hTwo 0 x y = 0 ∧ hTwo 1 x y = 1 :=
  ⟨hTwo_zero x y, hTwo_one x y⟩

/-- The polynomial with index `3` is the complete one of degree `2`, with all three terms. -/
theorem hTwo_three {A : Type*} [Ring A] (x y : A) :
    hTwo 3 x y = y ^ 2 + x * y + x ^ 2 := by
  simp [hTwo, Finset.sum_range_succ]

/-- Numerical values: degree `3` at `(2, 1)` and degree `4` at `(1, 1)`. -/
theorem hTwo_values : hTwo 4 (2 : ℤ) 1 = 15 ∧ hTwo 5 (1 : ℤ) 1 = 5 := by
  decide

/-- It is the divided difference of `x ^ k`. -/
theorem hTwo_divided_difference {R : Type*} [CommRing R] (k : ℕ) (x y : R) :
    hTwo k x y * (x - y) = x ^ k - y ^ k :=
  hTwo_mul_sub (Commute.all x y) k

/-- On the diagonal it is the derivative `k x ^ (k - 1)`. -/
theorem hTwo_diagonal (k : ℕ) (x : ℤ) : hTwo k x x = k * x ^ (k - 1) :=
  hTwo_self k x

/-- The index is one more than the degree: `hTwo (k + 1)` at the two variables is Mathlib's
complete homogeneous symmetric polynomial of degree `k` in two variables. -/
theorem hTwo_eq_hsymm (R : Type*) [CommRing R] (k : ℕ) :
    hTwo (k + 1) (X 0 : MvPolynomial (Fin 2) R) (X 1) = hsymm (Fin 2) R k := by
  rw [hTwo, hsymm]
  refine Finset.sum_bij
    (fun p hp => (⟨Multiset.replicate p (0 : Fin 2) + Multiset.replicate (k - p) 1, by
      have := Finset.mem_range.mp hp
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega⟩ : Sym (Fin 2) k))
    (fun _ _ => Finset.mem_univ _) (fun p _ q _ h => ?_) (fun s _ => ?_) (fun p _ => ?_)
  · simpa [Multiset.count_replicate] using congrArg (fun t : Sym (Fin 2) k => t.1.count 0) h
  · have hk := s.2
    have hsum : s.1.count 0 + s.1.count 1 = k := by
      have h2 := Multiset.sum_count_eq_card (s := Finset.univ) (m := s.1)
        fun a _ => Finset.mem_univ a
      rw [Fin.sum_univ_two] at h2
      exact h2.trans hk
    refine ⟨s.1.count 0, Finset.mem_range.mpr (by omega), Subtype.ext (Multiset.ext.mpr ?_)⟩
    change ∀ a, Multiset.count a _ = Multiset.count a s.1
    intro a
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    fin_cases a <;> simp [-Sym.val_eq_coe]; omega
  · simp [Multiset.prod_replicate]

end Soergel.CompleteHomogeneousSanity
