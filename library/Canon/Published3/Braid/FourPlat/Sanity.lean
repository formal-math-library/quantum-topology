import Canon.Braid.Plat.Sanity
import Canon.Diagram.RationalTangle
import Canon.Published3.Braid.FourPlat
import Mathlib.Data.Matrix.Mul

/-!
# Tests for the braid words of 4-plats
-/

namespace Published3.FourPlatTests

open Braid Diagram

/-- The coefficients `2, 3, -1` have the word `σ_2² σ_1⁻³ σ_2⁻¹`. -/
theorem fourPlatWord_value : fourPlatWord [2, 3, -1] =
    [(1, true), (1, true), (0, false), (0, false), (0, false), (1, false)] := by
  decide

/-- The 4-plats with the coefficients `1`, `2`, `3` and `-3` are the unknot, the Hopf link and the
two trefoils, that of `1, 1, 2` is the figure-eight knot, and that of `2, 1, 2` is a Whitehead link.
-/
theorem platClosure_fourPlatWord :
    (platClosure 2 (fourPlatWord [1])).Iso Example.kink ∧
      (platClosure 2 (fourPlatWord [2])).Iso Example.hopf ∧
      (platClosure 2 (fourPlatWord [3])).Iso Example.trefoilRight ∧
      (platClosure 2 (fourPlatWord [-3])).Iso Example.trefoilLeft ∧
      (platClosure 2 (fourPlatWord [1, 1, 2])).Iso Example.figureEight ∧
      (platClosure 2 (fourPlatWord [2, 1, 2])).Iso Example.whitehead.mirror :=
  have h := PlatSanity.platClosure_iso
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, PlatSanity.platClosure_whitehead.2.1⟩

/-- The matrices of the letters under a homomorphism of the braid group to `SL(2, ℤ)`. -/
def letterMatrix (x : Fin 3 × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if x.1 = 1 then !![1, 0; if x.2 then 1 else -1, 1] else !![1, if x.2 then -1 else 1; 0, 1]

theorem lower_pow (c : ℤ) (n : ℕ) : (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n =
    !![1, 0; n * c, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    simp [add_mul]

theorem upper_pow (c : ℤ) (n : ℕ) : (!![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n =
    !![1, n * c; 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    simp [add_mul, add_comm]

theorem prod_band_middle (a : ℤ) :
    ((List.replicate a.natAbs ((1 : Fin 3), decide (0 ≤ a))).map letterMatrix).prod =
      !![1, 0; a, 1] := by
  have h : (a.natAbs : ℤ) * (if 0 ≤ a then 1 else -1) = a := by split_ifs <;> omega
  rw [List.map_replicate, List.prod_replicate]
  simp only [letterMatrix, if_true, decide_eq_true_eq, lower_pow, h]

theorem prod_band_first (a : ℤ) :
    ((List.replicate a.natAbs ((0 : Fin 3), decide (a ≤ 0))).map letterMatrix).prod =
      !![1, a; 0, 1] := by
  have h : (a.natAbs : ℤ) * (if a ≤ 0 then -1 else 1) = a := by split_ifs <;> omega
  rw [List.map_replicate, List.prod_replicate]
  simp only [letterMatrix, zero_ne_one, if_false, decide_eq_true_eq, upper_pow, h]

/-- The coefficients are the entries of the continued fraction
`a_1 + 1 / (a_2 + 1 / (⋯ + 1 / a_m))`: for odd `m` its denominator and numerator are the entries of
the first column of the matrix of the braid. -/
theorem letterMatrix_fourPlatWord : ∀ a : List ℤ, a.length % 2 = 1 →
    ((fourPlatWord a).map letterMatrix).prod.mulVec ![1, 0] = ![(fraction a).2, (fraction a).1]
  | [], h => by simp at h
  | [a], _ => by
    rw [fourPlatWord, prod_band_middle]
    ext i
    fin_cases i <;> simp [fraction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | a :: b :: l, h => by
    have ih := letterMatrix_fourPlatWord l (by simp only [List.length_cons] at h; omega)
    rw [fourPlatWord, List.map_append, List.map_append, List.prod_append, List.prod_append,
      prod_band_middle, prod_band_first, ← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fraction, Matrix.of_apply,
        Matrix.cons_val] <;>
      ring

end Published3.FourPlatTests
