/-
Tests for the coloured Burau matrix.
-/
import Canon.Burau.Basic
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Links3.Burau.Coloured
import Canon.Published3.Burau.Coloured
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the coloured Burau matrix

* The entries are the Fox derivatives of Artin's action on the free group, read through the colours;
  so the matrix depends only on the braid of the word.
* The matrix of a product: the second factor sees the colours permuted by the first. With fixed
  colours the matrices are not multiplicative.
* For equal colours it is the matrix of the Burau representation.
* It carries the vector of the numbers `c k - 1` of the lower ends to that of the upper ends.
* The full twist of two strands, whose closure is the Hopf link, and the pure braid that carries the
  third strand around the second.
-/

namespace Published3

open Braid Braid.BraidGroup
open FreeGroup (of foxDerivativeB)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Property. The entry in the row `k` and the column `l` is the derivative with respect to the
generator `x l` of the image of `x k` under the Artin automorphisms of the letters, applied one
after the other from the top, read through the colours of the lower ends. -/
theorem colouredBurau_eq_foxDerivative (c : Fin n → Rˣ) (w : List (Fin (n - 1) × Bool))
    (k l : Fin n) : colouredBurau c w k l =
      MonoidAlgebra.lift ℤ R (FreeGroup (Fin n)) ((Units.coeHom R).comp
        (FreeGroup.lift fun j => c (toPerm n (mk n (FreeGroup.mk w)) j)))
      (foxDerivativeB l (MonoidAlgebra.of ℤ _
        (artinRepresentation n (mk n (FreeGroup.mk w.reverse)) (of k)))) :=
  colouredBurau_apply c w k l

/-- Property. Words that represent the same braid have the same matrix. -/
theorem colouredBurau_braid (c : Fin n → Rˣ) {v w : List (Fin (n - 1) × Bool)}
    (h : mk n (FreeGroup.mk v) = mk n (FreeGroup.mk w)) : colouredBurau c v = colouredBurau c w :=
  colouredBurau_eq_of_mk_eq c h

/-- Property. The matrix of a product of braids is the product of the matrices, where the colours of
the second factor are those that the strands of the first have at its lower end. -/
theorem colouredBurau_product (c : Fin n → Rˣ) (v w : List (Fin (n - 1) × Bool)) :
    colouredBurau c (v ++ w) = colouredBurau c v *
      colouredBurau (fun k => c (toPerm n (mk n (FreeGroup.mk v)) k)) w :=
  colouredBurau_append c v w

/-- Value. When all colours are the variable `t`, the matrix is that of the Burau representation. -/
theorem colouredBurau_eq_burau (t : (LaurentPolynomial ℤ)ˣ)
    (ht : (t : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (w : List (Fin (n - 1) × Bool)) :
    colouredBurau (fun _ : Fin n => t) w =
      (Burau.burau n (mk n (FreeGroup.mk w)) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) := by
  have h : t = Burau.tUnit := Units.ext (ht.trans Burau.tUnit_val.symm)
  rw [colouredBurau_const, Burau.burau_eq_rep, h]

/-- Property. The matrix carries the vector of the numbers `c - 1` for the colours of the lower ends
to that for the upper ends. -/
theorem colouredBurau_mulVec (c : Fin n → Rˣ) (w : List (Fin (n - 1) × Bool)) :
    (colouredBurau c w).mulVec (fun k => (c (toPerm n (mk n (FreeGroup.mk w)) k) : R) - 1) =
      fun k => (c k : R) - 1 := by
  induction w generalizing c with
  | nil =>
    rw [colouredBurau_nil, Matrix.one_mulVec, ← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [colouredBurau_cons, ← Matrix.mulVec_mulVec, toPerm_mk_cons]
    have h := ih (c ∘ adjSwap n i)
    simp only [Function.comp_apply] at h
    simp only [Equiv.Perm.mul_apply]
    rw [h, Burau.blockMat_mulVec]
    have hlo : adjSwap n i (Burau.lo i) = Burau.hi i := Equiv.swap_apply_left _ _
    have hhi : adjSwap n i (Burau.hi i) = Burau.lo i := Equiv.swap_apply_right _ _
    have hu := Units.inv_mul (c (Burau.lo i))
    funext k
    by_cases h1 : k = Burau.lo i
    · subst h1
      rw [Burau.blockFun_lo, hlo, hhi]
      cases b
      · simp [colouredBurauBlock]
      · simp [colouredBurauBlock]
        ring
    · by_cases h2 : k = Burau.hi i
      · subst h2
        rw [Burau.blockFun_hi, hlo, hhi]
        cases b
        · simp only [colouredBurauBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one]
          linear_combination ((c (Burau.hi i) : R) - 1) * hu
        · simp [colouredBurauBlock]
      · rw [Burau.blockFun_of_ne _ _ _ h1 h2]
        have h3 : adjSwap n i k = k := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [h3]

/-- Value. The full twist of two strands with the colours `s` and `t`. Its closure is the Hopf link:
without the last row and column, the identity minus the matrix is `s (1 - t)`. -/
theorem colouredBurau_fullTwist (s t : Rˣ) :
    colouredBurau (![s, t] : Fin 2 → Rˣ) [(0, true), (0, true)] =
      !![1 - (s : R) * (1 - t), s * (1 - s); 1 - (t : R), (s : R)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [colouredBurau, colouredBurauBlock, Burau.blockMat, Burau.lo, Burau.hi, Matrix.mul_apply,
      Fin.sum_univ_two, adjSwap]
  · ring
  · ring

/-- Value. The inverse of a generator on three strands with the colours `s`, `t`, `u`. -/
theorem colouredBurau_inverseGenerator (s t u : Rˣ) :
    colouredBurau (![s, t, u] : Fin 3 → Rˣ) [(1, false)] =
      !![1, 0, 0; 0, 0, 1; 0, ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R) * (u - 1)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [colouredBurau, colouredBurauBlock, Burau.blockMat, Burau.lo, Burau.hi]

/-- Non-example. With fixed colours the matrices are not multiplicative: for the rational colours
`2` and `3` the matrix of a full twist is not the square of the matrix of the half twist. -/
theorem colouredBurau_not_multiplicative {c : Fin 2 → ℚˣ} (h0 : (c 0 : ℚ) = 2)
    (h1 : (c 1 : ℚ) = 3) :
    colouredBurau c [(0, true), (0, true)] ≠
      colouredBurau c [(0, true)] * colouredBurau c [(0, true)] := by
  have hc : c = ![c 0, c 1] := by
    funext k
    fin_cases k <;> rfl
  intro h
  have h2 := congrFun (congrFun h 1) 0
  rw [hc, colouredBurau_fullTwist] at h2
  simp [colouredBurau, colouredBurauBlock, Burau.blockMat, Burau.lo, Burau.hi, Matrix.mul_apply,
    Fin.sum_univ_two, h0, h1] at h2

end Published3
