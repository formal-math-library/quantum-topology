/-
Tests of the divided difference operators of permutations.
-/
import Canon.Published3.NilHecke.PermutationOperator
import Canon.RingTheory.NilHecke.SchubertBasis

/-!
# Tests of the divided difference operators of permutations

* The operator of the identity is the identity, and that of an exchange of neighbours is the divided
  difference.
* Along every reduced word of `w` the product of the divided differences is `∂_w`, and along every
  other word it vanishes. So `∂_v ∂_w` is `∂_(v w)` or `0`.
* The longest permutation sends `x_0ⁿ x_1ⁿ⁻¹ ⋯ x_{n-1}` to `1`; for three variables its operator is
  the alternating sum over all permutations, divided by the product of the differences of the
  variables.
-/

noncomputable section

open Equiv MvPolynomial

namespace Published3.PermutationOperatorSanity

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- The product of the divided differences along a word is the operator of its permutation when the
word is reduced, and it vanishes otherwise. -/
theorem prod_divDiff (l : List (Fin n)) : (l.map (divDiff R)).prod =
    if Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length then
      permutationDividedDifference R (l.map (Perm.coxeterGen n)).prod else 0 :=
  Schubert.stepWord R n (Schubert.hWordSpec n) (Schubert.hGenMul n) (Schubert.hDesc2 n)
    (Schubert.hDesc3 n) l

/-- The operator of the identity is the identity. -/
theorem permutationDividedDifference_one :
    permutationDividedDifference R (1 : Perm (Fin (n + 1))) = 1 :=
  Schubert.divDiffOfPerm_one R n

/-- The operator of the exchange of two neighbours is the divided difference. -/
theorem mul_permutationDividedDifference_swap (i : Fin n) (f : MvPolynomial (Fin (n + 1)) R) :
    (X i.castSucc - X i.succ) *
        permutationDividedDifference R (swap i.castSucc i.succ) f =
      f - rename (swap i.castSucc i.succ) f := by
  rw [← mul_divDiff_eq_sub_rename]
  exact congrArg (fun D : Module.End R _ => (X i.castSucc - X i.succ) * D f)
    (Schubert.divDiffOfPerm_coxeterGen R n i)

/-- The product of two operators. -/
theorem permutationDividedDifference_mul (v w : Perm (Fin (n + 1))) :
    permutationDividedDifference R v * permutationDividedDifference R w =
      if Perm.coxeterLength n (v * w) = Perm.coxeterLength n v + Perm.coxeterLength n w then
        permutationDividedDifference R (v * w) else 0 := by
  have h := prod_divDiff R (Perm.reducedWord n v ++ Perm.reducedWord n w)
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append,
    (Perm.reducedWord_spec n v).2, (Perm.reducedWord_spec n w).2, List.length_append,
    Schubert.length_reducedWord, Schubert.length_reducedWord] at h
  exact h

/-- The two rotations of three variables have different operators: `∂_1 ∂_0 x_0² = 1` and
`∂_0 ∂_1 x_0² = 0`. -/
theorem permutationDividedDifference_rotations :
    permutationDividedDifference R (swap 1 2 * swap 0 1 : Perm (Fin 3)) (X 0 ^ 2) = 1 ∧
      permutationDividedDifference R (swap 0 1 * swap 1 2 : Perm (Fin 3)) (X 0 ^ 2) = 0 := by
  have h0 : divDiff R (0 : Fin 2) (X 0 ^ 2) = X 0 + X 1 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne
      (show (0 : Fin 3) ≠ 1 by decide))) ((mul_divDiff_eq_sub_rename R 0 _).trans ?_)
    simp
    ring
  have h1 : divDiff R (1 : Fin 2) (X 0 + X 1) = 1 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne
      (show (1 : Fin 3) ≠ 2 by decide))) ((mul_divDiff_eq_sub_rename R 1 _).trans ?_)
    have h : (swap 1 2 : Perm (Fin 3)) 0 = 0 := by decide
    simp [h]
  have h2 : divDiff R (1 : Fin 2) (X 0 ^ 2) = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne
      (show (1 : Fin 3) ≠ 2 by decide))) ((mul_divDiff_eq_sub_rename R 1 _).trans ?_)
    have h : (swap 1 2 : Perm (Fin 3)) 0 = 0 := by decide
    simp [h]
  have hl : ∀ i j : Fin 2, i ≠ j →
      Schubert.inversionCount 2 ([i, j].map (Perm.coxeterGen 2)).prod = 2 := by decide
  have hs : ∀ i j : Fin 2, i ≠ j → permutationDividedDifference R
      (Perm.coxeterGen 2 i * Perm.coxeterGen 2 j) = divDiff R i * divDiff R j := fun i j hij => by
    have h := (prod_divDiff R [i, j]).trans (if_pos ((Schubert.hLenInv 2 _).trans (hl i j hij)))
    simpa using h.symm
  have e1 : (swap 1 2 * swap 0 1 : Perm (Fin 3)) = Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0 := by
    decide
  have e2 : (swap 0 1 * swap 1 2 : Perm (Fin 3)) = Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 := by
    decide
  rw [e1, e2, hs 1 0 (by decide), hs 0 1 (by decide), Module.End.mul_apply, Module.End.mul_apply, h0,
    h1, h2, map_zero]
  exact ⟨rfl, rfl⟩

/-- The longest permutation sends the monomial `x_0ⁿ x_1ⁿ⁻¹ ⋯ x_{n-1}` to `1`. -/
theorem permutationDividedDifference_revPerm :
    permutationDividedDifference R (Fin.revPerm : Perm (Fin (n + 1)))
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) = 1 := by
  have h := prod_divDiff R (Schubert.topWord n n)
  have h1 := Schubert.topWord_stair R n
  rw [h, Schubert.topWord_prod] at h1
  split_ifs at h1 with h2
  · exact h1
  · exact absurd h1 (by simp)

/-- For three variables the operator of the longest permutation is the alternating sum over all
permutations, divided by the product of the differences of the variables. -/
theorem mul_permutationDividedDifference_three (f : MvPolynomial (Fin 3) R) :
    (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) *
        permutationDividedDifference R (Fin.revPerm : Perm (Fin 3)) f =
      ∑ w : Perm (Fin 3), (Perm.sign w : ℤ) • rename w f := by
  have h1 : permutationDividedDifference R (Fin.revPerm : Perm (Fin 3)) =
      divDiff R 0 * (divDiff R 1 * divDiff R 0) := by
    have h := prod_divDiff R (Schubert.topWord 2 2)
    have h2 := Schubert.topWord_stair R 2
    rw [h, Schubert.topWord_prod] at h2
    split_ifs at h2 with h3
    · rw [Schubert.topWord_prod, if_pos h3] at h
      rw [← h, (by decide : Schubert.topWord 2 2 = [0, 1, 0])]
      simp
    · exact absurd h2 (by simp)
  have h2 := mul_comp_eq_alternating_sum (R := R) (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)
    (by decide) (by decide) (f := divDiff R 0) (g := divDiff R 1) (mul_divDiff_eq_sub_rename R 0)
    (mul_divDiff_eq_sub_rename R 1) f
  rw [h1]
  refine h2.trans ?_
  have h3 : (Finset.univ : Finset (Perm (Fin 3))) = {1, swap 0 1, swap 1 2, swap 1 2 * swap 0 1,
      swap 0 1 * swap 1 2, swap 0 1 * swap 1 2 * swap 0 1} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Perm.sign_mul, Perm.sign_one, Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide),
    Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide), Perm.coe_mul, Perm.coe_one, rename_id_apply,
    ← rename_rename, Units.val_one, Units.val_neg, neg_mul_neg, mul_one, neg_smul, one_smul,
    Units.val_mul]
  ring

end Published3.PermutationOperatorSanity

end
