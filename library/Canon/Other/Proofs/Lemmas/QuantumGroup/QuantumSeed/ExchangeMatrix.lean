import Canon.Other.Proofs.QuantumGroup.Cluster.QuantumSeed

/-!
# Mutation of exchange matrices

Mutation preserves skew-symmetry of the principal part and is an involution.
-/

namespace Canon

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι} (B : Matrix ι ex ℤ)

lemma abs_mul_add_mul_abs_ediv_two (a c : ℤ) :
    (|a| * c + a * |c|) / 2 = max a 0 * max c 0 - max (-a) 0 * max (-c) 0 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc
  all_goals
    simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, ha, hc,
      neg_nonneg.2, neg_nonpos.2, zero_mul, mul_zero, sub_zero, zero_sub]
    ring_nf
    omega

lemma mutateExchangeMatrix_apply_col (i : ex) (j : ι) : mutateExchangeMatrix B i j i = -B j i := by
  simp [mutateExchangeMatrix]

lemma mutateExchangeMatrix_apply_row (i l : ex) :
    mutateExchangeMatrix B i i l = -B i l := by
  simp [mutateExchangeMatrix]

lemma mutateExchangeMatrix_apply_of_ne {i l : ex} {j : ι} (hj : j ≠ i) (hl : l ≠ i) :
    mutateExchangeMatrix B i j l =
      B j l + max (B j i) 0 * max (B i l) 0 - max (-B j i) 0 * max (-B i l) 0 := by
  simp [mutateExchangeMatrix, hj, hl, abs_mul_add_mul_abs_ediv_two, add_sub_assoc]

lemma mutateExchangeMatrix_skew (h : ∀ j l : ex, B j l = -B l j) (i j l : ex) :
    mutateExchangeMatrix B i j l = -mutateExchangeMatrix B i l j := by
  by_cases hj : j = i
  · subst hj; rw [mutateExchangeMatrix_apply_row, mutateExchangeMatrix_apply_col, h j l]
  by_cases hl : l = i
  · subst hl; rw [mutateExchangeMatrix_apply_row, mutateExchangeMatrix_apply_col, h j l]
  rw [mutateExchangeMatrix_apply_of_ne B (Subtype.coe_ne_coe.2 hj) hl,
    mutateExchangeMatrix_apply_of_ne B (Subtype.coe_ne_coe.2 hl) hj, h i l, h j l, h j i, neg_neg,
    neg_neg]
  ring

lemma mutateExchangeMatrix_involutive (i : ex) :
    mutateExchangeMatrix (mutateExchangeMatrix B i) i = B := by
  ext j l
  by_cases hl : l = i
  · subst hl; rw [mutateExchangeMatrix_apply_col, mutateExchangeMatrix_apply_col, neg_neg]
  by_cases hj : j = i
  · subst hj; rw [mutateExchangeMatrix_apply_row, mutateExchangeMatrix_apply_row, neg_neg]
  rw [mutateExchangeMatrix_apply_of_ne _ hj hl, mutateExchangeMatrix_apply_of_ne _ hj hl,
    mutateExchangeMatrix_apply_col, mutateExchangeMatrix_apply_row, neg_neg, neg_neg]
  ring

end Canon
