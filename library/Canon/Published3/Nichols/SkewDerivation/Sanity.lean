import Canon.Lemmas.Links3.Nichols.SkewDerivation
import Canon.Published3.Nichols.SkewDerivation

/-!
# Tests for the skew derivations of the free algebra

* `Published3.Nichols.SkewDerivationTests.eq_rightDerivation`,
  `Published3.Nichols.SkewDerivationTests.eq_leftDerivation`: the skew derivations are the only
  linear maps with their product rules and their values on the generators.
* `Published3.Nichols.SkewDerivationTests.rightDerivation_pow`: the derivative of a power.
* `Published3.Nichols.SkewDerivationTests.rightDerivation_two`,
  `Published3.Nichols.SkewDerivationTests.leftDerivation_two`: the derivatives of words with two
  letters.
* `Published3.Nichols.SkewDerivationTests.wordDerivation_two`: the last letter acts first.
-/

namespace Published3.Nichols.SkewDerivationTests

open FreeAlgebra

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)

/-- The right skew derivation is the only linear map with its product rule and its values on the
generators. -/
theorem eq_rightDerivation {i : I} {D : FreeAlgebra k I →ₗ[k] FreeAlgebra k I}
    (h : ∀ j, D (ι k j) = if i = j then 1 else 0)
    (hmul : ∀ a b, D (a * b) = a * D b + D a * rescale (q i) b) : D = rightDerivation q i := by
  have h1 : D 1 = 0 := by simpa using hmul 1 1
  ext a
  induction a with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, rightDerivation_one]
  | grade1 j => rw [h, rightDerivation_ι]
  | mul a b ha hb => rw [hmul, rightDerivation_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The left skew derivation is the only linear map with its product rule and its values on the
generators. -/
theorem eq_leftDerivation {i : I} {D : FreeAlgebra k I →ₗ[k] FreeAlgebra k I}
    (h : ∀ j, D (ι k j) = if i = j then 1 else 0)
    (hmul : ∀ a b, D (a * b) = D a * b + rescale (q · i) a * D b) : D = leftDerivation q i := by
  have h1 : D 1 = 0 := by simpa using hmul 1 1
  ext a
  induction a with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, leftDerivation_one]
  | grade1 j => rw [h, leftDerivation_ι]
  | mul a b ha hb => rw [hmul, leftDerivation_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The right skew derivatives of a word with two letters. -/
theorem rightDerivation_two (i j l : I) : rightDerivation q i (ι k j * ι k l) =
    (if i = l then ι k j else 0) + if i = j then (q i l : k) • ι k l else 0 := by
  simp [rightDerivation_mul]

/-- The left skew derivatives of a word with two letters. -/
theorem leftDerivation_two (i j l : I) : leftDerivation q i (ι k j * ι k l) =
    (if i = j then ι k l else 0) + if i = l then (q j i : k) • ι k j else 0 := by
  simp [leftDerivation_mul]

/-- The derivative of a power is given by a sum of powers of the diagonal entry of the matrix. -/
theorem rightDerivation_pow (i : I) (n : ℕ) : rightDerivation q i (ι k i ^ (n + 1)) =
    (∑ m ∈ Finset.range (n + 1), (q i i : k) ^ m) • ι k i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rightDerivation_mul, ih, rightDerivation_ι, if_pos rfl, mul_one, rescale_ι,
      smul_mul_smul_comm, ← pow_succ, Finset.sum_range_succ' _ (n + 1), add_smul, pow_zero, one_smul,
      add_comm, Finset.sum_mul]
    simp only [pow_succ]

/-- Along a word the last letter acts first. -/
theorem wordDerivation_two (i j : I) (hij : i ≠ j) :
    wordDerivation q [i, j] (ι k i * ι k j) = 1 ∧
      wordDerivation q [i, j] (ι k j * ι k i) = algebraMap k _ (q j i : k) := by
  have h (a : FreeAlgebra k I) :
      wordDerivation q [i, j] a = rightDerivation q i (rightDerivation q j a) := by
    rw [wordDerivation_cons, wordDerivation_cons, wordDerivation_nil]
  simp [h, rightDerivation_mul, hij.symm, Algebra.algebraMap_eq_smul_one]

end Published3.Nichols.SkewDerivationTests
