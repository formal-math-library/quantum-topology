import Canon.QuantumGroup.QuantumDeterminant
import Canon.Lemmas.QuantumMatrix.Sorting
import Mathlib

/-!
# Tests for the quantum determinant

* The quantum determinant for `n ≤ 3`, of a diagonal matrix and of permutation matrices,
  values over `ZMod 7`, and a value with entries that do not commute.
* For `q = 1` and commuting entries it is the determinant; for other `q` it is not.
* It commutes with algebra homomorphisms.
* Under the relations of the quantum matrix algebra, Lauve–Taft's relations (1′)–(3′) for
  `n = 2` and (212′), (132′) for `n = 3`; for any matrices, their formula for the
  comultiplication of `D_I`.
* The number of inversions of some sequences.
-/

namespace QuantumGroup.QuantumDeterminant.Sanity

universe u v w

open QuantumGroup

open scoped TensorProduct

/-! ### The quantum determinant -/

section Qdet

variable {R : Type u} [CommRing R] {B : Type v} [Ring B] [Algebra R B] (q : Rˣ)

theorem qdet_zero (X : Fin 0 → Fin 0 → B) : qdet q X = 1 := by
  simp [qdet, inversions]

theorem qdet_one (X : Fin 1 → Fin 1 → B) : qdet q X = X 0 0 := by
  have h : inversions (id : Fin 1 → Fin 1) = 0 := by decide
  simp [qdet, h]

theorem sum_perm_two (F : Equiv.Perm (Fin 2) → B) :
    ∑ σ, F σ = F 1 + F (Equiv.swap 0 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- For `n = 2` the quantum determinant is `ad - q⁻¹ cb`. -/
theorem qdet_two (X : Fin 2 → Fin 2 → B) :
    qdet q X = X 0 0 * X 1 1 - (↑q⁻¹ : R) • (X 1 0 * X 0 1) := by
  have h1 : inversions ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2) = 0 := by decide
  have h2 : inversions (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = 1 := by decide
  rw [qdet, sum_perm_two, h1, h2]
  simp [sub_eq_add_neg]

theorem sum_perm_three (F : Equiv.Perm (Fin 3) → B) :
    ∑ σ, F σ = F 1 + F (Equiv.swap 1 2) + F (Equiv.swap 0 1) + F (Equiv.swap 0 1 * Equiv.swap 1 2)
      + F (Equiv.swap 1 2 * Equiv.swap 0 1) + F (Equiv.swap 0 2) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 1 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- For `n = 3` the quantum determinant has six terms, the rows permuted and the columns in
order, with the weights `1`, `-q⁻¹`, `-q⁻¹`, `q⁻²`, `q⁻²`, `-q⁻³`. -/
theorem qdet_three (X : Fin 3 → Fin 3 → B) :
    qdet q X = X 0 0 * X 1 1 * X 2 2 - (↑q⁻¹ : R) • (X 0 0 * X 2 1 * X 1 2)
      - (↑q⁻¹ : R) • (X 1 0 * X 0 1 * X 2 2) + (↑q⁻¹ : R) ^ 2 • (X 1 0 * X 2 1 * X 0 2)
      + (↑q⁻¹ : R) ^ 2 • (X 2 0 * X 0 1 * X 1 2) - (↑q⁻¹ : R) ^ 3 • (X 2 0 * X 1 1 * X 0 2) := by
  have h1 : inversions ((1 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) = 0 := by decide
  have h2 : inversions (Equiv.swap (1 : Fin 3) 2 : Fin 3 → Fin 3) = 1 := by decide
  have h3 : inversions (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) = 1 := by decide
  have h4 : inversions (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 2 := by
    decide
  have h5 : inversions (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 := by
    decide
  have h6 : inversions (Equiv.swap (0 : Fin 3) 2 : Fin 3 → Fin 3) = 3 := by decide
  have e2 : ∀ i : Fin 3, (Equiv.swap (1 : Fin 3) 2) i = ![0, 2, 1] i := by decide
  have e3 : ∀ i : Fin 3, (Equiv.swap (0 : Fin 3) 1) i = ![1, 0, 2] i := by decide
  have e4 : ∀ i : Fin 3,
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) i = ![1, 2, 0] i := by
    decide
  have e5 : ∀ i : Fin 3,
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) i = ![2, 0, 1] i := by
    decide
  have e6 : ∀ i : Fin 3, (Equiv.swap (0 : Fin 3) 2) i = ![2, 1, 0] i := by decide
  rw [qdet, sum_perm_three, h1, h2, h3, h4, h5, h6]
  simp only [e2, e3, e4, e5, e6, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp [sub_eq_add_neg, mul_assoc, Odd.neg_pow (show Odd 3 by decide)]

/-- The quantum determinant of a diagonal matrix is the ordered product of its diagonal, for
every `q`. -/
theorem qdet_diagonal {n : ℕ} (d : Fin n → B) :
    qdet q (fun i j => if i = j then d i else 0) = (List.ofFn d).prod := by
  have h0 : inversions (id : Fin n → Fin n) = 0 := by
    rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨h1, h2⟩
    exact lt_asymm h1 h2
  unfold qdet
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [h0]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      exact hσ (Equiv.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    rw [List.prod_eq_zero, smul_zero]
    rw [List.mem_ofFn]
    exact ⟨i, by simp [hi]⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

end Qdet

/-- A value over `ZMod 7` at `q = 3`, where `q⁻¹ = 5`: `1 * 4 - 5 * (3 * 2) = 2`. -/
theorem qdet_zmod_seven :
    qdet (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![![1, 2], ![3, 4]] : Fin 2 → Fin 2 → ZMod 7)
      = 2 := by
  decide

/-- The permutation matrix of the transposition of `0` and `1`, which has one inversion, has
quantum determinant `-q⁻¹`: at `q = 3` in `ZMod 7` this is `2`. -/
theorem qdet_perm_swap :
    qdet (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ZMod 7) = 2 := by
  decide

/-- The permutation matrix of a `3`-cycle, which has two inversions, has quantum determinant
`q⁻²`: at `q = 3` in `ZMod 7` this is `4`. -/
theorem qdet_perm_cycle :
    qdet (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] : Fin 3 → Fin 3 → ZMod 7) = 4 := by
  decide

/-- The quantum determinant is not the determinant: over `ZMod 7` at `q = 3` they differ on a
matrix with commuting entries. -/
theorem qdet_ne_det :
    qdet (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![![1, 2], ![3, 4]] : Fin 2 → Fin 2 → ZMod 7)
      ≠ Matrix.det (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  decide

/-- A value with entries that do not commute: the matrix with the matrix units `E₀₁` and `E₁₀`
of the `2 × 2` matrices over `ZMod 7` off the diagonal and zeros on it has, at `q = 3`, the
quantum determinant `-q⁻¹ • (E₁₀ * E₀₁) = 2 • E₁₁`, the factor of column `0` standing first. -/
theorem qdet_matrix_units :
    qdet (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
      (![![0, !![0, 1; 0, 0]], ![!![0, 0; 1, 0], 0]] :
        Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 7)) = !![0, 0; 0, 2] := by
  rw [qdet_two]
  decide

/-! ### Properties -/

section Properties

variable {R : Type u} [CommRing R] {n : ℕ}

/-- For `q = 1` and commuting entries the quantum determinant is the determinant. -/
theorem qdet_one_eq_det {B : Type v} [CommRing B] [Algebra R B] (X : Fin n → Fin n → B) :
    qdet (1 : Rˣ) X = Matrix.det (Matrix.of X) := by
  rw [qdet, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [List.prod_ofFn, sign_eq_neg_one_pow_card σ, Algebra.smul_def]
  simp [inversions]

variable {B : Type v} [Ring B] [Algebra R B] (q : Rˣ)

/-- An algebra homomorphism carries the quantum determinant of a matrix to that of its image. -/
theorem map_qdet_eq {C : Type w} [Ring C] [Algebra R C] (f : B →ₐ[R] C) (X : Fin n → Fin n → B) :
    f (qdet q X) = qdet q fun i j => f (X i j) :=
  map_qdet f q X

end Properties

/-! ### Under the relations of the quantum matrix algebra -/

section Relations

variable {R : Type u} [CommRing R] {B : Type v} [Ring B] [Algebra R B] {q : Rˣ}

section Two

variable {a b c d : B}

/-- Lauve–Taft's (1′): `X₁₁ X₂₁ - q⁻¹ X₂₁ X₁₁ = 0`, the quantum determinant along the columns
`(1, 1)`, when `ca = q ac`. -/
theorem qdet_two_repeat_left (h : c * a = (q : R) • (a * c)) :
    qdet q ![![a, a], ![c, c]] = 0 := by
  rw [qdet_two]
  simp [h, smul_smul]

/-- Lauve–Taft's (2′): `X₁₂ X₂₂ - q⁻¹ X₂₂ X₁₂ = 0`, the quantum determinant along the columns
`(2, 2)`, when `db = q bd`. -/
theorem qdet_two_repeat_right (h : d * b = (q : R) • (b * d)) :
    qdet q ![![b, b], ![d, d]] = 0 := by
  rw [qdet_two]
  simp [h, smul_smul]

/-- Lauve–Taft's (3′): `X₁₂ X₂₁ - q⁻¹ X₂₂ X₁₁ = -q⁻¹ (X₁₁ X₂₂ - q⁻¹ X₂₁ X₁₂)`, the quantum
determinant along the columns `(2, 1)`, when `bc = cb` and `ad - da = (q⁻¹ - q) bc`. -/
theorem qdet_two_swap (hbc : b * c = c * b)
    (had : a * d - d * a = ((↑q⁻¹ : R) - q) • (b * c)) :
    qdet q ![![b, a], ![d, c]] = -(↑q⁻¹ : R) • qdet q ![![a, b], ![c, d]] := by
  have hq : (↑q⁻¹ : R) * (q : R) = 1 := by simp
  have h1 : (1 : R) • (b * c) = ((↑q⁻¹ : R) * (q : R)) • (b * c) := by rw [hq]
  have had' : a * d = d * a + ((↑q⁻¹ : R) - q) • (b * c) := by rw [← had]; abel
  rw [qdet_two, qdet_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [had', ← hbc]
  linear_combination (norm := module) h1

end Two

end Relations

section Three

variable {R : Type u} [CommRing R] {B : Type v} [Ring B] [Algebra R B] {q : Rˣ}
  {X : Fin 3 → Fin 3 → B}

/-- Lauve–Taft's (132′): along the columns `(1, 3, 2)` the quantum determinant is
`-q⁻¹ • det_q X`, when the entries of `X` satisfy the relations of the quantum matrix algebra
for the `2 × 2` minors in the last two columns. -/
theorem qdet_three_swap (hanti : ∀ i j k l, i < j → k < l → X i l * X j k = X j k * X i l)
    (hdiag : ∀ i j k l, i < j → k < l →
      X i k * X j l - X j l * X i k = ((↑q⁻¹ : R) - q) • (X i l * X j k)) :
    qdet q (fun i j => X i (![0, 2, 1] j)) = -(↑q⁻¹ : R) • qdet q X := by
  have hq : (↑q⁻¹ : R) * (q : R) = 1 := by simp
  have a1 : X 1 2 * X 2 1 = X 2 1 * X 1 2 := hanti 1 2 1 2 (by decide) (by decide)
  have a2 : X 0 2 * X 2 1 = X 2 1 * X 0 2 := hanti 0 2 1 2 (by decide) (by decide)
  have a3 : X 0 2 * X 1 1 = X 1 1 * X 0 2 := hanti 0 1 1 2 (by decide) (by decide)
  have d1 : X 2 2 * X 1 1 = X 1 1 * X 2 2 - ((↑q⁻¹ : R) - q) • (X 2 1 * X 1 2) := by
    rw [← a1, ← hdiag 1 2 1 2 (by decide) (by decide)]; abel
  have d2 : X 2 2 * X 0 1 = X 0 1 * X 2 2 - ((↑q⁻¹ : R) - q) • (X 2 1 * X 0 2) := by
    rw [← a2, ← hdiag 0 2 1 2 (by decide) (by decide)]; abel
  have d3 : X 1 2 * X 0 1 = X 0 1 * X 1 2 - ((↑q⁻¹ : R) - q) • (X 1 1 * X 0 2) := by
    rw [← a3, ← hdiag 0 1 1 2 (by decide) (by decide)]; abel
  have e1 : ((↑q⁻¹ : R) * (q : R)) • (X 0 0 * (X 2 1 * X 1 2)) = X 0 0 * (X 2 1 * X 1 2) := by
    rw [hq, one_smul]
  have e2 : ((↑q⁻¹ : R) * (q : R)) • (X 1 0 * (X 2 1 * X 0 2)) = X 1 0 * (X 2 1 * X 0 2) := by
    rw [hq, one_smul]
  have e3 : ((↑q⁻¹ : R) * (q : R)) • (X 2 0 * (X 1 1 * X 0 2)) = X 2 0 * (X 1 1 * X 0 2) := by
    rw [hq, one_smul]
  rw [qdet_three, qdet_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_assoc, a1, a2, a3, d1, d2, d3, mul_sub, mul_smul_comm]
  linear_combination (norm := module) -e1 + (↑q⁻¹ : R) • e2 - (↑q⁻¹ : R) ^ 2 • e3

/-- Lauve–Taft's (212′): along the columns `(2, 1, 2)` the quantum determinant vanishes, when the
entries of `X` satisfy the relations of the quantum matrix algebra for the first two columns. -/
theorem qdet_three_repeat (hcol : ∀ i j k, i < j → X j k * X i k = (q : R) • (X i k * X j k))
    (hanti : ∀ i j k l, i < j → k < l → X i l * X j k = X j k * X i l)
    (hdiag : ∀ i j k l, i < j → k < l →
      X i k * X j l - X j l * X i k = ((↑q⁻¹ : R) - q) • (X i l * X j k)) :
    qdet q (fun i j => X i (![1, 0, 1] j)) = 0 := by
  have hq : (↑q⁻¹ : R) * (q : R) = 1 := by simp
  have a01 : X 0 1 * X 1 0 = X 1 0 * X 0 1 := hanti 0 1 0 1 (by decide) (by decide)
  have a02 : X 0 1 * X 2 0 = X 2 0 * X 0 1 := hanti 0 2 0 1 (by decide) (by decide)
  have a12 : X 1 1 * X 2 0 = X 2 0 * X 1 1 := hanti 1 2 0 1 (by decide) (by decide)
  have c01 : X 1 1 * X 0 1 = (q : R) • (X 0 1 * X 1 1) := hcol 0 1 1 (by decide)
  have c02 : X 2 1 * X 0 1 = (q : R) • (X 0 1 * X 2 1) := hcol 0 2 1 (by decide)
  have c12 : X 2 1 * X 1 1 = (q : R) • (X 1 1 * X 2 1) := hcol 1 2 1 (by decide)
  have d01 : X 1 1 * X 0 0 = X 0 0 * X 1 1 - ((↑q⁻¹ : R) - q) • (X 1 0 * X 0 1) := by
    rw [← a01, ← hdiag 0 1 0 1 (by decide) (by decide)]; abel
  have d02 : X 2 1 * X 0 0 = X 0 0 * X 2 1 - ((↑q⁻¹ : R) - q) • (X 2 0 * X 0 1) := by
    rw [← a02, ← hdiag 0 2 0 1 (by decide) (by decide)]; abel
  have d12 : X 2 1 * X 1 0 = X 1 0 * X 2 1 - ((↑q⁻¹ : R) - q) • (X 2 0 * X 1 1) := by
    rw [← a12, ← hdiag 1 2 0 1 (by decide) (by decide)]; abel
  have m1 : X 0 1 * (X 1 0 * X 2 1) = X 1 0 * (X 0 1 * X 2 1) := by
    rw [← mul_assoc, a01, mul_assoc]
  have m2 : X 0 1 * (X 2 0 * X 1 1) = X 2 0 * (X 0 1 * X 1 1) := by
    rw [← mul_assoc, a02, mul_assoc]
  have m3 : X 1 1 * (X 0 0 * X 2 1) =
      X 0 0 * (X 1 1 * X 2 1) - ((↑q⁻¹ : R) - q) • (X 1 0 * (X 0 1 * X 2 1)) := by
    rw [← mul_assoc, d01, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc]
  have m4 : X 1 1 * (X 2 0 * X 0 1) = (q : R) • (X 2 0 * (X 0 1 * X 1 1)) := by
    rw [← mul_assoc, a12, mul_assoc, c01, mul_smul_comm]
  have m5 : X 2 1 * (X 0 0 * X 1 1) =
      (q : R) • (X 0 0 * (X 1 1 * X 2 1)) - ((↑q⁻¹ : R) - q) • (X 2 0 * (X 0 1 * X 1 1)) := by
    rw [← mul_assoc, d02, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, c12, mul_smul_comm]
  have m6 : X 2 1 * (X 1 0 * X 0 1) =
      (q : R) • (X 1 0 * (X 0 1 * X 2 1)) -
        (((↑q⁻¹ : R) - q) * q) • (X 2 0 * (X 0 1 * X 1 1)) := by
    rw [← mul_assoc, d12, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, c02, mul_smul_comm,
      c01, mul_smul_comm, smul_smul]
  have eA : ((↑q⁻¹ : R) * (q : R)) • (X 1 0 * (X 0 1 * X 2 1)) = X 1 0 * (X 0 1 * X 2 1) := by
    rw [hq, one_smul]
  have eB : ((↑q⁻¹ : R) * (q : R)) • (X 2 0 * (X 0 1 * X 1 1)) = X 2 0 * (X 0 1 * X 1 1) := by
    rw [hq, one_smul]
  have eC : ((↑q⁻¹ : R) * (q : R)) • (X 0 0 * (X 1 1 * X 2 1)) = X 0 0 * (X 1 1 * X 2 1) := by
    rw [hq, one_smul]
  rw [qdet_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_assoc]
  rw [m1, m2, m3, m4, m5, m6]
  linear_combination (norm := module) -(1 + (↑q⁻¹ : R) ^ 2) • eA
    + ((↑q⁻¹ : R) + (↑q⁻¹ : R) ^ 3 - (↑q⁻¹ : R) ^ 2 * q) • eB + (↑q⁻¹ : R) • eC

end Three

section Comul

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type v} [Ring B] [Algebra R B]
  {C : Type w} [Ring C] [Algebra R C] (q : Rˣ)

/-- Lauve–Taft's formula for the comultiplication of `D_I`, with no relations assumed: the
quantum determinant of the product `Z i j = ∑ k, X i k ⊗ₜ Y k j` is the sum over all sequences
`J` of columns of the quantum determinant of `X` along `J` tensor
`Y (J 0) 0 * ⋯ * Y (J (n-1)) (n-1)`. -/
theorem qdet_sum_tmul (X : Fin n → Fin n → B) (Y : Fin n → Fin n → C) :
    qdet q (fun i j => ∑ k, X i k ⊗ₜ[R] Y k j) =
      ∑ J : Fin n → Fin n,
        qdet q (fun i j => X i (J j)) ⊗ₜ[R] (List.ofFn fun i => Y (J i) i).prod := by
  calc qdet q (fun i j => ∑ k, X i k ⊗ₜ[R] Y k j)
      = ∑ σ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions σ • ∑ k : Fin n → Fin n,
          (List.ofFn fun i => X (σ i) (k i)).prod ⊗ₜ[R] (List.ofFn fun i => Y (k i) i).prod := by
        unfold qdet
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [prod_ofFn_sum]
        simp only [prod_ofFn_tmul]
    _ = ∑ k : Fin n → Fin n, (∑ σ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions σ •
          (List.ofFn fun i => X (σ i) (k i)).prod) ⊗ₜ[R] (List.ofFn fun i => Y (k i) i).prod := by
        simp only [Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
        exact Finset.sum_comm

end Comul

/-! ### The number of inversions -/

theorem inversions_id : inversions (id : Fin 4 → Fin 4) = 0 := by decide

theorem inversions_rev : inversions (Fin.rev : Fin 4 → Fin 4) = 6 := by decide

theorem inversions_cycle : inversions (![1, 2, 0] : Fin 3 → Fin 3) = 2 := by decide

theorem inversions_swap : inversions (Equiv.swap (0 : Fin 3) 2) = 3 := by decide

end QuantumGroup.QuantumDeterminant.Sanity
