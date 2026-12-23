/-
Tests for the matrices of `su(2)` in its irreducible representations.
-/
import Canon.Lemmas.Links2.SlTwo.Irreducible
import Canon.Published2.SlTwo.SpinMatrix

/-!
# Tests for the matrices of `su(2)`

The commutators, the sum of the squares, the invariant scalar product, the matrices of size `2` and
`3`, and their linear independence.
-/

namespace Published2.SlTwo.SpinMatrixSanity

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Property. The commutator of two successive matrices is minus the third. -/
theorem suTwoMatrix_commutator (n : ℕ) (a : Fin 3) :
    suTwoMatrix n a * suTwoMatrix n (a + 1) - suTwoMatrix n (a + 1) * suTwoMatrix n a =
      -suTwoMatrix n (a + 2) := by
  have htrace : ∀ a, SU2Rep.pauliMatrix a ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := fun a => by
    fin_cases a <;> simp [LieAlgebra.SpecialLinear.sl, SU2Rep.pauliMatrix, trace_fin_two]
  have hspin : ∀ a, suTwoMatrix n a =
      (Complex.I / 2) • irreducible n ⟨SU2Rep.pauliMatrix a, htrace a⟩ := fun a => rfl
  have hpauli : ⁅(⟨SU2Rep.pauliMatrix a, htrace a⟩ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
      (⟨SU2Rep.pauliMatrix (a + 1), htrace _⟩ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)⁆ =
        (2 * Complex.I) • ⟨SU2Rep.pauliMatrix (a + 2), htrace _⟩ := by
    refine Subtype.ext ?_
    change SU2Rep.pauliMatrix a * SU2Rep.pauliMatrix (a + 1) -
      SU2Rep.pauliMatrix (a + 1) * SU2Rep.pauliMatrix a =
        (2 * Complex.I) • SU2Rep.pauliMatrix (a + 2)
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [SU2Rep.pauliMatrix, Complex.ext_iff] <;> norm_num
  have h := congrArg (irreducible n) hpauli
  rw [LieHom.map_lie, map_smul, LieRing.of_associative_ring_bracket] at h
  rw [hspin, hspin, hspin, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h, smul_smul,
    ← neg_smul]
  congr 1
  linear_combination (Complex.I / 2) * Complex.I_mul_I

private lemma suTwoMatrix_x (n : ℕ) :
    suTwoMatrix n 0 = (Complex.I / 2) • (raisingMatrix ℂ n + loweringMatrix ℂ n) := by
  simp [suTwoMatrix, irreducible_eq, SU2Rep.pauliMatrix]

private lemma suTwoMatrix_y (n : ℕ) :
    suTwoMatrix n 1 = (1 / 2 : ℂ) • (raisingMatrix ℂ n - loweringMatrix ℂ n) := by
  have hI : Complex.I / 2 * Complex.I = -(1 / 2) := by linear_combination Complex.I_mul_I / 2
  simp [suTwoMatrix, irreducible_eq, SU2Rep.pauliMatrix, smul_smul, hI, sub_eq_add_neg]

private lemma suTwoMatrix_z (n : ℕ) : suTwoMatrix n 2 = (Complex.I / 2) • weightMatrix ℂ n := by
  simp [suTwoMatrix, irreducible_eq, SU2Rep.pauliMatrix]

private lemma lowering_mul_raising (n : ℕ) :
    loweringMatrix ℂ n * raisingMatrix ℂ n =
      diagonal fun i : Fin (n + 1) => (i : ℂ) * (n + 1 - i) := by
  ext i k
  simp only [loweringMatrix, raisingMatrix, mul_apply, of_apply, diagonal_apply]
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · by_cases hk : i + 1 = (k : ℕ)
      · simp only [← hk, if_true, Fin.ext_iff]
        push_cast
        ring
      · simp [Fin.ext_iff, hk]
    · intro j _ hj
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [this]
    · simp

/-- Property. The sum of the squares is the scalar `-n (n + 2) / 4`, which is `-s (s + 1)` for the
spin `s = n / 2`. -/
theorem sum_suTwoMatrix_sq (n : ℕ) :
    ∑ a, suTwoMatrix n a * suTwoMatrix n a = (-((n : ℂ) * (n + 2)) / 4) • 1 := by
  have h3 := eq_add_of_sub_eq (lie_raisingMatrix_loweringMatrix ℂ n)
  have h4 : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4) := by
    linear_combination Complex.I_mul_I / 4
  have h5 : ∑ a, suTwoMatrix n a * suTwoMatrix n a =
      (-1 : ℂ) • (loweringMatrix ℂ n * raisingMatrix ℂ n) - (1 / 2 : ℂ) • weightMatrix ℂ n -
        (1 / 4 : ℂ) • (weightMatrix ℂ n * weightMatrix ℂ n) := by
    rw [Fin.sum_univ_three, suTwoMatrix_x, suTwoMatrix_y, suTwoMatrix_z, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h4]
    simp only [mul_add, add_mul, mul_sub, sub_mul, h3]
    module
  rw [h5, lowering_mul_raising, weightMatrix, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]

/-- The diagonal matrix of the square lengths. -/
private def lengths (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal fun k => (n.choose k : ℂ)

private lemma conjTranspose_raising (n : ℕ) :
    (raisingMatrix ℂ n)ᴴ * lengths n = lengths n * loweringMatrix ℂ n := by
  ext i k
  rw [lengths, mul_diagonal, diagonal_mul, conjTranspose_apply, raisingMatrix, loweringMatrix,
    of_apply, of_apply]
  by_cases hik : (k : ℕ) + 1 = i
  · have h := congrArg (Nat.cast (R := ℂ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub (show (k : ℕ) ≤ n by omega)] at h
    rw [if_pos hik, if_pos hik, ← hik]
    simp only [star_sub, star_add, star_natCast, star_one]
    push_cast
    linear_combination -h
  · simp [hik]

private lemma conjTranspose_lowering (n : ℕ) :
    (loweringMatrix ℂ n)ᴴ * lengths n = lengths n * raisingMatrix ℂ n := by
  have hl : (lengths n)ᴴ = lengths n := by
    rw [lengths, diagonal_conjTranspose]
    congr 1
    funext k
    exact star_natCast _
  have h := congrArg conjTranspose (conjTranspose_raising n)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hl] at h
  exact h.symm

/-- Property. The matrices are skew-Hermitian for the scalar product in which the square length of
the basis vector `k` is the binomial coefficient of `n` and `k`. -/
theorem conjTranspose_suTwoMatrix_mul (n : ℕ) (a : Fin 3) :
    (suTwoMatrix n a)ᴴ * diagonal (fun k : Fin (n + 1) => (n.choose k : ℂ)) =
      -(diagonal (fun k : Fin (n + 1) => (n.choose k : ℂ)) * suTwoMatrix n a) := by
  change (suTwoMatrix n a)ᴴ * lengths n = -(lengths n * suTwoMatrix n a)
  have hI : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
  have hweight : (weightMatrix ℂ n)ᴴ * lengths n = lengths n * weightMatrix ℂ n := by
    simp [weightMatrix, lengths, diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]
  fin_cases a
  · change (suTwoMatrix n 0)ᴴ * _ = -(_ * suTwoMatrix n 0)
    rw [suTwoMatrix_x, conjTranspose_smul, hI, conjTranspose_add, smul_mul_assoc, add_mul,
      conjTranspose_raising, conjTranspose_lowering, mul_smul_comm, mul_add, neg_smul,
      add_comm (lengths n * loweringMatrix ℂ n)]
  · change (suTwoMatrix n 1)ᴴ * _ = -(_ * suTwoMatrix n 1)
    rw [suTwoMatrix_y, conjTranspose_smul, conjTranspose_sub, smul_mul_assoc, sub_mul,
      conjTranspose_raising, conjTranspose_lowering, mul_smul_comm, mul_sub, ← smul_neg, neg_sub]
    simp
  · change (suTwoMatrix n 2)ᴴ * _ = -(_ * suTwoMatrix n 2)
    rw [suTwoMatrix_z, conjTranspose_smul, hI, smul_mul_assoc, hweight, mul_smul_comm, neg_smul]

/-- Value. For `n = 1` the matrices are the Pauli matrices times `i / 2`. -/
theorem suTwoMatrix_one (a : Fin 3) : suTwoMatrix 1 a = (Complex.I / 2) • SU2Rep.pauliMatrix a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [suTwoMatrix, irreducible_apply, SU2Rep.pauliMatrix]
  norm_num

/-- Link. For `n = 1` the matrices are the negatives of the standard generators of `su(2)`. -/
theorem suTwoMatrix_one_eq_neg (a : Fin 3) :
    suTwoMatrix 1 a = -(SU2Rep.standardGenerator a : Matrix (Fin 2) (Fin 2) ℂ) := by
  change _ = -(-(Complex.I / 2) • SU2Rep.pauliMatrix a)
  rw [suTwoMatrix_one, neg_smul, neg_neg]

/-- Value. The matrices for `n = 2`. -/
theorem suTwoMatrix_two :
    suTwoMatrix 2 0 = (Complex.I / 2) • !![0, 2, 0; 1, 0, 1; 0, 2, 0] ∧
      suTwoMatrix 2 1 = (1 / 2 : ℂ) • !![0, 2, 0; -1, 0, 1; 0, -2, 0] ∧
        suTwoMatrix 2 2 = Complex.I • !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [suTwoMatrix, irreducible_apply, SU2Rep.pauliMatrix, Complex.ext_iff] <;> norm_num

/-- Property. From `n = 1` on the three matrices are linearly independent. -/
theorem linearIndependent_suTwoMatrix (n : ℕ) (hn : 1 ≤ n) :
    LinearIndependent ℂ (suTwoMatrix n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Fin.sum_univ_three, suTwoMatrix_x, suTwoMatrix_y, suTwoMatrix_z] at hg
  have h00 := congrFun (congrFun hg ⟨0, by omega⟩) ⟨0, by omega⟩
  have h01 := congrFun (congrFun hg ⟨0, by omega⟩) ⟨1, by omega⟩
  have h10 := congrFun (congrFun hg ⟨1, by omega⟩) ⟨0, by omega⟩
  simp [weightMatrix, raisingMatrix, loweringMatrix, hn0] at h00 h01 h10
  have h01' : g 0 * (Complex.I / 2) + g 1 * 2⁻¹ = 0 :=
    (mul_eq_zero.1 (by linear_combination h01 :
      (n : ℂ) * (g 0 * (Complex.I / 2) + g 1 * 2⁻¹) = 0)).resolve_left hn0
  have h1 : g 1 = 0 := by linear_combination h01' - h10
  have h0 : g 0 = 0 := (mul_eq_zero.1 (by linear_combination h01' + h10 :
    g 0 * Complex.I = 0)).resolve_right Complex.I_ne_zero
  intro a
  fin_cases a
  exacts [h0, h1, h00]

end Published2.SlTwo.SpinMatrixSanity
