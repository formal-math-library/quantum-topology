/-
The cosets of the symmetric square of matrices of determinant one and their coordinates.
-/
import Canon.Lemmas.Ptolemy.Hexagon.TupleFaces
import Canon.Lemmas.Ptolemy.SymPowerDerivative

/-!
# The cosets of the symmetric square

For `h` in `SL(2, ℂ)` the coset of `σ₃ h` modulo the unitriangular matrices only depends on the
first column of `h` up to sign. The coordinates of four such cosets are the squares of the
determinants of two columns on the edges, and twice the product of the three determinants on the
faces.

## Main definitions

* `VolumeConjecture.Expansion.columnDet`: the determinant of two first columns.
* `VolumeConjecture.Expansion.symSquareCoset`: the coset of the symmetric square.

## Main results

* `VolumeConjecture.Expansion.cosetDet_symSquare_ne_zero`: distinct points give a generic tuple.
-/

noncomputable section

open Matrix MvPolynomial Ptolemy
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

/-- The determinant of the first columns of two matrices. -/
def columnDet (g h : SL(2, ℂ)) : ℂ :=
  g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0

/-- The coset of the symmetric square. -/
def symSquareCoset (h : SL(2, ℂ)) : Coset 3 :=
  (symPowerRep 3 h : SpecialLinearGroup (Fin 3) ℂ)

/-- The matrix of the symmetric square. -/
theorem coe_symPowerRep_three (g : SL(2, ℂ)) :
    (symPowerRep 3 g).1 = !![g.1 0 0 ^ 2, g.1 0 0 * g.1 0 1, g.1 0 1 ^ 2;
      2 * g.1 0 0 * g.1 1 0, g.1 0 0 * g.1 1 1 + g.1 1 0 * g.1 0 1, 2 * g.1 0 1 * g.1 1 1;
      g.1 1 0 ^ 2, g.1 1 0 * g.1 1 1, g.1 1 1 ^ 2] := by
  have key : ∀ (j : Fin 3) (c : Fin 3 → ℂ),
      substitution g.1 (monomial (symExponent 3 j) 1) = ∑ k, monomial (symExponent 3 k) (c k) →
      ∀ i, symPowerExtension 3 g.1 i j = c i := fun j c hc i => by
    rw [symPowerExtension_apply, hc, coeff_sum]
    simp only [coeff_monomial, (symExponent_injective 3).eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hX : ∀ (k : Fin 3) (r : ℂ), monomial (symExponent 3 k) r =
      C r * X 0 ^ (2 - (k : ℕ)) * X 1 ^ (k : ℕ) := fun k r => by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul, C_mul_monomial]
    simp [symExponent]
  rw [coe_symPowerRep]
  refine Matrix.ext fun i j => ?_
  fin_cases j
  · rw [key _ ![g.1 0 0 ^ 2, 2 * g.1 0 0 * g.1 1 0, g.1 1 0 ^ 2]]
    · fin_cases i <;> rfl
    · simp [hX, substitution, linearForm, Fin.sum_univ_two, Fin.sum_univ_three, map_mul, map_pow,
        map_ofNat]
      ring
  · rw [key _ ![g.1 0 0 * g.1 0 1, g.1 0 0 * g.1 1 1 + g.1 1 0 * g.1 0 1, g.1 1 0 * g.1 1 1]]
    · fin_cases i <;> rfl
    · simp [hX, substitution, linearForm, Fin.sum_univ_two, Fin.sum_univ_three, map_add, map_mul]
      ring
  · rw [key _ ![g.1 0 1 ^ 2, 2 * g.1 0 1 * g.1 1 1, g.1 1 1 ^ 2]]
    · fin_cases i <;> rfl
    · simp [hX, substitution, linearForm, Fin.sum_univ_two, Fin.sum_univ_three, map_mul, map_pow,
        map_ofNat]
      ring

variable {h : Fin 4 → SL(2, ℂ)}

/-- The coordinates are the determinants of the initial columns of the symmetric squares. -/
theorem cosetDet_symSquare_eq (h : Fin 4 → SL(2, ℂ)) {t : Fin 4 → ℕ} (ht : ∑ i, t i = 3) :
    cosetDet (symSquareCoset ∘ h) t = blockDet (fun i => colSeq (symPowerRep 3 (h i)).1) t :=
  (cosetDet_eq (A := fun i => symPowerRep 3 (h i)) (fun _ _ => rfl) ht).symm

/-- Two columns at one vertex and one at another: the square of the determinant. -/
theorem cosetDet_symSquare_pair (h : Fin 4 → SL(2, ℂ)) {i j : Fin 4} (hij : i ≠ j) :
    cosetDet (symSquareCoset ∘ h) (Pi.single i 2 + Pi.single j 1) =
      columnDet (h i) (h j) ^ 2 := by
  rw [cosetDet_symSquare_eq h (by simp [Finset.sum_add_distrib])]
  refine Eq.trans (b := columnDet (h i) (h j) ^ 2 * (h i).1.det) ?_ ((congrArg _ (h i).2).trans
    (mul_one _))
  rw [Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [blockDet, seqDet, det_fin_three, blockCol, colSeq, coe_symPowerRep_three, columnDet]
       ring)

/-- One column at each of three vertices: twice the product of the determinants. -/
theorem cosetDet_symSquare_triple (h : Fin 4 → SL(2, ℂ)) {i j k : Fin 4} (hij : i < j)
    (hjk : j < k) :
    cosetDet (symSquareCoset ∘ h) (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) =
      2 * columnDet (h i) (h j) * columnDet (h i) (h k) * columnDet (h j) (h k) := by
  rw [cosetDet_symSquare_eq h (by simp [Finset.sum_add_distrib])]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (fin_cases k <;> first | exact absurd hjk (by decide) |
      (simp [blockDet, seqDet, det_fin_three, blockCol, colSeq, coe_symPowerRep_three, columnDet]
       ring))

/-- A tuple of sum three is at an edge, a face or a vertex. -/
theorem exists_of_sum_eq_three {t : Fin 4 → ℕ} (ht : ∑ i, t i = 3) :
    (∃ i, t = Pi.single i 3) ∨ (∃ i j, i ≠ j ∧ t = Pi.single i 2 + Pi.single j 1) ∨
      ∃ i j k, i < j ∧ j < k ∧ t = Pi.single i 1 + Pi.single j 1 + Pi.single k 1 := by
  have key : ∀ u ∈ Finset.Nat.antidiagonalTuple 4 3,
      (∃ i, u = Pi.single i 3) ∨ (∃ i j, i ≠ j ∧ u = Pi.single i 2 + Pi.single j 1) ∨
      ∃ i j k, i < j ∧ j < k ∧ u = Pi.single i 1 + Pi.single j 1 + Pi.single k 1 := by
    decide
  exact key t (Finset.Nat.mem_antidiagonalTuple.2 ht)

/-- **Distinct points give a generic tuple.** -/
theorem cosetDet_symSquare_ne_zero (hd : ∀ a b, a < b → columnDet (h a) (h b) ≠ 0)
    {t : Fin 4 → ℕ} (ht : ∑ i, t i = 3) : cosetDet (symSquareCoset ∘ h) t ≠ 0 := by
  rcases exists_of_sum_eq_three ht with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩
  · simp [cosetDet_single]
  · rw [cosetDet_symSquare_pair h hij]
    refine pow_ne_zero _ ?_
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hd _ _ h'
    · rw [show columnDet (h i) (h j) = -columnDet (h j) (h i) by simp [columnDet]; ring]
      exact neg_ne_zero.2 (hd _ _ h')
  · rw [cosetDet_symSquare_triple h hij hjk]
    simp [hd _ _ hij, hd _ _ hjk, hd _ _ (hij.trans hjk)]

end VolumeConjecture.Expansion

end
