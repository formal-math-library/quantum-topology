/-
Tests for the minimal index.
-/
import Canon.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.Checks.Subfactor.MinimalIndex
import Canon.Lemmas.Checks.Witnesses.NotExtremal
import Canon.Lemmas.VonNeumann.AllOperators
import Canon.Lemmas.VonNeumann.Diagonal
import Canon.Lemmas.VonNeumann.MatrixUnitsIndex
import Canon.Lemmas.VonNeumann.MinimalIndexKosaki
import Canon.Subfactor.Witnesses.MatrixAmplification
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for the minimal index

* For factors of every type it is the least value of Kosaki's index `E⁻¹ 1`, which is defined by
  operator-valued weights.
* A factor of any type has minimal index `1` in itself and `n²` in the `n` by `n` matrices over it.
* For factors of type II₁ and finite Jones index it is the Jones index exactly when the subfactor is
  extremal. Every number above `4` is the Jones index of one that has a smaller minimal index.
* The scalars have minimal index `n²` in the operators of `ℂⁿ`, which is less than the index
  `9/2` of the expectation with weights `1/3`, `2/3` when `n = 2`, and `∞` in those of `ℓ²`.
* The value is `∞` off the inclusions, off the factors and on the zero space.
-/

noncomputable section

namespace VonNeumannAlgebra.MinimalIndexTests

universe u

open Subfactor
open scoped ENNReal NNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The minimal index is the least value of Kosaki's index** `E⁻¹ 1`, which is defined by
operator-valued weights, without any basis. -/
theorem minimalIndex_eq_iInf (N M : VonNeumannAlgebra H) :
    minimalIndex N M = ⨅ E, FurtherNotions.kosakiIndex N M E :=
  minimalIndex_eq_iInf_kosakiIndex N M

/-- A factor has minimal index one in itself. -/
theorem minimalIndex_allOperators_self [Nontrivial H] :
    minimalIndex (allOperators H) (allOperators H) = 1 :=
  minimalIndex_self isFactor_allOperators

/-- **Examples of every type**: a factor has minimal index `n²` in the `n` by `n` matrices over
it. -/
theorem minimalIndex_matrixAlgebra [Nontrivial H] {M : VonNeumannAlgebra H} (hM : M.IsFactorB)
    (n : ℕ) [NeZero n] :
    minimalIndex (MatrixAmplification.diagonalAlgebra (Fin n) M)
      (MatrixAmplification.matrixAlgebra (Fin n) M) = (n : ℝ≥0∞) ^ 2 := by
  have hv := MatrixAmplification.isIsometryFamily_summand (Fin n) H
  have he := MatrixAmplification.isMatrixUnits_unit hv
  have hu : IsMatrixUnitsOf (MatrixAmplification.unit (MatrixAmplification.summand (Fin n) H)) 1 :=
    ⟨he.1, he.2.2, he.2.1⟩
  have h := hu.minimalIndex_eq_sq_card
    (fun i j => MatrixAmplification.unit_mem_matrices hv M i j)
    (fun x => MatrixAmplification.mem_unitsCommutant_iff he)
    (MatrixAmplification.isFactor_diagonal hv hM)
  rwa [Fintype.card_fin] at h

/-- **The minimal index and the Jones index** of factors of type II₁ agree exactly when the
subfactor is extremal. -/
theorem minimalIndex_eq_jonesIndex_iff {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    minimalIndex N M = jonesIndex N M ↔ IsExtremal N M :=
  Checks.MinimalIndex.minimalIndex_eq_jonesIndex_iff hN hM hNM h

/-- Every number above `4` is the Jones index of factors of type II₁ that have a smaller minimal
index. -/
theorem exists_minimalIndex_lt_jonesIndex {r : ℝ} (hr : 4 < r) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = ENNReal.ofReal r ∧ minimalIndex N M < jonesIndex N M := by
  obtain ⟨N, M, hN, hM, hNM, h, hext⟩ := Checks.exists_not_isExtremal hr
  obtain ⟨τ, hτ⟩ := hM.2.2
  exact ⟨_, _, _, _, N, M, hN, hM, hNM, h,
    (Checks.MinimalIndex.minimalIndex_le_jonesIndex hN.1 hM.1 hNM hτ).lt_of_ne fun heq =>
      hext ((minimalIndex_eq_jonesIndex_iff hN hM hNM (h ▸ ENNReal.ofReal_ne_top)).1 heq)⟩

/-- A real example: the scalars have minimal index four in the two by two matrices. -/
theorem minimalIndex_matrixTwo :
    minimalIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) = 4 := by
  rw [minimalIndex_scalarOperators_allOperators (EuclideanSpace.basisFun (Fin 2) ℂ)]
  norm_num

/-- In the `n` by `n` matrices it is `n²`. -/
theorem minimalIndex_matrix (n : ℕ) [NeZero n] :
    minimalIndex (scalarOperators (EuclideanSpace ℂ (Fin n)))
      (allOperators (EuclideanSpace ℂ (Fin n))) = (n : ℝ≥0∞) ^ 2 := by
  rw [minimalIndex_scalarOperators_allOperators (EuclideanSpace.basisFun (Fin n) ℂ),
    Fintype.card_fin]

/-- The minimal index is below the index of the expectation with weights `1/3` and `2/3`, which is
`9/2`: the value depends on the expectation and the least one is taken. -/
theorem minimalIndex_matrixTwo_lt :
    ∃ E, IsExpectation (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) E ∧
      IsNormalOn (allOperators (EuclideanSpace ℂ (Fin 2))) E ∧
      kosakiIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) E = ((9 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      minimalIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) < ((9 / 2 : ℝ≥0) : ℝ≥0∞) := by
  set e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hw : ∀ k, (0 : ℝ) < (![1 / 3, 2 / 3] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hE := isExpectation_scalarExpectation_weightedFunctional (fun k => (hw k).le)
    (by norm_num [Fin.sum_univ_two]) e
  refine ⟨_, hE, fun s _ hne hdir x hx =>
    isLUB_scalarExpectation_weightedFunctional (fun k => (hw k).le) e hne hdir hx, ?_, ?_⟩
  · rw [kosakiIndex_eq_quasiBasisIndex isFactorB_scalarOperators isFactor_allOperators hE]
    refine quasiBasisIndex_eq hE (isQuasiBasis_scaledUnit hw e) ?_
    rw [sum_scaledUnit_mul_star hw e]
    congr 2
    norm_num [Fin.sum_univ_two]
  · rw [minimalIndex_matrixTwo, show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num

/-- The minimal index is at most the index of every normal expectation. -/
theorem minimalIndex_le_kosakiIndex {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsExpectation N M E) (hn : IsNormalOn M E) : minimalIndex N M ≤ kosakiIndex N M E :=
  iInf₂_le E ⟨hE, hn⟩

/-- Expectations that are not normal do not lower the value: their index is infinite. -/
theorem minimalIndex_le_kosakiIndex_of_isExpectation {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsExpectation N M E) :
    minimalIndex N M ≤ kosakiIndex N M E := by
  by_cases h : kosakiIndex N M E = ⊤
  · rw [h]; exact le_top
  · exact minimalIndex_le_kosakiIndex hE (isNormalOn_of_kosakiIndex_ne_top hE h)

/-- The minimal index is at least one. -/
theorem one_le [Nontrivial H] (N M : VonNeumannAlgebra H) : 1 ≤ minimalIndex N M :=
  one_le_minimalIndex N M

/-- The scalars have infinite index in all operators of `ℓ²`. -/
theorem minimalIndex_ellTwo :
    minimalIndex (scalarOperators (lp (fun _ : ℕ => ℂ) 2)) (allOperators (lp (fun _ : ℕ => ℂ) 2)) =
      ⊤ := by
  refine minimalIndex_scalarOperators_allOperators_eq_top fun h => ?_
  have := (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ
    (lp (fun _ : ℕ => ℂ) 2))).orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- An algebra that is not contained in the other has infinite index in it. -/
theorem minimalIndex_allOperators_scalarOperators :
    minimalIndex (allOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarOperators (EuclideanSpace ℂ (Fin 2))) = ⊤ := by
  refine minimalIndex_eq_top_of_not_le fun h => ?_
  set e := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨c, hc⟩ := mem_scalarOperators.1
    (h (mem_allOperators (InnerProductSpace.rankOne ℂ (e 0) (e 0))))
  exact rankOne_ne_smul_one (e.orthonormal.1 0) (e.orthonormal.1 1)
    (e.orthonormal.2 (by decide)) c hc

/-- The diagonal algebra is no factor, and its value in itself is infinite, although the identity
is an expectation with quasi-basis `1`. -/
theorem minimalIndex_diagonal_self :
    minimalIndex (DiagonalOperators.diagonal (Fin 2)) (DiagonalOperators.diagonal (Fin 2)) = ⊤ := by
  refine minimalIndex_eq_top_of_not_isFactor fun h => ?_
  have hp := DiagonalOperators.coordProj_mem_diagonal (ι := Fin 2) 0
  obtain ⟨c, hc⟩ := h.1 _ hp
    (mem_commutant_iff.2 fun x hx => DiagonalOperators.mul_comm_of_mem_diagonal hx hp)
  exact rankOne_ne_smul_one (DiagonalOperators.norm_single_one 0)
    (DiagonalOperators.norm_single_one 1) (by simp [lp.inner_single_left, lp.single_apply]) c hc

/-- On the zero space the value is infinite. -/
theorem minimalIndex_eq_top_of_subsingleton [Subsingleton H] (N M : VonNeumannAlgebra H) :
    minimalIndex N M = ⊤ :=
  iInf₂_eq_top.2 fun _ _ => kosakiIndex_eq_top_of_subsingleton

end VonNeumannAlgebra.MinimalIndexTests

end
