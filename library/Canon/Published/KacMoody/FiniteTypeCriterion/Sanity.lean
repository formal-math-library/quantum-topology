/-
Sanity checks for Vinberg's criterion for finite type.
-/
import Canon.Cluster.CartanCounterpart
import Canon.Published.KacMoody.FiniteTypeCriterion
import Canon.Published.KacMoody.FiniteTypeCriterion.Witnesses.PrincipalMinors
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sanity checks for Vinberg's criterion

* A generalized Cartan matrix satisfies the criterion exactly when it is a Cartan matrix of finite
  type, that is, when its principal minors are positive.
* The Cartan matrix of type `G₂` satisfies it; an affine matrix and an indefinite one do not.
* For a matrix with non-positive entries off the diagonal the criterion gives the other properties
  of Kac's list for finite type: the determinant does not vanish, and a vector with a non-negative
  image is non-negative.  The transpose satisfies the criterion too.
-/

namespace Published.KacMoody

open scoped Matrix

/-- Property. A generalized Cartan matrix satisfies Vinberg's criterion exactly when it is a Cartan
matrix of finite type. -/
theorem finiteTypeCriterion_iff_isFiniteTypeCartan {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℤ} (hA : A.IsCartanMatrix) :
    FiniteTypeCriterion (A.map (Int.cast : ℤ → ℝ)) ↔ A.IsFiniteTypeCartan := by
  rw [finiteTypeCriterion_iff_minors_pos
    fun i j hij => by simpa using hA.nonpos i j hij]
  have hdet : ∀ s : Finset I, ((A.map (Int.cast : ℤ → ℝ)).submatrix (fun i : s => (i : I))
      (fun i : s => (i : I))).det =
        ((A.submatrix (fun i : s => (i : I)) (fun i : s => (i : I))).det : ℤ) := fun s => by
    rw [Matrix.submatrix_map]
    exact (Int.cast_det _).symm
  simp only [hdet, Int.cast_pos]
  exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

/-- Property. The Cartan counterpart of a skew-symmetric matrix satisfies Vinberg's criterion
exactly when it is a Cartan matrix of finite type. -/
theorem finiteTypeCriterion_cartanCounterpart_iff {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} (hB : Bᵀ = -B) :
    FiniteTypeCriterion (B.cartanCounterpart.map (Int.cast : ℤ → ℝ)) ↔
      B.cartanCounterpart.IsFiniteTypeCartan := by
  refine finiteTypeCriterion_iff_isFiniteTypeCartan ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · simp [Matrix.cartanCounterpart]
  · simp [Matrix.cartanCounterpart, hij]
  · have : B j i = -B i j := by simpa using congrFun (congrFun hB i) j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [Matrix.cartanCounterpart, hij, hij.symm, this]

/-- Example. The Cartan matrix of type `G₂` satisfies the criterion. -/
theorem finiteTypeCriterion_gTwo : FiniteTypeCriterion !![(2 : ℝ), -1; -3, 2] :=
  ⟨![4, 7], fun i => by fin_cases i <;> norm_num,
    fun i => by fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- Counterexample. The generalized Cartan matrix of affine type with entries `2` and `-2` does not
satisfy the criterion. -/
theorem not_finiteTypeCriterion_affine : ¬ FiniteTypeCriterion !![(2 : ℝ), -2; -2, 2] := by
  rintro ⟨u, -, h⟩
  have h0 := h 0
  have h1 := h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

/-- Counterexample. The generalized Cartan matrix of indefinite type with entries `2` and `-3` does
not satisfy the criterion, although it sends the vector with the coordinates `-1` to one with
positive coordinates. -/
theorem not_finiteTypeCriterion_indefinite : ¬ FiniteTypeCriterion !![(2 : ℝ), -3; -3, 2] := by
  rintro ⟨u, hu, h⟩
  have h0 := h 0
  have h1 := h 1
  have hu0 := hu 0
  have hu1 := hu 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  linarith

/-- Value. A matrix of size one satisfies the criterion exactly when its entry is positive. -/
theorem finiteTypeCriterion_one_by_one (a : ℝ) : FiniteTypeCriterion !![a] ↔ 0 < a := by
  constructor
  · rintro ⟨u, hu, h⟩
    have h0 := h 0
    simp [Matrix.mulVec, dotProduct] at h0
    exact (mul_pos_iff_of_pos_right (hu 0)).1 h0
  · intro ha
    exact ⟨![1], fun i => by fin_cases i; norm_num, fun i => by
      fin_cases i; simpa [Matrix.mulVec, dotProduct] using ha⟩

/-- Property. A matrix with non-positive entries off the diagonal that satisfies the criterion has a
non-zero determinant. -/
theorem FiniteTypeCriterion.det_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (h : FiniteTypeCriterion A) (hA : ∀ i j, i ≠ j → A i j ≤ 0) : A.det ≠ 0 :=
  (h.det_pos hA).ne'

/-- Property. Let an indecomposable matrix with non-positive entries off the diagonal satisfy the
criterion.  If the image of a vector has no negative coordinate, then the vector is zero or all its
coordinates are positive. -/
theorem FiniteTypeCriterion.pos_or_eq_zero {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (h : FiniteTypeCriterion A) (hA : ∀ i j, i ≠ j → A i j ≤ 0)
    (hirr : ∀ s : Set I, s.Nonempty → sᶜ.Nonempty → ∃ i ∈ s, ∃ j ∉ s, A i j ≠ 0) {v : I → ℝ}
    (hv : ∀ i, 0 ≤ (A *ᵥ v) i) : (∀ i, 0 < v i) ∨ v = 0 := by
  have hv0 := h.nonneg_of_mulVec_nonneg hA hv
  by_contra hcon
  obtain ⟨hpos, hne⟩ := not_or.1 hcon
  obtain ⟨k, hk⟩ := not_forall.1 hpos
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi, j, hj, hij⟩ := hirr {i | v i = 0} ⟨k, le_antisymm (not_lt.1 hk) (hv0 k)⟩ ⟨l, hl⟩
  have hi : v i = 0 := hi
  have hneij : i ≠ j := fun h => hj (h ▸ hi)
  refine absurd (hv i) (not_le.2 ?_)
  refine Finset.sum_neg' (fun m _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rcases eq_or_ne i m with rfl | him
    · simp [hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (hA i m him) (hv0 m)
  · exact mul_neg_of_neg_of_pos ((hA i j hneij).lt_of_ne hij) ((hv0 j).lt_of_ne' hj)

/-- Property. A matrix with non-positive entries off the diagonal satisfies the criterion exactly
when its transpose does. -/
theorem finiteTypeCriterion_transpose {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) : FiniteTypeCriterion Aᵀ ↔ FiniteTypeCriterion A := by
  classical
  rw [finiteTypeCriterion_iff_minors_pos hA,
    finiteTypeCriterion_iff_minors_pos (A := Aᵀ) fun i j hij => hA j i hij.symm]
  refine forall_congr' fun s => ?_
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

end Published.KacMoody
