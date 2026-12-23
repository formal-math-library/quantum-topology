import Canon.Cluster.CartanCounterpart
import Canon.Cluster.SemifieldSeed
import Canon.RingTheory.ClusterAlgebra.MatrixType
import Canon.StandardForms.ClusterType.SignSkewSymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests of sign-skew-symmetric matrices
-/

namespace StandardForms.ClusterTypeSignTest

open StandardForms.ClusterType

variable {I : Type*} {B : Matrix I I ℤ}

/-- Examples of types `A₂` and `B₂`, the second not skew-symmetric. -/
theorem isSignSkewSymmetric_examples :
    IsSignSkewSymmetric (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsSignSkewSymmetric (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- One vanishing entry of a pair forces the other to vanish, and the diagonal is zero. -/
theorem not_isSignSkewSymmetric_examples :
    ¬ IsSignSkewSymmetric (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ IsSignSkewSymmetric (!![1] : Matrix (Fin 1) (Fin 1) ℤ) ∧
      ¬ IsSignSkewSymmetric (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨fun h => absurd (h 0 1) (by decide), fun h => absurd (h 0 0) (by decide),
    fun h => absurd (h 0 1) (by decide)⟩

/-- The diagonal vanishes. -/
theorem diag_eq_zero (h : IsSignSkewSymmetric B) (i : I) : B i i = 0 := by
  rcases h i i with ⟨h0, -⟩ | h0
  · exact h0
  · exact absurd h0 (mul_self_nonneg (B i i)).not_gt

/-- An entry is positive exactly when the opposite one is negative. -/
theorem pos_iff_neg (h : IsSignSkewSymmetric B) (i j : I) : 0 < B i j ↔ B j i < 0 := by
  rcases h i j with ⟨h0, h1⟩ | h0
  · simp [h0, h1]
  · constructor <;> intro hs <;> nlinarith

/-- Skew-symmetrizable matrices are sign-skew-symmetric. -/
theorem of_isSkewSymmetrizable (h : B.IsSkewSymmetrizable) : IsSignSkewSymmetric B := by
  intro i j
  obtain ⟨d, hd, h⟩ := h
  have e := h i j
  have hi := hd i
  have hj := hd j
  rcases lt_trichotomy (B i j) 0 with hs | hs | hs
  · exact .inr (mul_neg_of_neg_of_pos hs (by nlinarith))
  · refine .inl ⟨hs, ?_⟩
    rw [hs, mul_zero] at e
    exact (mul_eq_zero.1 (neg_eq_zero.1 e.symm)).resolve_left hj.ne'
  · exact .inr (mul_neg_of_pos_of_neg hs (by nlinarith))

/-- A cyclical matrix of rank three is sign-skew-symmetric but not skew-symmetrizable. -/
theorem exists_not_isSkewSymmetrizable :
    ∃ B : Matrix (Fin 3) (Fin 3) ℤ, IsSignSkewSymmetric B ∧ ¬ B.IsSkewSymmetrizable := by
  refine ⟨!![0, 1, -2; -1, 0, 1; 1, -1, 0], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨d, hd, h⟩
    have h01 := h 0 1
    have h12 := h 1 2
    have h02 := h 0 2
    simp at h01 h12 h02
    have := hd 0
    omega

/-- The Cartan counterpart of a sign-skew-symmetric matrix is a generalized Cartan matrix. -/
theorem isCartanMatrix_cartanCounterpart [DecidableEq I] (h : IsSignSkewSymmetric B) :
    B.cartanCounterpart.IsCartanMatrix := by
  have hz : ∀ i j, B i j = 0 → B j i = 0 := fun i j h0 => by
    rcases h i j with ⟨-, h1⟩ | h1
    · exact h1
    · simp [h0] at h1
  refine ⟨fun i => by simp [Matrix.cartanCounterpart], fun i j hij => ?_, fun i j => ?_⟩
  · simp [Matrix.cartanCounterpart, hij]
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · simpa [Matrix.cartanCounterpart, hij, hij.symm] using ⟨hz i j, hz j i⟩

/-- The notion is the library's auxiliary predicate of the same name. -/
theorem iff_matrix (B : Matrix I I ℤ) :
    IsSignSkewSymmetric B ↔ Matrix.IsSignSkewSymmetric B :=
  Iff.rfl

/-- The condition is symmetric in the two places and blind to a change of all signs: it passes to
the transpose and to the negative. -/
theorem isSignSkewSymmetric_transpose_neg (h : IsSignSkewSymmetric B) :
    IsSignSkewSymmetric B.transpose ∧ IsSignSkewSymmetric (-B) :=
  ⟨fun i j => h j i, fun i j => by simpa using h i j⟩

end StandardForms.ClusterTypeSignTest
