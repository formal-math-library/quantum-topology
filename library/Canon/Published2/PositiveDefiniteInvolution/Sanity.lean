import Canon.Algebra.Central.PositiveInvolution
import Canon.Published2.PositiveDefiniteInvolution
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests for positive definite involutions
-/

namespace Published2.PositiveDefiniteInvolutionTests

/-- The involution of a C*-algebra is positive definite. -/
theorem isPositiveDefiniteInvolution_cstar (A : Type*) [NonUnitalNormedRing A] [StarRing A]
    [CStarRing A] [PartialOrder A] [StarOrderedRing A] : IsPositiveDefiniteInvolution A :=
  fun _ a h i => CStarRing.star_mul_self_eq_zero_iff (a i) |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg (a i)).1 h i
      (Finset.mem_univ i))

/-- The trivial involution of a commutative ring is positive definite exactly when the ring is
formally real. -/
theorem isPositiveDefiniteInvolution_iff_isFormallyReal (R : Type*) [CommRing R] [StarRing R]
    [TrivialStar R] : IsPositiveDefiniteInvolution R ↔ IsFormallyReal R := by
  constructor
  · have h (s : R) (hs : IsSumNonzeroSq s) :
        ∃ (n : ℕ) (a : Fin (n + 1) → R), (∀ i, a i ≠ 0) ∧ ∑ i, a i * a i = s := by
      induction hs with
      | @sq a ha => exact ⟨0, fun _ => a, fun _ => ha, by simp⟩
      | @sq_add b s hb _ ih =>
        obtain ⟨n, a, ha, rfl⟩ := ih
        exact ⟨n + 1, Fin.cons b a, Fin.cases hb ha, by simp [Fin.sum_univ_succ (n := n + 1)]⟩
    refine fun hR => ⟨fun h0 => ?_⟩
    obtain ⟨n, a, ha, h1⟩ := h 0 h0
    exact ha 0 (hR (n + 1) a (by simpa using h1) 0)
  · have h (n : ℕ) (a : Fin n → R) (ha : ∃ i, a i ≠ 0) : IsSumNonzeroSq (∑ i, a i * a i) := by
      induction n with
      | zero => exact ha.choose.elim0
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        by_cases h0 : a 0 = 0
        · rw [h0, mul_zero, zero_add]
          obtain ⟨i, hi⟩ := ha
          exact ih _ (Fin.cases (fun h => absurd h0 h) (fun j h => ⟨j, h⟩) i hi)
        · by_cases h1 : ∃ i : Fin n, a i.succ ≠ 0
          · exact .sq_add h0 (ih _ h1)
          · push Not at h1
            simpa [h1] using IsSumNonzeroSq.sq h0
    intro hR n a ha
    by_contra h0
    push Not at h0
    have h1 := h n a h0
    rw [show ∑ i, a i * a i = 0 by simpa using ha] at h1
    exact hR.not_isSumNonzeroSq_zero h1

/-- The identity is no positive definite involution of the complex numbers, for `1 ^ 2 + i ^ 2` is
zero. -/
theorem not_isPositiveDefiniteInvolution_complex :
    ¬ @IsPositiveDefiniteInvolution ℂ _ starRingOfComm := fun h => by
  let _ : StarRing ℂ := starRingOfComm
  have h1 := h 2 ![1, Complex.I] (by
    rw [Fin.sum_univ_two]
    change (1 : ℂ) * 1 + Complex.I * Complex.I = 0
    simp) 0
  simp at h1

/-- An involution is positive definite exactly when the conjugate transposition of matrices of any
size is proper. -/
theorem isPositiveDefiniteInvolution_iff_matrix (A : Type*) [Ring A] [StarRing A] :
    IsPositiveDefiniteInvolution A ↔
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) A), M.conjTranspose * M = 0 → M = 0 := by
  refine ⟨fun h n M hM => ?_, fun h n a ha i => ?_⟩
  · ext i j
    exact h n (fun i => M i j) (congrFun (congrFun hM j) j) i
  · exact congrFun (congrFun (h n (fun i _ => a i) (by ext; exact ha)) i) i

/-- A positive involution of an algebra over an ordered field is positive definite. -/
theorem isPositiveDefiniteInvolution_of_isPositiveInvolution (k B : Type*) [CommRing k]
    [PartialOrder k] [IsOrderedRing k] [Ring B] [Algebra k B] [StarRing B]
    (h : IsPositiveInvolution k B) : IsPositiveDefiniteInvolution B := by
  intro n a ha i
  by_contra hi
  have h0 (i : Fin n) : 0 ≤ LinearMap.trace k B (LinearMap.mulLeft k (star (a i) * a i)) := by
    by_cases h1 : a i = 0
    · simp [h1]
    · exact (h.2 _ h1).le
  refine (Finset.sum_pos' (fun i _ => h0 i) ⟨i, Finset.mem_univ i, h.2 _ hi⟩).ne' ?_
  rw [← map_sum]
  change LinearMap.trace k B (∑ i, LinearMap.mul k B (star (a i) * a i)) = 0
  rw [← map_sum, ha, map_zero, map_zero]

end Published2.PositiveDefiniteInvolutionTests
