import Canon.Cluster.CoordinateSequence
import Canon.Cluster.ExchangeMatrix
import Canon.Published.Cluster.CVectorMutation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the mutation of c-vectors

* The rule for a row of nonnegative and for one of nonpositive entries.
* Exchange matrix and c-vectors together mutate as one extended exchange matrix, and mutating twice
  at the same place changes nothing.
* The c-vectors of type `B₂` after one mutation and of type `A₂` along a pentagon of mutations.
* Starting from the identity matrix, the rule gives the c-vectors of every sequence of mutations.
-/

namespace Published.Cluster.CVectorMutationSanity

open _root_.Cluster

/-- The product that a row gains, written as in the mutation of an exchange matrix. -/
theorem max_sign_mul (b c : ℤ) : max (c.sign * b) 0 * c = (|c| * b + c * |b|) / 2 := by
  have h2 (x : ℤ) : (x + x) / 2 = x := by omega
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [Int.sign_eq_neg_one_of_neg hc, abs_of_neg hc, neg_one_mul]
    rcases le_total b 0 with hb | hb
    · rw [max_eq_left (neg_nonneg.2 hb), abs_of_nonpos hb, neg_mul, neg_mul, mul_neg, h2, mul_comm]
    · rw [max_eq_right (neg_nonpos.2 hb), abs_of_nonneg hb, neg_mul, neg_add_cancel, zero_mul,
        Int.zero_ediv]
  · simp
  · rw [Int.sign_eq_one_of_pos hc, abs_of_pos hc, one_mul]
    rcases le_total b 0 with hb | hb
    · rw [max_eq_right hb, abs_of_nonpos hb, mul_neg, add_neg_cancel, zero_mul, Int.zero_ediv]
    · rw [max_eq_left hb, abs_of_nonneg hb, h2, mul_comm]

/-- The same product, written as in the mutation of the exchange function of a seed. -/
theorem cast_div_two (b c : ℤ) :
    (((|c| * b + c * |b|) / 2 : ℤ) : ℚ) = if 0 < (b : ℚ) * c then |(b : ℚ)| * c else 0 := by
  rw [← max_sign_mul]
  norm_cast
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [Int.sign_eq_neg_one_of_neg hc, neg_one_mul]
    split_ifs with h
    · have hb := neg_of_mul_pos_left h hc.le
      rw [max_eq_left (neg_nonneg.2 hb.le), abs_of_neg hb]
    · rw [max_eq_right (neg_nonpos.2 (not_lt.1 fun hb => h (mul_pos_of_neg_of_neg hb hc))),
        zero_mul]
  · simp
  · rw [Int.sign_eq_one_of_pos hc, one_mul]
    split_ifs with h
    · have hb := pos_of_mul_pos_left h hc.le
      rw [max_eq_left hb.le, abs_of_pos hb]
    · rw [max_eq_right (not_lt.1 fun hb => h (mul_pos hb hc)), zero_mul]

section Rule

variable {I J : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (C : Matrix I J ℤ) {k : I}

/-- The row `k` changes sign. -/
theorem mutateCVectors_self : mutateCVectors ε C k k = -C k := by
  ext j
  simp [mutateCVectors]

/-- If the entries of the row `k` are nonnegative, then the row `i` gains `max ε_ik 0` times the
row `k`. -/
theorem mutateCVectors_of_nonneg (h : 0 ≤ C k) {i : I} (hi : i ≠ k) :
    mutateCVectors ε C k i = C i + max (ε i k) 0 • C k := by
  ext j
  rcases (h j).eq_or_lt with h0 | h0
  · simp [mutateCVectors, hi, ← h0]
  · simp [mutateCVectors, hi, Int.sign_eq_one_of_pos h0]

/-- If the entries of the row `k` are nonpositive, then the row `i` gains `max (-ε_ik) 0` times the
row `k`. -/
theorem mutateCVectors_of_nonpos (h : C k ≤ 0) {i : I} (hi : i ≠ k) :
    mutateCVectors ε C k i = C i + max (-ε i k) 0 • C k := by
  ext j
  rcases (h j).eq_or_lt with h0 | h0
  · simp [mutateCVectors, hi, h0]
  · simp [mutateCVectors, hi, Int.sign_eq_neg_one_of_neg h0]

/-- The exchange matrix and the c-vectors below it, both transposed, mutate as one extended exchange
matrix. -/
theorem fromRows_mutateCVectors [DecidableEq J] :
    Matrix.fromRows (matrixMutation id ε.transpose k) (mutateCVectors ε C k).transpose =
      matrixMutation Sum.inl (Matrix.fromRows ε.transpose C.transpose) k := by
  ext j i
  rcases j with j | j
  · simp [matrixMutation]
  · by_cases hi : i = k
    · simp [matrixMutation, mutateCVectors, hi]
    · simp [matrixMutation, mutateCVectors, hi, max_sign_mul]

/-- A second mutation at the same place restores the c-vectors. -/
theorem mutateCVectors_mutateCVectors :
    mutateCVectors (matrixMutation id ε k) (mutateCVectors ε C k) k = C := by
  ext i j
  by_cases hi : i = k
  · simp [mutateCVectors, hi]
  · simp [mutateCVectors, hi, matrixMutation]

end Rule

/-- One mutation in type `B₂`: at a row of positive entries the other row gains a multiple of it
when the entry of the exchange matrix is positive, and at a row of negative entries when that entry
is negative. -/
theorem mutateCVectors_values :
    mutateCVectors !![0, -2; 1, 0] !![1, 0; 0, 1] 0 = !![-1, 0; 1, 1] ∧
      mutateCVectors !![0, -2; 1, 0] !![1, 0; 0, 1] 1 = !![1, 0; 0, -1] ∧
      mutateCVectors !![0, -2; 1, 0] !![-1, 0; 0, -1] 0 = !![1, 0; 0, -1] ∧
      mutateCVectors !![0, -2; 1, 0] !![-1, 0; 0, -1] 1 = !![-1, -2; 0, 1] := by
  decide

/-- The exchange matrix and the c-vectors after a sequence of mutations of the seed with the
exchange matrix `ε`, whose own c-vectors are the unit vectors. -/
def after {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (ks : List I) :
    Matrix I I ℤ × Matrix I I ℤ :=
  ks.foldl (fun s k => (matrixMutation id s.1 k, mutateCVectors s.1 s.2 k)) (ε, 1)

/-- The c-vectors of type `A₂`: five mutations in turn exchange the two unit vectors. -/
theorem after_pentagon :
    (after !![0, -1; 1, 0] [0]).2 = !![-1, 0; 1, 1] ∧
      (after !![0, -1; 1, 0] [0, 1]).2 = !![0, 1; -1, -1] ∧
      (after !![0, -1; 1, 0] [0, 1, 0]).2 = !![0, -1; -1, 0] ∧
      (after !![0, -1; 1, 0] [0, 1, 0, 1]).2 = !![0, -1; 1, 0] ∧
      (after !![0, -1; 1, 0] [0, 1, 0, 1, 0]).2 = !![0, 1; 1, 0] := by
  decide

/-- For every sequence of mutations, the rows that the rule gives are the c-vectors
`Cluster.cVectors` of the vertices. -/
theorem cVectors_eq {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (ks : List I) :
    cVectors (fun i j => (ε i j : ℚ)) ks = (after ε ks).2 := by
  have key : ∀ (ks : List I) (s : Matrix I I ℤ × Matrix I I ℤ) (e : I ⊕ I → I ⊕ I → ℚ),
      (∀ a b, e (.inl a) (.inl b) = s.1 a b) → (∀ a b, e (.inl a) (.inr b) = s.2 a b) →
      ∀ a b, mutatedExchange e (ks.map .inl) (.inl a) (.inr b) =
        (ks.foldl (fun s k => (matrixMutation id s.1 k, mutateCVectors s.1 s.2 k)) s).2 a b := by
    intro ks
    induction ks with
    | nil => exact fun s e _ h2 => h2
    | cons k ks ih =>
      intro s e h1 h2
      refine ih _ _ (fun a b => ?_) fun a b => ?_
      · by_cases h : a = k ∨ b = k
        · simp [CoordinateSeed.mutateExchange, matrixMutation, h, h1]
        · have hs : |s.1 a k| * s.1 k b + s.1 a k * |s.1 k b| =
              |s.1 k b| * s.1 a k + s.1 k b * |s.1 a k| := by ring
          simp only [CoordinateSeed.mutateExchange, matrixMutation, Matrix.of_apply, id_eq, h1,
            Sum.inl.injEq, if_neg h, Int.cast_add, hs, cast_div_two]
          split_ifs <;> simp
      · by_cases h : a = k
        · simp [CoordinateSeed.mutateExchange, mutateCVectors, h, h2]
        · simp only [CoordinateSeed.mutateExchange, mutateCVectors, Matrix.of_apply, h1, h2,
            Sum.inl.injEq, reduceCtorEq, or_false, if_neg h, Int.cast_add, max_sign_mul,
            cast_div_two]
          split_ifs <;> simp
  ext i j
  rw [cVectors, after, key ks (ε, 1) _ (fun _ _ => rfl), Int.floor_intCast]
  intro a b
  simp [principalExtension, Matrix.one_apply]

end Published.Cluster.CVectorMutationSanity
