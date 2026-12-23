import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Links3.Lie.RootVectorMatrix
import Canon.Published3.Lie.RootVectorMatrix
import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic.LinearCombination

/-!
# Tests for root vectors of the classical Lie algebras

The matrices lie in the Lie algebras, those of Mathlib for `so (2 n)` and `sp (2 n)`, and they are
common eigenvectors of the diagonal matrices, with the difference of two weights as eigenvalue.  The
generators `E i` of the vector representation of a quantum group are such matrices, except the last.
-/

namespace Published3.RootVectorMatrixSanity

open Matrix

variable {R : Type*} [CommRing R]

/-- The sign of the place `x` in the form of the Lie algebra: in the symplectic series the two
halves of the basis have opposite signs. -/
def formSign (S : ClassicalSeries) (n x : ℕ) : R :=
  if S = .C ∧ n ≤ x then -1 else 1

/-- The matrix of the form of the Lie algebra, which pairs opposite places. -/
def formMatrix (R : Type*) [CommRing R] (S : ClassicalSeries) (n : ℕ) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) R :=
  of fun x y => if (y : ℕ) = oppositePlace n x then formSign S n x else 0

/-- The opposite place as a place. -/
theorem exists_opposite {S : ClassicalSeries} (hS : S ≠ .A) {n : ℕ} (x : Fin (S.dim n)) :
    ∃ x' : Fin (S.dim n), (x' : ℕ) = oppositePlace n x ∧ (x : ℕ) = oppositePlace n x' := by
  have h := x.isLt
  have := ClassicalSeries.dim_eq_two_mul_or hS n
  refine ⟨⟨oppositePlace n x, ?_⟩, rfl, ?_⟩ <;> simp only [oppositePlace] <;> split_ifs <;> omega

/-- The sign of the second matrix unit in the symplectic series. -/
theorem formSign_mul {n a b : ℕ} :
    (if ¬ (a < n ↔ b < n) then -1 else 1 : R) = formSign .C n a * formSign .C n b := by
  simp only [formSign, true_and, ← not_lt]
  by_cases ha : a < n <;> by_cases hb : b < n <;> simp [ha, hb]

/-- The entries at opposite places agree up to a sign. -/
theorem rootVectorMatrix_skew {S : ClassicalSeries} (hS : S ≠ .A) {n : ℕ} (a b : Fin (S.dim n))
    {x y x' y' : Fin (S.dim n)} (hx : (x' : ℕ) = oppositePlace n x)
    (hy : (y' : ℕ) = oppositePlace n y) :
    formSign S n y' * rootVectorMatrix R S n a b x y' =
      -(formSign S n x * rootVectorMatrix R S n a b y x') := by
  have opp : ∀ z : Fin (S.dim n), oppositePlace n (oppositePlace n z) = z := fun z => by
    obtain ⟨z', h, h'⟩ := exists_opposite hS z
    rw [← h, ← h']
  have h1 : ∀ x y : Fin (S.dim n), (x : ℕ) = oppositePlace n b ∧
      oppositePlace n y = oppositePlace n a ↔ (y : ℕ) = a ∧ oppositePlace n x = b := fun x y =>
    and_comm.trans (and_congr ⟨fun h => by rw [← opp y, h, opp], fun h => by rw [h]⟩
      ⟨fun h => by rw [h, opp], fun h => by rw [← h, opp]⟩)
  rw [rootVectorMatrix_apply, rootVectorMatrix_apply, hx, hy]
  simp only [h1, hS, false_or]
  by_cases hC : S = .C
  · subst hC
    have hs : ∀ z : Fin (ClassicalSeries.C.dim n),
        (formSign .C n (oppositePlace n z) : R) = -formSign .C n z := fun z => by
      have hz : (z : ℕ) < 2 * n := z.isLt
      simp only [formSign, oppositePlace, true_and]
      split_ifs <;> first | omega | simp
    have hs2 : ∀ z : ℕ, (formSign .C n z * formSign .C n z : R) = 1 := fun z => by
      simp only [formSign]
      split_ifs <;> simp
    simp only [true_and, formSign_mul, hs]
    by_cases hP : (x : ℕ) = a ∧ oppositePlace n y = b <;>
      by_cases hQ : (y : ℕ) = a ∧ oppositePlace n x = b
    · rw [if_pos hP, if_pos hQ, if_pos (by rw [← hP.2, hQ.1]), hP.1, hQ.1]
      ring
    · have hb : (b : ℕ) ≠ oppositePlace n a := fun h =>
        hQ ⟨by rw [← opp y, hP.2, h, opp], by rw [hP.1, h]⟩
      rw [if_pos hP, if_neg hQ, if_neg hb, ← hs, hP.1, hP.2]
      linear_combination -formSign .C n b * hs2 a
    · have hb : (b : ℕ) ≠ oppositePlace n a := fun h =>
        hP ⟨by rw [← opp x, hQ.2, h, opp], by rw [hQ.1, h]⟩
      have h2 : (formSign .C n x : R) = -formSign .C n b := by rw [← hQ.2, hs, neg_neg]
      rw [if_neg hP, if_pos hQ, if_neg hb, h2, hQ.1]
      linear_combination formSign .C n b * hs2 a
    · rw [if_neg hP, if_neg hQ]
      ring
  · simp only [formSign, hC, false_and, if_false, one_mul]
    ring

/-- Property. In the orthogonal and symplectic series the matrices lie in the Lie algebra of the
form `B`: they satisfy `x B + B xᵀ = 0`. -/
theorem mul_formMatrix_add {S : ClassicalSeries} (hS : S ≠ .A) {n : ℕ} (a b : Fin (S.dim n)) :
    rootVectorMatrix R S n a b * formMatrix R S n +
      formMatrix R S n * (rootVectorMatrix R S n a b)ᵀ = 0 := by
  ext x y
  obtain ⟨x', hx, hx'⟩ := exists_opposite hS x
  obtain ⟨y', hy, hy'⟩ := exists_opposite hS y
  have h1 : (rootVectorMatrix R S n a b * formMatrix R S n) x y =
      formSign S n y' * rootVectorMatrix R S n a b x y' := by
    rw [mul_apply, Finset.sum_eq_single y' (fun z _ hz => ?_) (by simp), formMatrix, of_apply,
      if_pos hy', mul_comm]
    obtain ⟨z', hz1, hz2⟩ := exists_opposite hS z
    rw [formMatrix, of_apply, if_neg fun h => hz (Fin.ext ?_), mul_zero]
    rw [hy, h, ← hz1, ← hz2]
  have h2 : (formMatrix R S n * (rootVectorMatrix R S n a b)ᵀ) x y =
      formSign S n x * rootVectorMatrix R S n a b y x' := by
    rw [mul_apply, Finset.sum_eq_single x' (fun z _ hz => ?_) (by simp), formMatrix, of_apply,
      if_pos hx, transpose_apply]
    rw [formMatrix, of_apply, if_neg fun h => hz (Fin.ext (h.trans hx.symm)), zero_mul]
  rw [Matrix.add_apply, h1, h2, rootVectorMatrix_skew hS a b hx hy, neg_add_cancel,
    Matrix.zero_apply]

/-- The places of `so (2 n)` and `sp (2 n)` as two copies of `n` places. -/
def twoHalves (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- The places `i` of the two halves are opposite to each other. -/
theorem coe_twoHalves_swap {n : ℕ} (x : Fin n ⊕ Fin n) :
    (twoHalves n x.swap : ℕ) = oppositePlace n (twoHalves n x) := by
  rcases x with i | i
  · change n + (i : ℕ) = _
    exact (if_pos i.2).symm
  · change (i : ℕ) = oppositePlace n (n + i)
    rw [oppositePlace, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

/-- Link. In type `D` the matrices lie in the orthogonal Lie algebra of Mathlib, of the form that
pairs `i` with `n + i`. -/
theorem mem_typeD {n : ℕ} (a b : Fin (ClassicalSeries.D.dim n)) :
    (rootVectorMatrix R .D n a b).submatrix (twoHalves n) (twoHalves n) ∈
      LieAlgebra.Orthogonal.typeD (Fin n) R := by
  rw [LieAlgebra.Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext (i | i) (j | j) <;>
    simp [LieAlgebra.Orthogonal.JD, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  all_goals
    refine (one_mul _).symm.trans ((rootVectorMatrix_skew (S := .D) (by simp) a b ?_ ?_).trans
      (congrArg Neg.neg (one_mul _)))
    all_goals first | exact coe_twoHalves_swap (.inl _) | exact coe_twoHalves_swap (.inr _)

/-- The signs of the two halves in the symplectic form. -/
theorem formSign_twoHalves {n : ℕ} (x : Fin n ⊕ Fin n) :
    formSign .C n (twoHalves n x) = (if x.isRight then -1 else 1 : R) := by
  rcases x with i | i
  · exact if_neg fun h => h.2.not_gt i.2
  · exact if_pos ⟨rfl, Nat.le_add_right n i⟩

/-- Link. In type `C` the matrices lie in the symplectic Lie algebra of Mathlib. -/
theorem mem_sp {n : ℕ} (a b : Fin (ClassicalSeries.C.dim n)) :
    (rootVectorMatrix R .C n a b).submatrix (twoHalves n) (twoHalves n) ∈
      LieAlgebra.Symplectic.sp (Fin n) R := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext (i | i) (j | j) <;>
    simp [Matrix.J, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  all_goals
    have h := fun x y => rootVectorMatrix_skew (R := R) (S := .C) (by simp) a b
      (coe_twoHalves_swap x) (coe_twoHalves_swap y)
    simp only [formSign_twoHalves] at h
  · have := h (.inr j) (.inr i)
    simp at this
    exact this
  · have := h (.inl j) (.inr i)
    simp at this
    exact neg_eq_iff_eq_neg.2 this
  · have := h (.inr j) (.inl i)
    simp at this
    exact neg_eq_iff_eq_neg.1 this
  · have := h (.inl j) (.inl i)
    simp at this
    exact this

/-- Property. The matrices are eigenvectors of the diagonal matrices, in the series with a form of
those with opposite entries at opposite places: the eigenvalue is the difference of the entries at
`a` and `b`. -/
theorem diagonal_mul_sub {S : ClassicalSeries} {n : ℕ} (x : Fin (S.dim n) → R)
    (hx : S ≠ .A → ∀ c c' : Fin (S.dim n), (c' : ℕ) = oppositePlace n c → x c' = -x c)
    (a b : Fin (S.dim n)) :
    diagonal x * rootVectorMatrix R S n a b - rootVectorMatrix R S n a b * diagonal x =
      (x a - x b) • rootVectorMatrix R S n a b := by
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, rootVectorMatrix_apply,
    smul_eq_mul]
  by_cases h1 : (i : ℕ) = a ∧ (j : ℕ) = b
  · rw [Fin.ext h1.1, Fin.ext h1.2]
    ring
  by_cases hS : S = .A
  · rw [if_neg h1, if_pos (.inl hS), zero_mul]
    ring
  by_cases h2 : (i : ℕ) = oppositePlace n b ∧ (j : ℕ) = oppositePlace n a
  · rw [hx hS _ _ h2.1, hx hS _ _ h2.2]
    ring
  · rw [if_neg h1, if_neg h2]
    ring

/-- Property. The entry of a root vector at its places is `1`. -/
theorem apply_self {S : ClassicalSeries} {n : ℕ} {a b : Fin (S.dim n)}
    (h : S ≠ .C → (b : ℕ) ≠ oppositePlace n a) : rootVectorMatrix R S n a b a b = 1 := by
  rw [rootVectorMatrix_apply, if_pos ⟨rfl, rfl⟩]
  by_cases hb : (b : ℕ) = oppositePlace n a
  · rw [if_pos (.inr ⟨not_imp_comm.1 h (not_not.2 hb), hb⟩), zero_mul, sub_zero]
  · simp [hb]

/-- Values. The root vectors of `2 e 0` in `sp 2`, of `e 0` in `so 3` and of `e 0 + e 1` in `sp 4`
and in `so 4`. -/
theorem values :
    (rootVectorMatrix ℤ .C 1 (0 : Fin 2) (1 : Fin 2)).submatrix (fun i : Fin 2 => i)
      (fun i : Fin 2 => i) = !![0, 1; 0, 0] ∧
    (rootVectorMatrix ℤ .B 1 (0 : Fin 3) (2 : Fin 3)).submatrix (fun i : Fin 3 => i)
      (fun i : Fin 3 => i) = !![0, 0, 1; 0, 0, 0; 0, -1, 0] ∧
    (rootVectorMatrix ℤ .C 2 (0 : Fin 4) (3 : Fin 4)).submatrix (fun i : Fin 4 => i)
      (fun i : Fin 4 => i) = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
    (rootVectorMatrix ℤ .D 2 (0 : Fin 4) (3 : Fin 4)).submatrix (fun i : Fin 4 => i)
      (fun i : Fin 4 => i) = !![0, 0, 0, 1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  decide

/-- Non-example. In `so 2` there is no root at the two opposite places: the matrix is zero. -/
theorem rootVectorMatrix_D_one : rootVectorMatrix ℤ .D 1 (0 : Fin 2) (1 : Fin 2) = 0 := by
  decide

/-- Link. In the vector representation of a quantum group of type `B`, `C` or `D`, whose basis is
ordered by the weights from the lowest one up, a generator `E i` other than the last is the root
vector at the places of the weights `-e (i + 1)` and `-e i`. -/
theorem vectorE_eq {k : Type*} [Field k] {S : ClassicalSeries} (hS : S ≠ .A) {n : ℕ} (t : kˣ)
    (i : Fin (S.rank n)) (hi : (i : ℕ) + 1 < n) {a b : Fin (S.dim n)} (ha : (a : ℕ) = n + (i + 1))
    (hb : (b : ℕ) = n + i) :
    S.vectorE n t i = (rootVectorMatrix k S n a b).submatrix (fun x => placeByWeight S n x.rev)
      fun x => placeByWeight S n x.rev := by
  have hN := ClassicalSeries.dim_eq_two_mul_or hS n
  have h1 : ∀ x : Fin (S.dim n), ∀ l < n, (placeByWeight S n x.rev : ℕ) = n + l ↔ (x : ℕ) = l := by
    intro x l hl
    have := x.isLt
    simp only [placeByWeight, Fin.val_rev]
    split_ifs <;> omega
  have h2 : ∀ x : Fin (S.dim n), ∀ l < n, (placeByWeight S n x.rev : ℕ) = l ↔
      (x : ℕ) = S.dim n - 1 - l := by
    intro x l hl
    have := x.isLt
    simp only [placeByWeight, Fin.val_rev]
    split_ifs <;> omega
  have h3 : ∀ l < n, oppositePlace n (n + l) = l := fun l hl => by
    rw [oppositePlace, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have h4 : S.dim n - 2 - i = S.dim n - 1 - (i + 1) := by omega
  have hi' : (i : ℕ) < n := Nat.lt_of_succ_lt hi
  have h5 : (b : ℕ) ≠ oppositePlace n a := by
    rw [ha, hb, h3 _ hi]
    omega
  have h6 : (a : ℕ) < n ↔ (b : ℕ) < n := by omega
  ext x y
  rw [submatrix_apply, rootVectorMatrix_apply]
  simp only [hS, h5, h6, false_or, and_false, not_true_eq_false, if_false, one_mul]
  simp only [ha, hb, h3 _ hi, h3 _ hi', h1 _ _ hi, h1 _ _ hi', h2 _ _ hi, h2 _ _ hi']
  simp only [ClassicalSeries.vectorE, hi, hS, if_true, if_false, ClassicalSeries.unitAt,
    Matrix.sub_apply, of_apply, h4]

end Published3.RootVectorMatrixSanity
