/-
Tests for `Canon.Published2.CounterDiagonal.Decomposition`.
-/
import Canon.Published2.CounterDiagonal.Decomposition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the counter-diagonal form of a generic matrix

* A generic matrix `A` has a counter-diagonal form `x⁻¹ * A * y`, with upper triangular matrices
  `x` and `y` that have ones on the diagonal, and `x = leftFactor A` is the only one.
* For `A = g⁻¹ * h` the columns of `g * x` are the projections of those of `g` to the flag of `h`,
  and they span the lines in which the flags of `g` and `h` meet.
* Examples of size two and three.
-/

namespace Published2.CounterDiagonal.Sanity

variable {K : Type*} [Field K] {n : ℕ}

/-- The part of `A` in its lower left corner, with the first `n - j` columns. -/
def corner (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : Matrix (Fin (n - j)) (Fin (n - j)) K :=
  A.submatrix (fun r : Fin (n - j) => ⟨j + r, by omega⟩) (Fin.castLE (n.sub_le j))

/-- The coefficients of the columns of `leftFactor A` with respect to those of `A`. -/
def coeff (A : Matrix (Fin n) (Fin n) K) (c j : Fin n) : K :=
  if h : (c : ℕ) < n - j then
    (corner A j).adjugate ⟨c, h⟩ ⟨0, by omega⟩ / (corner A j).det
  else 0

/-- A sum of which only the first `m` terms are not zero. -/
theorem sum_castLE {m : ℕ} (h : m ≤ n) (f : Fin m → K) (g : Fin n → K)
    (h0 : ∀ c : Fin n, m ≤ c → g c = 0) (h1 : ∀ c, g (Fin.castLE h c) = f c) :
    ∑ c, g c = ∑ c, f c :=
  (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) f g
    (fun c hc => h0 c <| not_lt.1 fun hlt => hc ⟨⟨c, hlt⟩, rfl⟩) fun c => (h1 c).symm).symm

/-- The columns of `leftFactor A` are combinations of the leading columns of `A`. -/
theorem leftFactor_eq_mul (A : Matrix (Fin n) (Fin n) K) :
    leftFactor A = A * Matrix.of (coeff A) := by
  ext i j
  have hj : 0 < n - j := by omega
  rw [Matrix.mul_apply, sum_castLE (n.sub_le j) (fun c => A i (Fin.castLE (n.sub_le j) c) *
    ((corner A j).adjugate c ⟨0, hj⟩ / (corner A j).det))]
  · rw [leftFactor, Matrix.of_apply, Matrix.det_eq_sum_mul_adjugate_row (A.submatrix
      (fun r : Fin (n - j) => if (r : ℕ) = 0 then i else ⟨j + r, by omega⟩)
      (Fin.castLE (n.sub_le j))) ⟨0, hj⟩, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_div_assoc, Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 3
    ext r s
    by_cases hr : r = ⟨0, hj⟩
    · subst hr
      simp
    · have : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
      simp [hr, this, corner]
  · intro c hc
    simp [coeff, not_lt.2 hc]
  · intro c
    simp [coeff]

/-- For a generic matrix `leftFactor A` is upper triangular. -/
theorem isUpperTriangular_leftFactor (A : Matrix (Fin n) (Fin n) K) :
    (leftFactor A).IsUpperTriangular := by
  intro i j (hij : j < i)
  have hij' : (j : ℕ) < i := hij
  rw [leftFactor, Matrix.of_apply, div_eq_zero_iff]
  refine .inl (Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨i - j, by omega⟩) ?_ ?_)
  · simp only [ne_eq, Fin.mk.injEq]
    omega
  · ext c
    have h1 : ((i : ℕ) - j) ≠ 0 := by omega
    have h2 : (j : ℕ) + (i - j) = i := by omega
    simp [h1, h2]

/-- For a generic matrix `leftFactor A` has ones on the diagonal. -/
theorem leftFactor_self {A : Matrix (Fin n) (Fin n) K} (hA : IsGeneric A) (j : Fin n) :
    leftFactor A j j = 1 := by
  rw [leftFactor, Matrix.of_apply]
  have : (fun r : Fin (n - j) => if (r : ℕ) = 0 then j else ⟨j + r, by omega⟩) =
      fun r : Fin (n - j) => ⟨j + r, by omega⟩ := by
    funext r
    split_ifs with h
    · exact Fin.ext (by simp [h])
    · rfl
  rw [this, div_self (hA j)]

/-- A combination of the first `n - j` columns of a generic matrix is zero if its entries from the
row `j` on are. -/
theorem eq_zero_of_mulVec {A : Matrix (Fin n) (Fin n) K} (hA : IsGeneric A) (j : Fin n)
    {v : Fin n → K} (h0 : ∀ c : Fin n, n - j ≤ c → v c = 0)
    (h1 : ∀ i, j ≤ i → A.mulVec v i = 0) : v = 0 := by
  have : (fun c => v (Fin.castLE (n.sub_le j) c)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (hA j) (funext fun r => ?_)
    have := h1 ⟨j + r, by omega⟩ (Fin.le_def.2 (Nat.le_add_right _ _))
    rw [Matrix.mulVec, dotProduct, sum_castLE (n.sub_le j) _ _ _ fun c => rfl] at this
    · exact this
    · intro c hc
      rw [h0 c hc, mul_zero]
  ext c
  by_cases hc : n - j ≤ c
  · exact h0 c hc
  · exact congrFun this ⟨c, not_le.1 hc⟩

/-- The column `j` of `leftFactor A` is the only combination of the first `n - j` columns of `A`
with the entry `1` in the row `j` and zeros below. -/
theorem mulVec_eq_leftFactor {A : Matrix (Fin n) (Fin n) K} (hA : IsGeneric A) (j : Fin n)
    {v : Fin n → K} (h0 : ∀ c : Fin n, n - j ≤ c → v c = 0)
    (h1 : ∀ i, j < i → A.mulVec v i = 0) (h2 : A.mulVec v j = 1) (i : Fin n) :
    A.mulVec v i = leftFactor A i j := by
  have hx : ∀ i, A.mulVec (fun c => coeff A c j) i = leftFactor A i j := fun i => by
    rw [leftFactor_eq_mul]
    rfl
  have : v - (fun c => coeff A c j) = 0 := by
    refine eq_zero_of_mulVec hA j (fun c hc => ?_) fun i hi => ?_
    · simp [h0 c hc, coeff, not_lt.2 hc]
    · rw [Matrix.mulVec_sub, Pi.sub_apply, hx]
      rcases hi.eq_or_lt with rfl | hi
      · rw [h2, leftFactor_self hA, sub_self]
      · rw [h1 i hi, isUpperTriangular_leftFactor A hi, sub_self]
  rw [sub_eq_zero.1 this, hx]

/-- A generic matrix `A` has a counter-diagonal form `q`, that is `A * y = x * q` for the matrix
`x = leftFactor A` and an upper triangular matrix `y` with ones on the diagonal. -/
theorem exists_isCounterDiagonal {A : Matrix (Fin n) (Fin n) K} (hA : IsGeneric A) :
    ∃ y q : Matrix (Fin n) (Fin n) K, y.IsUpperTriangular ∧ (∀ i, y i i = 1) ∧
      IsCounterDiagonal q ∧ A * y = leftFactor A * q := by
  have h0 : ∀ c j : Fin n, j.rev < c → coeff A c j = 0 := fun c j hc => by
    rw [coeff, dif_neg]
    rw [Fin.lt_def, Fin.val_rev] at hc
    omega
  have hne : ∀ j : Fin n, coeff A j j.rev ≠ 0 := by
    have hW : ((Matrix.of (coeff A)).submatrix id Fin.revPerm).IsUpperTriangular :=
      fun i j (hij : j < i) => h0 _ _ (by simpa using hij)
    have hdet : (leftFactor A).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_leftFactor A)]
      exact Finset.prod_eq_one fun i _ => leftFactor_self hA i
    have : ((Matrix.of (coeff A)).submatrix id Fin.revPerm).det ≠ 0 := by
      rw [Matrix.det_permute']
      refine mul_ne_zero (by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;>
          simp [h]) ?_
      rw [leftFactor_eq_mul, Matrix.det_mul] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    rw [Matrix.det_of_isUpperTriangular hW, Finset.prod_ne_zero_iff] at this
    exact fun j => this j (Finset.mem_univ j)
  let q : Matrix (Fin n) (Fin n) K := .of fun i j => if j = i.rev then (coeff A j i)⁻¹ else 0
  have hq : ∀ c j, (Matrix.of (coeff A) * q) c j = coeff A c j.rev * (coeff A j j.rev)⁻¹ := by
    intro c j
    rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
    · simp [q]
    · intro i _ hi
      have : j ≠ i.rev := fun h => hi (by rw [h, Fin.rev_rev])
      simp [q, this]
    · simp
  refine ⟨Matrix.of (coeff A) * q, q, fun i j (hij : j < i) => ?_, fun i => ?_, fun i j hij => ?_,
    ?_⟩
  · rw [hq, h0 _ _ (by simpa using hij), zero_mul]
  · rw [hq, mul_inv_cancel₀ (hne i)]
  · simp [q, hij]
  · rw [leftFactor_eq_mul, mul_assoc]

/-- The left factor in a counter-diagonal form of a generic matrix is unique. -/
theorem eq_leftFactor {A x y q : Matrix (Fin n) (Fin n) K} (hA : IsGeneric A)
    (hx : x.IsUpperTriangular) (hx' : ∀ i, x i i = 1) (hy : y.IsUpperTriangular)
    (hy' : ∀ i, y i i = 1) (hq : IsCounterDiagonal q) (h : A * y = x * q) :
    x = leftFactor A := by
  have hxq : ∀ i j, (x * q) i j.rev = x i j * q j j.rev := fun i j => by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rw [hq, mul_zero]
      exact fun e => hk (Fin.rev_injective e).symm
    · simp
  have h0 : ∀ j c : Fin n, n - j ≤ c → y c j.rev = 0 := fun j c hc => hy (by
    change j.rev < c
    rw [Fin.lt_def, Fin.val_rev]
    omega)
  have hA' : ∀ i j, A.mulVec (fun c => y c j.rev) i = x i j * q j j.rev := fun i j => by
    rw [← hxq, ← h]
    rfl
  have hne : ∀ j, q j j.rev ≠ 0 := fun j hj => by
    have := eq_zero_of_mulVec hA j (h0 j) fun i _ => by rw [hA', hj, mul_zero]
    simpa [hy'] using congrFun this j.rev
  ext i j
  rw [← mulVec_eq_leftFactor hA j (v := (q j j.rev)⁻¹ • fun c => y c j.rev)]
  · rw [Matrix.mulVec_smul, Pi.smul_apply, hA', smul_eq_mul, mul_comm, mul_assoc,
      mul_inv_cancel₀ (hne j), mul_one]
  · intro c hc
    rw [Pi.smul_apply, h0 j c hc, smul_zero]
  · intro i hi
    rw [Matrix.mulVec_smul, Pi.smul_apply, hA', hx hi, zero_mul, smul_zero]
  · rw [Matrix.mulVec_smul, Pi.smul_apply, hA', hx', one_mul, smul_eq_mul,
      inv_mul_cancel₀ (hne j)]

/-- The combinations of some columns of a matrix. -/
theorem mem_span_col_iff {g : Matrix (Fin n) (Fin n) K} {s : Set (Fin n)} {v : Fin n → K} :
    v ∈ Submodule.span K (g.col '' s) ↔
      ∃ a : Fin n → K, (∀ i ∉ s, a i = 0) ∧ g.mulVec a = v := by
  constructor
  · rw [Finsupp.mem_span_image_iff_linearCombination]
    rintro ⟨l, hl, rfl⟩
    refine ⟨l, fun i hi => Finsupp.notMem_support_iff.1 fun h => hi (hl h), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨a, ha, rfl⟩
    have : g.mulVec a = ∑ c, a c • g.col c := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : c ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · rw [ha c hc, zero_smul]
      exact Submodule.zero_mem _

/-- The flags of two invertible matrices `g` and `h` are in general position if `g⁻¹ * h` is
generic. Then the column `j` of `g * leftFactor (g⁻¹ * h)` is the projection of the column `j` of
`g`, along the first `j` columns of `g`, to the span of the first `n - j` columns of `h`. -/
theorem eq_col_iff {g h : Matrix (Fin n) (Fin n) K} (hg : IsUnit g) (hA : IsGeneric (g⁻¹ * h))
    (j : Fin n) (v : Fin n → K) :
    v = (g * leftFactor (g⁻¹ * h)).col j ↔
      g.col j - v ∈ Submodule.span K (g.col '' {i | i < j}) ∧
        v ∈ Submodule.span K (h.col '' {c | (c : ℕ) < n - j}) := by
  have hgh : g * (g⁻¹ * h) = h := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hg), one_mul]
  have hcol : ∀ x : Matrix (Fin n) (Fin n) K, (g * x).col j = g.mulVec (x.col j) := fun x => rfl
  have hgj : g.col j = g.mulVec (Pi.single j 1) := by simp
  constructor
  · rintro rfl
    rw [mem_span_col_iff, mem_span_col_iff]
    refine ⟨⟨Pi.single j 1 - (leftFactor (g⁻¹ * h)).col j, fun i hi => ?_, ?_⟩,
      fun c => coeff (g⁻¹ * h) c j, fun c hc => dif_neg hc, ?_⟩
    · rcases (not_lt.1 (show ¬ i < j from hi)).eq_or_lt with rfl | hi
      · simp [leftFactor_self hA]
      · simp [isUpperTriangular_leftFactor _ hi, hi.ne']
    · rw [Matrix.mulVec_sub, hcol, hgj]
    · rw [leftFactor_eq_mul, ← mul_assoc, hgh]
      rfl
  · rw [mem_span_col_iff, mem_span_col_iff]
    rintro ⟨⟨a, ha, hav⟩, b, hb, rfl⟩
    have : (g⁻¹ * h).mulVec b = Pi.single j 1 - a := by
      refine Matrix.mulVec_injective_of_isUnit hg ?_
      rw [Matrix.mulVec_mulVec, hgh, Matrix.mulVec_sub, hav, ← hgj, sub_sub_cancel]
    rw [hcol]
    conv_lhs => rw [← hgh, ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    refine mulVec_eq_leftFactor hA j (fun c hc => hb c (not_lt.2 hc)) (fun i hi => ?_) ?_ i
    · simp [this, ha i (not_lt.2 hi.le), hi.ne']
    · simp [this, ha j (lt_irrefl j)]

/-- These columns span the lines in which the members of the flags of `g` and `h` meet that have
dimensions with the sum `n + 1`. -/
theorem span_col_eq {g h : Matrix (Fin n) (Fin n) K} (hg : IsUnit g) (hA : IsGeneric (g⁻¹ * h))
    (j : Fin n) :
    Submodule.span K {(g * leftFactor (g⁻¹ * h)).col j} =
      Submodule.span K (g.col '' {i | i ≤ j}) ⊓
        Submodule.span K (h.col '' {c | (c : ℕ) < n - j}) := by
  have hset : {i | i ≤ j} = insert j {i | i < j} := by
    ext i
    simp [le_iff_eq_or_lt]
  obtain ⟨h1, h2⟩ := (eq_col_iff hg hA j _).1 rfl
  set v := (g * leftFactor (g⁻¹ * h)).col j with hv
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, h2⟩) fun w hw => ?_
  · rw [hset, Set.image_insert_eq]
    exact Submodule.mem_span_insert.2 ⟨1, -(g.col j - v), Submodule.neg_mem _ h1, by simp⟩
  · obtain ⟨hw1, hw2⟩ := hw
    rw [hset, Set.image_insert_eq] at hw1
    obtain ⟨t, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hw1
    have h3 : t • (g.col j - v) + z = 0 := by
      refine add_eq_left.1 ((eq_col_iff hg hA j (v + (t • (g.col j - v) + z))).2 ⟨?_, ?_⟩)
      · rw [← sub_sub]
        exact Submodule.sub_mem _ h1 (Submodule.add_mem _ (Submodule.smul_mem _ t h1) hz)
      · have : v + (t • (g.col j - v) + z) = (1 - t) • v + (t • g.col j + z) := by module
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ h2) hw2
    refine Submodule.mem_span_singleton.2 ⟨t, ?_⟩
    rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
    module

/-- A matrix of size two is generic if its determinant and its lower left entry are not zero. -/
theorem isGeneric_two_iff {a b c d : K} :
    IsGeneric !![a, b; c, d] ↔ a * d - b * c ≠ 0 ∧ c ≠ 0 := by
  rw [IsGeneric, Fin.forall_fin_two]
  refine and_congr (not_congr (Eq.congr_left ?_)) (not_congr (Eq.congr_left ?_))
  · exact (Matrix.det_fin_two (R := K) _).trans rfl
  · exact (Matrix.det_fin_one (R := K) _).trans rfl

/-- The identity matrix of size two is not generic. -/
theorem not_isGeneric_one : ¬ IsGeneric (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [Matrix.one_fin_two, isGeneric_two_iff]
  simp

/-- The counter-diagonal matrices of size two. -/
theorem isCounterDiagonal_two_iff {a b c d : K} :
    IsCounterDiagonal !![a, b; c, d] ↔ a = 0 ∧ d = 0 := by
  simp [IsCounterDiagonal, Fin.forall_fin_two]

/-- A counter-diagonal matrix of size three. -/
theorem isCounterDiagonal_three : IsCounterDiagonal !![(0 : ℚ), 0, 2; 0, 3, 0; 4, 0, 0] := by
  simp [IsCounterDiagonal, Fin.forall_fin_succ]

/-- A matrix of size three that is `x * q * y⁻¹` for the matrix `x` below, the permutation matrix
`q` on the counter-diagonal, and `y` with ones on and right above the diagonal. -/
theorem leftFactor_three :
    leftFactor !![(3 : ℚ), -1, 2; 4, -3, 3; 1, -1, 1] = !![1, 2, 3; 0, 1, 4; 0, 0, 1] := by
  decide +kernel

/-- For size two the entry is the quotient of those in the first column. -/
theorem leftFactor_two : leftFactor !![(1 : ℚ), 2; 3, 4] = !![1, 1 / 3; 0, 1] := by
  decide +kernel

end Published2.CounterDiagonal.Sanity
