import Canon.Cluster.BipartiteMatrix.Sanity
import Canon.Published3.Cluster.BipartiteSeed
import Mathlib.Tactic

/-!
# Tests for bipartite seeds

The bipartite matrices with signs are those with every vertex a source or a sink, and those with the
entries `ε_j a_ij`; the matrix of Hernandez and Leclerc is one, a linear quiver of three vertices is
not.  The monomials `ŷ` in type `A₃` are the printed ones, and the exchange relation is written with
them.  The adjacent variable is what the mutation at the vertex puts into the seed.
-/

namespace Published3.Cluster

open _root_.Cluster _root_.Cluster.BipartiteMatrixTest

/-! ### Bipartite matrices -/

section Bipartite

variable {I : Type*} {B : Matrix I I ℤ} {ε : I → ℤˣ}

/-- The two signs are told apart. -/
theorem isBipartite_rankTwo :
    IsBipartite !![0, 1; -1, 0] ![1, -1] ∧ ¬IsBipartite !![0, 1; -1, 0] ![-1, 1] := by
  refine ⟨fun i j => ?_, fun h => absurd (h 0 1 (by decide)).1 (by decide)⟩
  fin_cases i <;> fin_cases j <;> simp

/-- A quiver `1 → 2 → 3`, with a vertex that is neither a source nor a sink, is not bipartite,
although its graph is. -/
theorem not_isBipartite_linear (ε : Fin 3 → ℤˣ) :
    ¬IsBipartite !![0, 1, 0; -1, 0, 1; 0, -1, 0] ε := fun h => by
  have h1 := (h 0 1 (by decide)).2
  have h2 := (h 1 2 (by decide)).1
  exact absurd (h1.symm.trans h2) (by decide)

/-- A skew-symmetric matrix is bipartite for some sign function exactly when every vertex is a
source or a sink. -/
theorem exists_isBipartite_iff (hB : ∀ i j, B i j = -B j i) :
    (∃ ε, IsBipartite B ε) ↔ ∀ i j k, 0 ≤ B i j * B i k := by
  constructor
  · rintro ⟨ε, h⟩ i j k
    by_contra hc
    rcases mul_neg_iff.1 (not_le.1 hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd ((h i j h1).1.symm.trans (h k i (by rw [hB]; omega)).2) (by decide)
    · exact absurd ((h i k h2).1.symm.trans (h j i (by rw [hB]; omega)).2) (by decide)
  · intro h
    classical
    refine ⟨fun i => if ∃ j, 0 < B i j then 1 else -1, fun i j hij => ⟨if_pos ⟨j, hij⟩, if_neg ?_⟩⟩
    rintro ⟨k, hk⟩
    have := h j i k
    rw [hB j i] at this
    nlinarith

/-- The skew-symmetric bipartite matrices are those with the entries `ε_j a_ij`, for a symmetric
matrix of multiplicities `-a_ij ≥ 0` that are zero between vertices of the same sign. -/
theorem isBipartite_iff_exists (ε : I → ℤˣ) :
    ((∀ i j, B i j = -B j i) ∧ IsBipartite B ε) ↔
      ∃ a : I → I → ℤ, (∀ i j, a i j ≤ 0 ∧ a i j = a j i ∧ (a i j ≠ 0 → ε i = -ε j)) ∧
        ∀ i j, B i j = ε j * a i j := by
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨fun i j => -|B i j|, fun i j => ⟨by simp, by simp [hB i j], fun hij => ?_⟩,
      fun i j => ?_⟩
    · rcases lt_trichotomy (B i j) 0 with h0 | h0 | h0
      · rw [(h j i (by rw [hB]; omega)).1, (h j i (by rw [hB]; omega)).2]
      · simp [h0] at hij
      · rw [(h i j h0).1, (h i j h0).2, neg_neg]
    · rcases lt_trichotomy (B i j) 0 with h0 | h0 | h0
      · simp [(h j i (by rw [hB]; omega)).1, abs_of_neg h0]
      · simp [h0]
      · simp [(h i j h0).2, abs_of_pos h0]
  · rintro ⟨a, ha, hB⟩
    have key : ∀ i j, a i j ≠ 0 → ε i = -ε j := fun i j => (ha i j).2.2
    refine ⟨fun i j => ?_, fun i j h => ?_⟩
    · rw [hB, hB, (ha i j).2.1]
      rcases eq_or_ne (a j i) 0 with h | h
      · simp [h]
      · simp [key j i h]
    · rw [hB] at h
      have h0 : a i j ≠ 0 := fun h0 => by simp [h0] at h
      rcases Int.units_eq_one_or (ε j) with hj | hj
      · rw [hj] at h
        have := (ha i j).1
        simp at h
        omega
      · exact ⟨by rw [key i j h0, hj, neg_neg], hj⟩

/-- Mutating a skew-symmetric bipartite matrix at a vertex changes the arrows at the vertex only. -/
theorem IsBipartite.matrixMutation [DecidableEq I] (hB : ∀ i j, B i j = -B j i)
    (h : IsBipartite B ε) (k i j : I) :
    matrixMutation id B k i j = if i = k ∨ j = k then -B i j else B i j := by
  simp only [_root_.Cluster.matrixMutation, Matrix.of_apply, id_eq]
  split_ifs
  · rfl
  · have h0 := (exists_isBipartite_iff hB).1 ⟨ε, h⟩ k i j
    rw [hB k i] at h0
    have : |B i k| * B k j + B i k * |B k j| = 0 := by
      rcases le_total 0 (B i k) with h1 | h1 <;> rcases le_total 0 (B k j) with h2 | h2 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] <;> nlinarith
    simp [this]

/-- The seed `z` of Hernandez and Leclerc is bipartite, with the sign `1` on `I₀` and `-1` on the
other vertices, and so is their initial seed, with the opposite signs. -/
theorem isBipartite_hernandezLeclerc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    IsBipartite (Matrix.of fun i j => sourceMutatedMatrix A I₀ᶜ (Fin.castAdd n i) (label j))
        (fun i => if i ∈ I₀ then 1 else -1) ∧
      IsBipartite (Matrix.of fun i j => hernandezLeclercMatrix A I₀ (Fin.castAdd n i) (label j))
        (fun i => if i ∈ I₀ then -1 else 1) := by
  have hl : ∀ j : Fin n, mutableVertex (label j) = j := fun _ => Fin.ext rfl
  constructor <;> intro i j h
  · simp only [Matrix.of_apply, sourceMutatedMatrix, Fin.addCases_left, hl, Finset.mem_compl] at h
    by_cases ha : A i j < 0
    · have := hA i j ha
      by_cases hi : i ∈ I₀ <;> simp_all
      omega
    · simp [ha] at h
  · simp only [Matrix.of_apply, hernandezLeclercMatrix, Fin.addCases_left, hl] at h
    by_cases ha : A i j < 0
    · have := hA i j ha
      by_cases hi : i ∈ I₀ <;> simp_all
    · simp [ha] at h

end Bipartite

/-! ### The monomials `ŷ` -/

section YHat

variable {F : Type*} [Field F]

/-- The part over the frozen variables `f` is the coefficient `y_j`. -/
theorem yHat_sum {m n : Type*} [Fintype m] [Fintype n] (x : n → F) (f : m → F)
    (B : Matrix (n ⊕ m) n ℤ) (j : n) :
    yHat (Sum.elim x f) B j = (∏ i, f i ^ B (.inr i) j) * ∏ i, x i ^ B (.inl i) j := by
  simp [yHat, mul_comm]

/-- The printed monomials in type `A₃`, at the seed `z`. -/
theorem yHat_A_three (z f : Fin 3 → F) :
    yHat (Fin.append z f) (sourceMutatedMatrix (CartanMatrix.A 3) {1}) (label 0) =
        (z 1)⁻¹ * (f 0)⁻¹ * f 1 ∧
      yHat (Fin.append z f) (sourceMutatedMatrix (CartanMatrix.A 3) {1}) (label 1) =
        z 0 * z 2 * (f 1)⁻¹ ∧
      yHat (Fin.append z f) (sourceMutatedMatrix (CartanMatrix.A 3) {1}) (label 2) =
        (z 1)⁻¹ * f 1 * (f 2)⁻¹ := by
  have h (j : Fin 3) : yHat (Fin.append z f) (sourceMutatedMatrix (CartanMatrix.A 3) {1}) (label j) =
      (∏ i, z i ^ (![![0, 1, 0], ![-1, 0, -1], ![0, 1, 0]] i j : ℤ)) *
        ∏ i, f i ^ (![![-1, 0, 0], ![1, -1, 1], ![0, 0, -1]] i j : ℤ) := by
    rw [yHat, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
    · rw [Fin.append_left, sourceMutatedMatrix_z_quiver]
      fin_cases i <;> rfl
    · rw [Fin.append_right, sourceMutatedMatrix_z_quiver]
      fin_cases i <;> rfl
  simp [h, Fin.prod_univ_three, mul_assoc]

/-- The exchange relation of a seed by `ŷ`. -/
theorem exchange_yHat {m : ℕ} {ex : Finset (Fin m)} (x : Fin m → F) (hx : ∀ i, x i ≠ 0)
    (B : Matrix (Fin m) ex ℤ) (k : ex) :
    x k * (SkewSymmetrizableSeed.mutationAt k x B).1 k =
      (1 + yHat x B k) * ∏ i, x i ^ (-B i k).toNat := by
  have e : (SkewSymmetrizableSeed.mutationAt k x B).1 k =
      (∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) / x k := Function.update_self _ _ _
  rw [e, mul_div_cancel₀ _ (hx k), add_mul, one_mul, add_comm, yHat, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i)]
  congr 1
  omega

/-- A value: the column of the second label is `(1, 0, -1)`. -/
theorem yHat_values : yHat ![(1 : ℚ), 2, 3] !![0, 1, 0; -1, 0, 1; 0, -1, 0] 1 = 1 / 3 := by
  simp [yHat, Fin.prod_univ_three]

/-- For the opposite matrix the monomial is inverted. -/
theorem yHat_neg {m n : Type*} [Fintype m] (x : m → F) (B : Matrix m n ℤ) (j : n) :
    yHat x (-B) j = (yHat x B j)⁻¹ := by
  simp [yHat]

end YHat

/-! ### The adjacent variable -/

section Adjacent

variable {F : Type*} [Field F]

/-- The variables of the seeds next to the initial one in type `A₃`, as printed. -/
theorem adjacentVariable_A_three (x f : Fin 3 → F) :
    adjacentVariable (CartanMatrix.A 3) x f 0 = (x 1 + f 0) / x 0 ∧
      adjacentVariable (CartanMatrix.A 3) x f 1 = (x 0 * x 2 + f 1) / x 1 ∧
      adjacentVariable (CartanMatrix.A 3) x f 2 = (x 1 + f 2) / x 2 := by
  have h0 : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  simp [adjacentVariable, h0, h1, h2, CartanMatrix.A, add_comm, mul_comm]

/-- A value in type `A₃`: `(1 * 3 + 5) / 2`. -/
theorem adjacentVariable_values :
    adjacentVariable (CartanMatrix.A 3) ![(1 : ℚ), 2, 3] ![4, 5, 6] 1 = 4 := by
  rw [(adjacentVariable_A_three _ _).2.1]
  simp
  norm_num

/-- The adjacent variable is the one that the mutation at the vertex puts into the seed of Hernandez
and Leclerc, for a simply laced diagram with a bipartition. -/
theorem adjacentVariable_eq_mutationAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, 0 ≤ A i i) (hl : ∀ i j, i ≠ j → A i j = 0 ∨ A i j = -1)
    (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (x f : Fin n → F) (i : Fin n) :
    adjacentVariable A x f i = (SkewSymmetrizableSeed.mutationAt (label i) (Fin.append x f)
      (hernandezLeclercMatrix A I₀)).1 (Fin.castAdd n i) := by
  have hv : ∀ j : Fin n, mutableVertex (label j) = j := fun _ => Fin.ext rfl
  have e : (SkewSymmetrizableSeed.mutationAt (label i) (Fin.append x f)
      (hernandezLeclercMatrix A I₀)).1 (Fin.castAdd n i) =
      (∏ u, Fin.append x f u ^ (hernandezLeclercMatrix A I₀ u (label i)).toNat +
        ∏ u, Fin.append x f u ^ (-hernandezLeclercMatrix A I₀ u (label i)).toNat) /
          Fin.append x f (Fin.castAdd n i) := Function.update_self _ _ _
  have hx (c : Fin n → ℕ) (h : ∀ j, c j = if A j i < 0 then 1 else 0) :
      ∏ j, x j ^ c j = ∏ j ∈ Finset.univ.erase i, x j ^ (-A i j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h i, if_neg (not_lt.2 (hd i)), pow_zero,
      one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    rcases hl i j (Finset.ne_of_mem_erase hj).symm with h0 | h0 <;> simp [h, hs j i, h0]
  have hf (c : Fin n → ℕ) (h : ∀ j, c j = if j = i then 1 else 0) : ∏ j, f j ^ c j = f i := by
    simp [h]
  rw [e, Fin.prod_univ_add, Fin.prod_univ_add, adjacentVariable, Fin.append_left]
  simp only [Fin.append_left, Fin.append_right, hernandezLeclercMatrix, Matrix.of_apply, hv,
    Fin.addCases_left, Fin.addCases_right]
  have hI (j : Fin n) (h : A j i < 0) : j ∈ I₀ ↔ i ∉ I₀ := hA j i h
  congr 1
  by_cases hi : i ∈ I₀
  · refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine ((hx _ fun j => ?_).symm.trans (mul_one _).symm).trans
        (congrArg _ (Finset.prod_eq_one fun j _ => ?_).symm)
      · by_cases h : A j i < 0 <;> simp [h, hi, hI j]
      · by_cases h : j = i <;> simp [h, hi]
    · refine ((hf _ fun j => ?_).symm.trans (one_mul _).symm).trans
        (congrArg (· * _) (Finset.prod_eq_one fun j _ => ?_).symm)
      · by_cases h : j = i <;> simp [h, hi]
      · by_cases h : A j i < 0 <;> simp [h, hi, hI j]
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine ((hf _ fun j => ?_).symm.trans (one_mul _).symm).trans
        (congrArg (· * _) (Finset.prod_eq_one fun j _ => ?_).symm)
      · by_cases h : j = i <;> simp [h, hi]
      · by_cases h : A j i < 0 <;> simp [h, hi, hI j]
    · refine ((hx _ fun j => ?_).symm.trans (mul_one _).symm).trans
        (congrArg _ (Finset.prod_eq_one fun j _ => ?_).symm)
      · by_cases h : A j i < 0 <;> simp [h, hi, hI j]
      · by_cases h : j = i <;> simp [h, hi]

/-- The relation between a variable and the adjacent one. -/
theorem mul_adjacentVariable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (x f : I → F) {i : I} (hi : x i ≠ 0) :
    x i * adjacentVariable A x f i - ∏ j ∈ Finset.univ.erase i, x j ^ (-A i j) = f i := by
  rw [adjacentVariable, mul_div_cancel₀ _ hi, add_sub_cancel_right]

end Adjacent

end Published3.Cluster
