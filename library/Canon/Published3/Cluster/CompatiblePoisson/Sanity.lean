import Canon.Lemmas.Cluster.LogCanonicalSeeds
import Canon.Published3.Cluster.CompatiblePoisson
import Canon.RingTheory.ClusterAlgebra.CompatiblePair

/-!
# Tests for the coefficient matrices of the Poisson brackets of a cluster algebra

* The theorem of Gekhtman, Shapiro and Vainshtein: a bracket that is log-canonical in a seed is
  log-canonical in every extended cluster exactly when its coefficient matrix is compatible with the
  exchange matrix.
* The mutated coefficient matrix is that of the same bracket in the neighbouring extended cluster,
  it is compatible with the mutated exchange matrix, and the mutation back returns to `Ω`.
* Over the integers, with `Δ` positive, these are the compatible pairs of Berenstein and Zelevinsky
  and their mutation.
* Values in the types `A₂` and `A₄`.
-/

namespace Published3.Cluster.CompatiblePoissonSanity

open Matrix

/-! ### Compatibility entry by entry -/

section Entries

variable {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] {f : n → m} {B : Matrix m n ℤ}
  {Ω : Matrix m m R}

/-- Compatibility says that the entries of `Bᵀ Ω` off the diagonal are zero. -/
theorem isPoissonCompatible_iff : IsPoissonCompatible f B Ω ↔
    (∀ i j, Ω i j = -Ω j i) ∧ ∀ k i, i ≠ f k → ∑ l, (B l k : R) * Ω l i = 0 := by
  constructor
  · rintro ⟨h, d, hd⟩
    refine ⟨fun i j => by simpa using congrFun (congrFun h j) i, fun k i hi => ?_⟩
    have := congrFun (congrFun hd k) i
    simpa [Matrix.mul_apply, hi] using this
  · rintro ⟨h, h'⟩
    refine ⟨Matrix.ext fun i j => by simpa using h j i, fun k => ∑ l, (B l k : R) * Ω l (f k), ?_⟩
    ext k i
    rcases eq_or_ne i (f k) with rfl | hi
    · simp [Matrix.mul_apply]
    · simpa [Matrix.mul_apply, hi] using h' k i hi

omit [DecidableEq m] in
/-- The sum over the positive entries of a column, by positive parts. -/
private theorem sum_filter_pos (k : n) (j : m) :
    ∑ i with 0 < B i k, (B i k : R) * Ω i j = ∑ i, ((B i k).toNat : R) * Ω i j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← Int.cast_natCast (B i k).toNat, Int.toNat_of_nonneg h.le]
  · rw [Int.toNat_of_nonpos (not_lt.1 h)]
    simp

/-- For compatible matrices the second monomial of the exchange relation gives the same
coefficient as the first. -/
theorem mutatedCoefficients_second_monomial (h : IsPoissonCompatible f B Ω) (k : n) {j : m}
    (hj : j ≠ f k) : mutatedCoefficients f B Ω k (f k) j =
      (∑ i with B i k < 0, -(B i k : R) * Ω i j) - Ω (f k) j := by
  have h0 := (isPoissonCompatible_iff.1 h).2 k j hj
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < B i k)
    fun i => (B i k : R) * Ω i j
  have h2 : ∑ i with B i k < 0, -(B i k : R) * Ω i j = -∑ i with ¬0 < B i k, (B i k : R) * Ω i j := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (B i k) 0 with hi | hi | hi
    · simp [hi, hi.le]
    · simp [hi]
    · simp [hi, hi.le.not_gt]
  rw [h2]
  simp only [mutatedCoefficients, of_apply, if_true, if_neg hj]
  rw [h0] at h1
  linear_combination h1

/-- The mutation back in the same direction returns to the coefficient matrix. -/
theorem mutatedCoefficients_mutatedCoefficients [DecidableEq n] (h : IsPoissonCompatible f B Ω)
    (k : n) (hk : B (f k) k = 0) (hΩ : Ω (f k) (f k) = 0) :
    mutatedCoefficients f (_root_.Cluster.matrixMutation f B k) (mutatedCoefficients f B Ω k) k =
      Ω := by
  have hskew := (isPoissonCompatible_iff.1 h).1
  have key : ∀ j, j ≠ f k →
      (∑ i with 0 < _root_.Cluster.matrixMutation f B k i k,
        (_root_.Cluster.matrixMutation f B k i k : R) * mutatedCoefficients f B Ω k i j) -
          mutatedCoefficients f B Ω k (f k) j = Ω (f k) j := by
    intro j hj
    rw [mutatedCoefficients_second_monomial h k hj]
    have e : ∑ i with 0 < _root_.Cluster.matrixMutation f B k i k,
        (_root_.Cluster.matrixMutation f B k i k : R) * mutatedCoefficients f B Ω k i j =
        ∑ i with B i k < 0, -(B i k : R) * Ω i j := by
      refine Finset.sum_congr ?_ fun i hi => ?_
      · ext i
        simp [_root_.Cluster.matrixMutation]
      · have hi' : i ≠ f k := by
          rintro rfl
          simp [hk] at hi
        simp [_root_.Cluster.matrixMutation, mutatedCoefficients, hi', hj]
    rw [e]
    ring
  ext i j
  rw [mutatedCoefficients]
  simp only [of_apply]
  split_ifs with hi hj hj
  · rw [hi, hj, hΩ]
  · rw [key j hj, hi]
  · rw [key i hi, hj, ← hskew]
  · simp [mutatedCoefficients, hi, hj]

end Entries

/-! ### Poisson brackets -/

section Brackets

open _root_.Cluster _root_.Cluster.SkewSymmetrizableSeed

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {P : PoissonAlgebra K F} {m : ℕ}
  {ex : Finset (Fin m)} {x : Fin m → F} {B : Matrix (Fin m) ex ℤ} {Ω : Matrix (Fin m) (Fin m) K}

/-- **The theorem of Gekhtman, Shapiro and Vainshtein.**  Let the principal part of the exchange
matrix be skew-symmetrizable and no column zero.  A bracket with the coefficient matrix `Ω` in the
initial extended cluster is log-canonical in every extended cluster exactly when `Ω` is compatible
with the exchange matrix. -/
theorem isClusterCompatible_iff [CharZero K] (hx : AlgebraicIndependent K x)
    (hB : (principalPart B).IsSkewSymmetrizable) (hB' : ∀ k, ∃ i, B i k ≠ 0)
    (hP : P.IsLogCanonicalWith x Ω) :
    P.IsClusterCompatible x B ↔ IsPoissonCompatible (fun j : ex => (j : Fin m)) B Ω := by
  rw [isPoissonCompatible_iff]
  constructor
  · intro h
    exact ⟨fun i j => by simpa using congrFun (congrFun hP.1 j) i,
      fun k i hi => sum_mul_eq_zero_of_isClusterCompatible hx hP h hB' k hi⟩
  · intro h
    refine isClusterCompatible_of_pair (D := fun k => ∑ l, (B l k : K) * Ω l k) hP
      (fun k j => ?_) hB
    split_ifs with hj
    · rw [← hj]
    · exact h.2 k j (Ne.symm hj)

/-- **The meaning of the mutated matrix**: it is the coefficient matrix of the same bracket in the
neighbouring extended cluster. -/
theorem isLogCanonicalWith_mutationAt (hP : P.IsLogCanonicalWith x Ω)
    (h : IsPoissonCompatible (fun j : ex => (j : Fin m)) B Ω) (k : ex) (hk : x k ≠ 0) :
    P.IsLogCanonicalWith (mutationAt k x B).1
      (mutatedCoefficients (fun j : ex => (j : Fin m)) B Ω k) := by
  have hΩ := isPoissonCompatible_iff.1 h
  have e : ∀ i j, mutatedCoefficients (fun j : ex => (j : Fin m)) B Ω k i j =
      exchangeForm (fun j : ex => (j : Fin m)) B k (fun i j => Ω i j) i j := fun i j => by
    simp [mutatedCoefficients, exchangeForm, exchangeRow, sum_filter_pos]
  refine ⟨Matrix.ext fun i j => ?_, fun i j => ?_⟩
  · rw [transpose_apply, neg_apply, e, e]
    exact exchangeForm_skew hΩ.1 j i
  · rw [e]
    refine bracket_exchange P hP.2 (fun i hi => Function.update_of_ne hi _ _) hk ?_
      (fun j hj => hΩ.2 k j hj) i j
    simp only [mutationAt, Function.update_self]
    rw [mul_div_cancel₀ _ hk]

/-- The mutated matrices are compatible again. -/
theorem isPoissonCompatible_mutatedCoefficients [CharZero K]
    (h : IsPoissonCompatible (fun j : ex => (j : Fin m)) B Ω)
    (hB : (principalPart B).IsSkewSymmetrizable) (k : ex) :
    IsPoissonCompatible (fun j : ex => (j : Fin m))
      (matrixMutation (fun j : ex => (j : Fin m)) B k)
      (mutatedCoefficients (fun j : ex => (j : Fin m)) B Ω k) := by
  have hΩ := isPoissonCompatible_iff.1 h
  have e : ∀ i j, mutatedCoefficients (fun j : ex => (j : Fin m)) B Ω k i j =
      exchangeForm (fun j : ex => (j : Fin m)) B k (fun i j => Ω i j) i j := fun i j => by
    simp [mutatedCoefficients, exchangeForm, exchangeRow, sum_filter_pos]
  have hp : IsPoissonPair (fun j : ex => (j : Fin m)) B (fun i j => Ω i j)
      fun k => ∑ l, (B l k : K) * Ω l k := fun k j => by
    split_ifs with hj
    · rw [← hj]
    · exact hΩ.2 k j (Ne.symm hj)
  have h' := hp.mutate (k := k) Subtype.val_injective hΩ.1
    (fun i => self_eq_neg.1 (hΩ.1 i i)) (pos_iff_neg_of_isSkewSymmetrizable hB)
  refine isPoissonCompatible_iff.2 ⟨fun i j => ?_, fun l i hi => ?_⟩
  · rw [e, e]
    exact exchangeForm_skew hΩ.1 i j
  · simp only [e]
    rw [h' l i, if_neg (Ne.symm hi)]

end Brackets

/-! ### The compatible pairs of Berenstein and Zelevinsky -/

section Pairs

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}

/-- The compatible pairs of Berenstein and Zelevinsky are the integer matrices that are compatible
with a positive diagonal matrix `Δ`. -/
theorem isCompatiblePair_iff : Matrix.IsCompatiblePair Λ B ↔
    IsPoissonCompatible Sum.inl B Λ ∧ ∀ k, 0 < (Bᵀ * Λ) k (.inl k) := by
  rw [isPoissonCompatible_iff]
  constructor
  · rintro ⟨h, d, hd, hd'⟩
    refine ⟨⟨fun i j => by simpa using congrFun (congrFun h j) i, fun k i hi => ?_⟩, fun k => ?_⟩
    · simpa [Matrix.mul_apply, hi] using hd' k i
    · rw [hd' k, if_pos rfl]
      exact hd k
  · rintro ⟨⟨h, h'⟩, hd⟩
    refine ⟨Matrix.ext fun i j => by simpa using h j i, _, hd, fun k i => ?_⟩
    split_ifs with hi
    · rw [hi]
    · simpa [Matrix.mul_apply] using h' k i hi

/-- The diagonal entries of the exchange matrix of a compatible pair are zero. -/
private theorem diagonal_eq_zero (h : Matrix.IsCompatiblePair Λ B) (k : I) :
    B (.inl k) k = 0 := by
  obtain ⟨hΛ, d, hd, hd'⟩ := h
  have h1 : (Bᵀ * Λ * B) k k = d k * B (.inl k) k := by
    simp [Matrix.mul_apply (M := Bᵀ * Λ), hd']
  have h2 : (Bᵀ * Λ * B)ᵀ = -(Bᵀ * Λ * B) := by
    simp [Matrix.transpose_mul, hΛ, Matrix.mul_assoc]
  have h3 : (Bᵀ * Λ * B) k k = 0 := self_eq_neg.1 (congrFun (congrFun h2 k) k)
  rw [h1] at h3
  exact (mul_eq_zero.1 h3).resolve_left (hd k).ne'

/-- The mutation of a compatible pair changes the first matrix to the mutated coefficient matrix. -/
theorem mutatePair_fst (h : Matrix.IsCompatiblePair Λ B) (k : I) :
    (Matrix.mutatePair Λ B k).1 = mutatedCoefficients Sum.inl B Λ k := by
  have hk := diagonal_eq_zero h k
  have hc := (isCompatiblePair_iff.1 h).1
  have hskew := (isPoissonCompatible_iff.1 hc).1
  have hE : ∀ (v : I ⊕ I' → ℤ) (j : I ⊕ I'), ∑ q, v q * B.mutationMatrixE k 1 q j =
      if j = .inl k then (∑ q with B q k < 0, -B q k * v q) - v (.inl k) else v j := by
    intro v j
    split_ifs with hj
    · rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl k)),
        ← Finset.add_sum_erase Finset.univ (fun q => if B q k < 0 then -B q k * v q else 0)
          (Finset.mem_univ (Sum.inl k))]
      have e : ∑ q ∈ Finset.univ.erase (Sum.inl k), v q * B.mutationMatrixE k 1 q j =
          ∑ q ∈ Finset.univ.erase (Sum.inl k), if B q k < 0 then -B q k * v q else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [mutationMatrixE, of_apply, hj, if_true, if_neg (Finset.ne_of_mem_erase hq)]
        split_ifs with hq'
        · rw [max_eq_left (by simpa using hq'.le)]
          simp [mul_comm]
        · rw [max_eq_right (by simpa using hq'), mul_zero]
      rw [e]
      simp [mutationMatrixE, hj, hk]
      ring
    · simp [mutationMatrixE, hj]
  have hrow : ∀ i j, (Matrix.mutatePair Λ B k).1 i j =
      ∑ q, (∑ p, Λ p q * B.mutationMatrixE k 1 p i) * B.mutationMatrixE k 1 q j := by
    intro i j
    simp [Matrix.mutatePair, Matrix.mul_apply, mul_comm]
  have hnew : ∀ j, j ≠ .inl k → (∑ q with B q k < 0, -B q k * Λ q j) - Λ (.inl k) j =
      mutatedCoefficients Sum.inl B Λ k (.inl k) j := fun j hj => by
    simpa using (mutatedCoefficients_second_monomial hc k hj).symm
  have hin : ∀ i q, ∑ p, Λ p q * B.mutationMatrixE k 1 p i =
      if i = .inl k then (∑ p with B p k < 0, -B p k * Λ p q) - Λ (.inl k) q else Λ i q :=
    fun i q => hE (fun p => Λ p q) i
  have hsk : (Matrix.mutatePair Λ B k).1ᵀ = -(Matrix.mutatePair Λ B k).1 := by
    simp [Matrix.mutatePair, Matrix.transpose_mul, h.1, Matrix.mul_assoc]
  have hcol : ∀ i, i ≠ .inl k → ∀ j, (Matrix.mutatePair Λ B k).1 j i =
      mutatedCoefficients Sum.inl B Λ k j i := by
    intro i hi j
    rw [hrow, hE, if_neg hi, hin]
    split_ifs with hj
    · rw [hnew i hi, hj]
    · simp [mutatedCoefficients, hi, hj]
  ext i j
  by_cases hj : j = .inl k
  · have h1 : (Matrix.mutatePair Λ B k).1 i j = -(Matrix.mutatePair Λ B k).1 j i := by
      simpa using congrFun (congrFun hsk j) i
    by_cases hi : i = .inl k
    · rw [hi, hj] at h1 ⊢
      rw [self_eq_neg.1 h1]
      simp [mutatedCoefficients]
    · rw [h1, hcol i hi]
      simp [mutatedCoefficients, hi, hj]
  · exact hcol j hj i

end Pairs

/-! ### Values -/

/-- In type `A₂` every skew-symmetric matrix is compatible. -/
theorem isPoissonCompatible_typeA2 (c : ℚ) :
    IsPoissonCompatible id !![0, 1; -1, 0] !![0, c; -c, 0] := by
  rw [isPoissonCompatible_iff]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The matrix of the coefficients has to be skew-symmetric. -/
theorem not_isPoissonCompatible_of_not_skew :
    ¬ IsPoissonCompatible id !![0, 1; -1, 0] (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have := (isPoissonCompatible_iff.1 h).1 0 1
  norm_num at this

/-- In type `A₁` with two frozen variables, the bracket of the two frozen variables is restricted
when one of them occurs in the exchange relation. -/
theorem isPoissonCompatible_frozen_iff (a b c : ℚ) :
    IsPoissonCompatible (fun _ : Fin 1 => (0 : Fin 3)) !![0; 1; 0] !![0, a, b; -a, 0, c; -b, -c, 0] ↔
      c = 0 := by
  rw [isPoissonCompatible_iff]
  constructor
  · rintro ⟨-, h⟩
    simpa [Fin.sum_univ_three] using h 0 2 (by decide)
  · rintro rfl
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, fun k i hi => ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_three] at hi ⊢

/-- On the union of two quivers of type `A₂` the brackets of the two parts are scaled
independently, so `Δ` need not be a scalar matrix. -/
theorem isPoissonCompatible_reducible : IsPoissonCompatible id
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
    (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0] : Matrix (Fin 4) (Fin 4) ℤ) :=
  ⟨by decide, ![1, 1, 2, 2], by decide⟩

/-- The coefficient matrix of type `A₄` with `Bᵀ Ω = 1`. -/
theorem isPoissonCompatible_typeA4 : IsPoissonCompatible id
    !![0, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1; 0, 0, -1, 0]
    (!![0, 1, 0, 1; -1, 0, 0, 0; 0, 0, 0, 1; -1, 0, -1, 0] : Matrix (Fin 4) (Fin 4) ℤ) := by
  exact ⟨by decide, fun _ => 1, by decide⟩

/-- Its mutation at the second index. -/
theorem mutatedCoefficients_typeA4 : mutatedCoefficients id
    !![0, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1; 0, 0, -1, 0]
    (!![0, 1, 0, 1; -1, 0, 0, 0; 0, 0, 0, 1; -1, 0, -1, 0] : Matrix (Fin 4) (Fin 4) ℤ) 1 =
      !![0, -1, 0, 1; 1, 0, 0, 1; 0, 0, 0, 1; -1, -1, -1, 0] := by
  decide

end Published3.Cluster.CompatiblePoissonSanity
