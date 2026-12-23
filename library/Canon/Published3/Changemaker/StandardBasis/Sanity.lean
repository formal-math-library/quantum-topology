/-
Tests of changemakers and of their standard bases.
-/
import Canon.Published3.Changemaker.StandardBasis
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests of changemakers and of their standard bases

* A vector `1 = σ₀ ≤ σ₁ ≤ ⋯` is a changemaker if and only if `σᵢ ≤ 1 + σ₀ + ⋯ + σᵢ₋₁` for all `i`.
  So the powers of two are one, and `(1, 3)` is not.
* The smaller coins that make up `σⱼ` have the sum `σⱼ`, and they are the choice with the largest
  sum of powers of two; for `1 < j` the coin `σⱼ₋₁` is one of them.
* The standard basis is a basis of the lattice of the vectors orthogonal to `σ`.
* The vectors of the standard basis of `(1, 2, 2, 3)` show the three kinds.
-/

namespace Published3.ChangemakerSanity

open Changemaker Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The entries of a changemaker are positive. -/
theorem one_le (hσ : IsChangemaker σ) (i : Fin (n + 1)) : 1 ≤ σ i :=
  hσ.zero_eq ▸ hσ.monotone (Fin.zero_le i)

/-- An entry of a changemaker is at most one more than the sum of the entries before it. -/
theorem le_one_add_sum (hσ : IsChangemaker σ) (i : Fin (n + 1)) :
    σ i ≤ 1 + ∑ j ∈ Iio i, σ j := by
  by_contra! h
  have h0 : ∀ j, 0 ≤ σ j := fun j => zero_le_one.trans (one_le hσ j)
  have h1 : (1 + ∑ j ∈ Iio i, σ j) ≤ ∑ j, σ j :=
    h.le.trans (single_le_sum (fun j _ => h0 j) (mem_univ i))
  obtain ⟨A, hA⟩ := hσ.exists_sum_eq _ (add_nonneg zero_le_one (sum_nonneg fun j _ => h0 j)) h1
  by_cases hs : A ⊆ Iio i
  · have h2 := sum_le_sum_of_subset_of_nonneg (f := σ) hs fun j _ _ => h0 j
    omega
  · obtain ⟨k, hk, hki⟩ := not_subset.1 hs
    have h2 := single_le_sum (f := σ) (fun j _ => h0 j) hk
    have h3 := hσ.monotone (not_lt.1 fun h => hki (mem_Iio.2 h))
    omega

/-- If each entry is at most one more than the sum of the entries before it, the entries before the
place `m` give exact change for every amount up to their sum. -/
theorem exists_subset_sum_eq (h : ∀ i, σ i ≤ 1 + ∑ j ∈ Iio i, σ j) (m : ℕ) (hm : m ≤ n + 1)
    (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ ∑ i with i.val < m, σ i) :
    ∃ A ⊆ ({i | i.val < m} : Finset (Fin (n + 1))), ∑ i ∈ A, σ i = k := by
  induction m generalizing k with
  | zero => exact ⟨∅, by simp, by simp at hk'; simp; omega⟩
  | succ m ih =>
    have hs : ({i | i.val < m + 1} : Finset (Fin (n + 1))) =
        insert ⟨m, hm⟩ ({i | i.val < m} : Finset (Fin (n + 1))) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hi := h ⟨m, hm⟩
    have hlt : Iio (⟨m, hm⟩ : Fin (n + 1)) = ({i | i.val < m} : Finset (Fin (n + 1))) := by
      ext i
      simp [Fin.lt_def]
    have hmem : (⟨m, hm⟩ : Fin (n + 1)) ∉ ({i | i.val < m} : Finset (Fin (n + 1))) := by simp
    rw [hlt] at hi
    rw [hs, sum_insert hmem] at hk'
    rw [hs]
    by_cases hkm : k ≤ ∑ i with i.val < m, σ i
    · obtain ⟨A, hA, hA'⟩ := ih (by omega) k hk hkm
      exact ⟨A, hA.trans (subset_insert _ _), hA'⟩
    · obtain ⟨A, hA, hA'⟩ := ih (by omega) (k - σ ⟨m, hm⟩) (by omega) (by omega)
      exact ⟨insert ⟨m, hm⟩ A, insert_subset_insert _ hA, by
        rw [sum_insert fun h => hmem (hA h), hA']
        ring⟩

/-- The other form of the definition. -/
theorem isChangemaker_iff : IsChangemaker σ ↔
    σ 0 = 1 ∧ Monotone σ ∧ ∀ i, σ i ≤ 1 + ∑ j ∈ Iio i, σ j := by
  refine ⟨fun h => ⟨h.zero_eq, h.monotone, le_one_add_sum h⟩, fun ⟨h0, hm, h⟩ =>
    ⟨h0, hm, fun k hk hk' => ?_⟩⟩
  obtain ⟨A, -, hA⟩ := exists_subset_sum_eq h (n + 1) le_rfl k hk (by
    rwa [filter_true_of_mem fun i _ => i.isLt])
  exact ⟨A, hA⟩

/-- The powers of two are a changemaker. -/
theorem isChangemaker_two_pow (n : ℕ) : IsChangemaker fun i : Fin (n + 1) => (2 : ℤ) ^ i.val := by
  refine isChangemaker_iff.2 ⟨pow_zero 2, fun i j h => pow_le_pow_right₀ one_le_two h, fun i => ?_⟩
  obtain ⟨i, hi⟩ := i
  have h1 : (Iio (⟨i, hi⟩ : Fin (n + 1))).map Fin.valEmbedding = range i := by
    ext k
    simp only [mem_map, mem_Iio, Fin.lt_def, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨⟨k, h.trans hi⟩, h, rfl⟩⟩
  have h2 : ∑ j ∈ Iio (⟨i, hi⟩ : Fin (n + 1)), (2 : ℤ) ^ j.val = ∑ j ∈ range i, (2 : ℤ) ^ j := by
    rw [← h1, sum_map]
    rfl
  have h3 := geom_sum_mul (2 : ℤ) i
  norm_num at h3
  rw [h2, h3, add_sub_cancel]

/-- Coins of the values `1` and `3` do not give the amount `2`. -/
theorem not_isChangemaker : ¬ IsChangemaker ![(1 : ℤ), 3] := by
  intro h
  have h1 := le_one_add_sum h 1
  revert h1
  decide

/-! ### The smaller coins that make up a coin -/

/-- For a coin that is not tight there is a choice of smaller coins, and the set `changeSet σ j` is
the largest one. -/
theorem changeSet_spec (hσ : IsChangemaker σ) {j : Fin (n + 1)} (hj : ¬ IsTight σ j) :
    changeSet σ j ⊆ Iio j ∧ ∑ i ∈ changeSet σ j, σ i = σ j ∧
      ∀ A ⊆ Iio j, ∑ i ∈ A, σ i = σ j → toColex A ≤ toColex (changeSet σ j) := by
  have hne : ((Iio j).powerset.filter fun A => ∑ i ∈ A, σ i = σ j).Nonempty := by
    have h1 := le_one_add_sum hσ j
    have hlt : Iio j = ({i | i.val < j.val} : Finset (Fin (n + 1))) := by
      ext i
      rw [mem_Iio, mem_filter, Fin.lt_def]
      simp only [mem_univ, true_and]
    obtain ⟨A, hA, hA'⟩ := exists_subset_sum_eq (le_one_add_sum hσ) j.val j.isLt.le (σ j)
      (zero_le_one.trans (one_le hσ j)) (by
        rw [← hlt]
        have h2 : σ j ≠ 1 + ∑ i ∈ Iio j, σ i := hj
        omega)
    exact ⟨A, mem_filter.2 ⟨mem_powerset.2 (hlt ▸ hA), hA'⟩⟩
  obtain ⟨A, hA, hA'⟩ := exists_mem_eq_sup _ hne toColex
  have h1 : changeSet σ j = A := congrArg ofColex hA'
  rw [mem_filter, mem_powerset] at hA
  rw [h1]
  exact ⟨hA.1, hA.2, fun B hB hB' => hA' ▸ le_sup (f := toColex)
    (mem_filter.2 ⟨mem_powerset.2 hB, hB'⟩)⟩

/-- Among all choices the set `changeSet σ j` has the largest sum of powers of two. -/
theorem sum_two_pow_le (hσ : IsChangemaker σ) {j : Fin (n + 1)} (hj : ¬ IsTight σ j)
    {A : Finset (Fin (n + 1))} (hA : A ⊆ Iio j) (hA' : ∑ i ∈ A, σ i = σ j) :
    ∑ i ∈ A, 2 ^ i.val ≤ ∑ i ∈ changeSet σ j, 2 ^ i.val := by
  have h1 := (Colex.toColex_image_le_toColex_image Fin.val_strictMono).2
    ((changeSet_spec hσ hj).2.2 A hA hA')
  rw [← geomSum_le_geomSum_iff_toColex_le_toColex le_rfl,
    sum_image Fin.val_injective.injOn, sum_image Fin.val_injective.injOn] at h1
  exact h1

/-- For `1 < j` the coin `σⱼ₋₁` is one of the smaller coins that make up `σⱼ`. -/
theorem mem_changeSet (hσ : IsChangemaker σ) {i j : Fin (n + 1)} (hij : i.val + 1 = j.val)
    (hj : ¬ IsTight σ j) : i ∈ changeSet σ j := by
  by_contra hi
  obtain ⟨h1, h2, h3⟩ := changeSet_spec hσ hj
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hsub : changeSet σ j ⊆ Iio i := fun k hk => by
    have h4 := mem_Iio.1 (h1 hk)
    refine mem_Iio.2 (lt_of_le_of_ne (Fin.le_def.2 ?_) fun h => hi (h ▸ hk))
    rw [Fin.lt_def] at h4
    omega
  have hij' := hσ.monotone hlt.le
  obtain ⟨A, hA, hA'⟩ := exists_subset_sum_eq (le_one_add_sum hσ) i.val i.isLt.le (σ j - σ i)
    (by omega) (by
      have h4 := sum_le_sum_of_subset_of_nonneg (f := σ) hsub fun k _ _ =>
        zero_le_one.trans (one_le hσ k)
      have hlt : Iio i = ({k | k.val < i.val} : Finset (Fin (n + 1))) := by
        ext k
        rw [mem_Iio, mem_filter, Fin.lt_def]
        simp only [mem_univ, true_and]
      have h5 := one_le hσ i
      rw [← hlt]
      omega)
  have hiA : i ∉ A := fun h => lt_irrefl i.val (mem_filter.1 (hA h)).2
  have h4 := h3 (insert i A) (insert_subset (mem_Iio.2 hlt) fun k hk =>
    mem_Iio.2 (Fin.lt_def.2 ((mem_filter.1 (hA hk)).2.trans hlt))) (by
      rw [sum_insert hiA, hA']
      ring)
  obtain ⟨b, hb, -, hb'⟩ := Colex.le_def.1 h4 (mem_insert_self i A) hi
  exact absurd (hb'.trans_lt (mem_Iio.1 (hsub hb))) (lt_irrefl _)

/-! ### The standard basis -/

/-- The coordinate of `vⱼ` at `j`. -/
theorem standardVector_self (hσ : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    standardVector σ j j = -1 := by
  rw [standardVector]
  split_ifs with h
  · simp [hj, Finset.sum_apply, Pi.single_apply]
  · have h1 : j ∉ changeSet σ j := fun h' => lt_irrefl j (mem_Iio.1 ((changeSet_spec hσ h).1 h'))
    simp [Finset.sum_apply, Pi.single_apply, h1]

/-- The coordinates of `vⱼ` after `j`. -/
theorem standardVector_of_lt (hσ : IsChangemaker σ) {i j : Fin (n + 1)} (hij : j < i) :
    standardVector σ j i = 0 := by
  have h0 : i ≠ 0 := ((Fin.zero_le j).trans_lt hij).ne'
  rw [standardVector]
  split_ifs with h
  · simp [h0, hij.ne', Finset.sum_apply, Pi.single_apply, hij.le]
  · have h1 : i ∉ changeSet σ j := fun h' => lt_asymm hij (mem_Iio.1 ((changeSet_spec hσ h).1 h'))
    simp [Finset.sum_apply, Pi.single_apply, h1, hij.ne']

/-- The vectors of the standard basis are orthogonal to the changemaker. -/
theorem standardVector_dotProduct (hσ : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    standardVector σ j ⬝ᵥ σ = 0 := by
  rw [standardVector]
  split_ifs with h
  · have h1 : Iio j = insert 0 (Ioo 0 j) := by
      ext i
      simp only [mem_Iio, mem_insert, mem_Ioo]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [Fin.pos_iff_ne_zero, hj]
      · simp [Fin.pos_iff_ne_zero, hi]
    have h2 : σ j = 1 + ∑ i ∈ Iio j, σ i := h
    rw [h1, sum_insert (by simp), hσ.zero_eq] at h2
    simp only [add_dotProduct, neg_dotProduct, smul_dotProduct, sum_dotProduct, single_dotProduct,
      hσ.zero_eq, h2]
    simp
    ring
  · simp only [add_dotProduct, neg_dotProduct, sum_dotProduct, single_dotProduct, one_mul,
      (changeSet_spec hσ h).2.1]
    ring

/-- The vectors of the standard basis are linearly independent. -/
theorem linearIndependent_standardBasis (hσ : IsChangemaker σ) :
    LinearIndependent ℤ (standardBasis σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨i, hi⟩ := hne
  have hs : (univ.filter fun i => c i ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
  have hj := max'_mem _ hs
  set j := max' _ hs with hj'
  have h1 := congrFun hc j.succ
  rw [Finset.sum_apply, sum_eq_single j] at h1
  · rw [Pi.smul_apply, standardBasis, standardVector_self hσ (Fin.succ_ne_zero j)] at h1
    simp at h1
    exact (mem_filter.1 hj).2 h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [Pi.smul_apply, standardBasis, standardVector_of_lt hσ (Fin.succ_lt_succ_iff.2 h), smul_zero]
    · have h2 : c k = 0 := by
        by_contra h3
        exact absurd (le_max' _ k (mem_filter.2 ⟨mem_univ k, h3⟩)) (not_le.2 h)
      rw [h2, zero_smul, Pi.zero_apply]
  · exact fun h => absurd (mem_univ j) h

/-- The vectors of the standard basis generate the lattice of the vectors orthogonal to the
changemaker. -/
theorem mem_span_standardBasis (hσ : IsChangemaker σ) (w : Fin (n + 1) → ℤ) :
    w ∈ Submodule.span ℤ (Set.range (standardBasis σ)) ↔ w ⬝ᵥ σ = 0 := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact standardVector_dotProduct hσ (Fin.succ_ne_zero j)
    | zero => exact zero_dotProduct σ
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  · suffices key : ∀ m ≤ n, ∀ w : Fin (n + 1) → ℤ, (∀ i, m < i.val → w i = 0) → w ⬝ᵥ σ = 0 →
        w ∈ Submodule.span ℤ (Set.range (standardBasis σ)) from
      key n le_rfl w fun i hi => absurd i.isLt (by omega)
    intro m
    induction m with
    | zero =>
      intro _ w hw h
      have h1 : w ⬝ᵥ σ = w 0 * σ 0 := sum_eq_single 0
        (fun i _ hi => by rw [hw i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)), zero_mul])
        fun h => absurd (mem_univ _) h
      rw [h1, hσ.zero_eq, mul_one] at h
      have h2 : w = 0 := funext fun i => by
        rcases eq_or_ne i 0 with rfl | hi
        · exact h
        · exact hw i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
      exact h2 ▸ zero_mem _
    | succ m ih =>
      intro hm w hw h
      let j : Fin n := ⟨m, hm⟩
      have h1 := ih (by omega) (w + w j.succ • standardBasis σ j) (fun i hi => by
        rw [Pi.add_apply, Pi.smul_apply, standardBasis]
        rcases eq_or_ne i j.succ with rfl | hij
        · rw [standardVector_self hσ (Fin.succ_ne_zero j), smul_eq_mul]
          ring
        · have hlt : j.succ < i := lt_of_le_of_ne (Fin.le_def.2 hi) hij.symm
          rw [standardVector_of_lt hσ hlt, hw i (Fin.lt_def.1 hlt), smul_zero, add_zero]) (by
        rw [add_dotProduct, smul_dotProduct, h, standardBasis,
          standardVector_dotProduct hσ (Fin.succ_ne_zero j), smul_zero, add_zero])
      have h2 := sub_mem h1 (Submodule.smul_mem _ (w j.succ)
        (Submodule.subset_span (Set.mem_range_self j)))
      rwa [add_sub_cancel_right] at h2

/-! ### The changemaker `(1, 2, 2, 3)` -/

/-- The vector `(1, 2, 2, 3)` is a changemaker. -/
theorem isChangemaker_example : IsChangemaker ![(1 : ℤ), 2, 2, 3] :=
  isChangemaker_iff.2 (by decide)

/-- The standard basis of the lattice orthogonal to `(1, 2, 2, 3)`. -/
theorem standardBasis_example :
    standardBasis ![(1 : ℤ), 2, 2, 3] = ![![2, -1, 0, 0], ![0, 1, -1, 0], ![1, 0, 1, -1]] := by
  decide

/-- The index `0` satisfies the equation for tight indices, which the source asks only from `1` on.
-/
theorem isTight_zero : IsTight ![(1 : ℤ), 2, 2, 3] 0 := by
  decide

/-- Its first vector is tight. -/
theorem isTight_example : IsTight ![(1 : ℤ), 2, 2, 3] 1 := by
  decide

/-- Its second vector is just right. -/
theorem isJustRight_example : IsJustRight ![(1 : ℤ), 2, 2, 3] 2 := by
  refine ⟨by decide, ?_⟩
  have h : changeSet ![(1 : ℤ), 2, 2, 3] 2 = {1} := by decide
  rw [h, coe_singleton]
  exact Set.ordConnected_singleton

/-- Its third vector is gappy. -/
theorem isGappy_example : IsGappy ![(1 : ℤ), 2, 2, 3] 3 := by
  refine ⟨by decide, fun h => ?_⟩
  have h1 : changeSet ![(1 : ℤ), 2, 2, 3] 3 = {0, 2} := by decide
  have h2 := h.out (x := 0) (by simp [h1]) (y := 2) (by simp [h1]) (show (1 : Fin 4) ∈ Set.Icc 0 2 by decide)
  simp [h1] at h2

end Published3.ChangemakerSanity
