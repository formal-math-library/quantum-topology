/-
Tests for the positive roots of type B.
-/
import Canon.Published3.RootSystem.PositiveRootsB
import Canon.Lemmas.Links3.RootSystem.TypeB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the positive roots of type `B`

* There are `n²` positive roots, and their sum is `(2n - 1, 2n - 3, …, 1)`, twice the vector `ρ`.
* The four positive roots of type `B₂`; the vectors `2 ε_i`, which are roots of type `C_n`, and the
  negatives of positive roots are no positive roots.
* Every positive root is a sum of simple roots; the product of the sines of the positive roots, from
  which the quantum dimensions are made.
-/

namespace Published3.PositiveRootsBSanity

open EuclideanSpace (single)

variable {n : ℕ}

/-- The positive root of a pair of indices: `ε_i` for `(i, i)`, `ε_i - ε_j` for `i < j`, and
`ε_j + ε_i` for `j < i`. -/
noncomputable def rootOfPair (p : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) :=
  if p.1 = p.2 then single p.1 1
  else if p.1 < p.2 then single p.1 1 - single p.2 1 else single p.2 1 + single p.1 1

theorem rootOfPair_self (i : Fin n) : rootOfPair (i, i) = single i 1 := if_pos rfl

theorem rootOfPair_of_lt {i j : Fin n} (h : i < j) :
    rootOfPair (i, j) = single i 1 - single j 1 := by
  rw [rootOfPair, if_neg h.ne, if_pos h]

theorem rootOfPair_of_gt {i j : Fin n} (h : i < j) :
    rootOfPair (j, i) = single i 1 + single j 1 := by
  rw [rootOfPair, if_neg h.ne', if_neg h.not_gt]

/-- The positive roots are the roots of the pairs of indices. -/
theorem range_rootOfPair : Set.range (rootOfPair (n := n)) = positiveRootsB n := by
  ext α
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr ⟨i, j, h, Or.inl (rootOfPair_of_lt h)⟩
    · exact Or.inl ⟨i, rootOfPair_self i⟩
    · exact Or.inr ⟨j, i, h, Or.inr (rootOfPair_of_gt h)⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl | rfl⟩)
    · exact ⟨(i, i), rootOfPair_self i⟩
    · exact ⟨(i, j), rootOfPair_of_lt h⟩
    · exact ⟨(j, i), rootOfPair_of_gt h⟩

/-- The sum of the coordinates of a positive root is `1`, `0` or `2`. -/
theorem sum_rootOfPair (i j : Fin n) :
    ∑ k, rootOfPair (i, j) k = if i = j then 1 else if i < j then 0 else 2 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [rootOfPair_of_lt h, h, h.ne]
  · simp [rootOfPair_self]
  · simp [rootOfPair_of_gt h, h.ne', h.not_gt, Finset.sum_add_distrib]
    norm_num

/-- Different pairs have different roots. -/
theorem rootOfPair_injective : Function.Injective (rootOfPair (n := n)) := by
  rintro ⟨i, j⟩ ⟨a, b⟩ h
  have hs : (if i = j then (1 : ℝ) else if i < j then 0 else 2) =
      if a = b then 1 else if a < b then 0 else 2 := by
    rw [← sum_rootOfPair, ← sum_rootOfPair, h]
  have hc : ∀ k, rootOfPair (i, j) k = rootOfPair (a, b) k := fun k => by rw [h]
  rcases lt_trichotomy i j with h1 | rfl | h1 <;> rcases lt_trichotomy a b with h2 | rfl | h2
  · have hi := hc i
    have hj := hc j
    simp only [rootOfPair_of_lt h1, rootOfPair_of_lt h2, PiLp.sub_apply, PiLp.single_apply,
      h1.ne, h1.ne', if_true, if_false] at hi hj
    have h3 : i = a := by
      by_contra h3
      rw [if_neg h3] at hi
      split_ifs at hi <;> norm_num at hi
    have h4 : j = b := by
      by_contra h4
      rw [if_neg h4] at hj
      split_ifs at hj <;> norm_num at hj
    rw [h3, h4]
  · simp [h1, h1.ne] at hs
  · simp [h1, h1.ne, h2.ne', h2.not_gt] at hs
  · simp [h2, h2.ne] at hs
  · have hi := hc i
    simp only [rootOfPair_self, PiLp.single_apply, if_true] at hi
    split_ifs at hi with h3
    · rw [h3]
    · norm_num at hi
  · simp [h2.ne', h2.not_gt] at hs
  · simp [h1.ne', h1.not_gt, h2, h2.ne] at hs
  · simp [h1.ne', h1.not_gt] at hs
  · have hi := hc i
    have hj := hc j
    simp only [rootOfPair_of_gt h1, rootOfPair_of_gt h2, PiLp.add_apply, PiLp.single_apply,
      h1.ne, h1.ne', if_true, if_false] at hi hj
    have h3 : i = a ∨ i = b := by
      by_contra! h3
      rw [if_neg h3.1, if_neg h3.2] at hi
      norm_num at hi
    have h4 : j = a ∨ j = b := by
      by_contra! h4
      rw [if_neg h4.1, if_neg h4.2] at hj
      norm_num at hj
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · rfl
    · exact absurd h1 h2.not_gt
    · exact absurd h1 (lt_irrefl _)

/-- There are `n²` positive roots. -/
theorem ncard_positiveRootsB (n : ℕ) : (positiveRootsB n).ncard = n ^ 2 := by
  rw [← range_rootOfPair, ← Set.image_univ, Set.ncard_image_of_injective _ rootOfPair_injective,
    Set.ncard_univ, Nat.card_prod, Nat.card_fin, sq]

/-- The sum of the positive roots is the vector `(2n - 1, 2n - 3, …, 1)`, which is `2ρ`. -/
theorem finsum_positiveRootsB (n : ℕ) :
    ∑ᶠ α ∈ positiveRootsB n, α = ∑ i : Fin n, (2 * n - 1 - 2 * (i : ℕ) : ℝ) • single i 1 := by
  rw [← range_rootOfPair, finsum_mem_range rootOfPair_injective, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type]
  have h (i j : Fin n) :
      rootOfPair (i, j) + rootOfPair (j, i) = (if i ≤ j then (2 : ℝ) else 0) • single i 1 +
        (if j < i then (2 : ℝ) else 0) • single j 1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [rootOfPair_of_lt h, rootOfPair_of_gt h, h.le, h.not_gt, two_smul]
    · simp [rootOfPair_self, two_smul]
    · simp [rootOfPair_of_lt h, rootOfPair_of_gt h, h, h.not_ge, two_smul]
  have h1 (i : Fin n) : (∑ j : Fin n, if i ≤ j then (2 : ℝ) else 0) = 2 * (n - (i : ℕ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_le_eq_Ici, Fin.card_Ici, nsmul_eq_mul,
      Nat.cast_sub i.isLt.le, mul_comm]
  have h2 (i : Fin n) : (∑ j : Fin n, if i < j then (2 : ℝ) else 0) = 2 * (n - 1 - (i : ℕ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul,
      Nat.sub_sub, Nat.cast_sub (by omega), mul_comm]
    push_cast
    ring
  have h3 : (2 : ℝ) • ∑ i, ∑ j, rootOfPair (i, j) =
      (2 : ℝ) • ∑ i : Fin n, (2 * n - 1 - 2 * (i : ℕ) : ℝ) • single i 1 := by
    calc (2 : ℝ) • ∑ i, ∑ j, rootOfPair (i, j)
        = ∑ i, ∑ j, (rootOfPair (i, j) + rootOfPair (j, i)) := by
          simp only [Finset.sum_add_distrib]
          rw [two_smul, Finset.sum_comm (f := fun i j => rootOfPair (j, i))]
      _ = ∑ i : Fin n, ((∑ j : Fin n, if i ≤ j then (2 : ℝ) else 0) +
            ∑ j : Fin n, if i < j then (2 : ℝ) else 0) • single i 1 := by
          simp only [h, Finset.sum_add_distrib, add_smul, Finset.sum_smul]
          rw [Finset.sum_comm (f := fun i j : Fin n => (if j < i then (2 : ℝ) else 0) • single j 1)]
      _ = _ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1, h2, smul_smul]
          congr 1
          ring
  exact smul_right_injective _ two_ne_zero h3

/-- The four positive roots of type `B₂`. -/
theorem positiveRootsB_two :
    positiveRootsB 2 = {!₂[1, 0], !₂[0, 1], !₂[1, -1], !₂[1, 1]} := by
  have h0 : single (0 : Fin 2) (1 : ℝ) = !₂[1, 0] := by ext k; fin_cases k <;> simp
  have h1 : single (1 : Fin 2) (1 : ℝ) = !₂[0, 1] := by ext k; fin_cases k <;> simp
  have h2 : !₂[(1 : ℝ), 0] - !₂[0, 1] = !₂[1, -1] := by ext k; fin_cases k <;> simp
  have h3 : !₂[(1 : ℝ), 0] + !₂[0, 1] = !₂[1, 1] := by ext k; fin_cases k <;> simp
  ext α
  simp only [positiveRootsB, Set.mem_union, Set.mem_ofPred_eq, Fin.exists_fin_two, h0, h1, h2, h3,
    Set.mem_insert_iff, Set.mem_singleton_iff, lt_irrefl, false_and, false_or, or_false, or_assoc,
    Fin.zero_lt_one, true_and, Fin.not_lt_zero]

/-- The vector `2 ε_i`, a root of type `C_n`, is no positive root of type `B_n`. -/
theorem two_smul_notMem (i : Fin n) : (2 : ℝ) • single i 1 ∉ positiveRootsB n := by
  rw [← range_rootOfPair]
  rintro ⟨⟨a, b⟩, h⟩
  have hi := congrArg (fun α => α i) h
  simp only [PiLp.smul_apply, PiLp.single_apply, if_true] at hi
  rcases lt_trichotomy a b with h1 | rfl | h1
  · simp only [rootOfPair_of_lt h1, PiLp.sub_apply, PiLp.single_apply] at hi
    split_ifs at hi <;> norm_num at hi
  · simp only [rootOfPair_self, PiLp.single_apply] at hi
    split_ifs at hi <;> norm_num at hi
  · simp only [rootOfPair_of_gt h1, PiLp.add_apply, PiLp.single_apply] at hi
    split_ifs at hi with h2 h3
    · exact h1.ne (h2.symm.trans h3)
    all_goals norm_num at hi

/-- The negative of a positive root is no positive root. -/
theorem neg_notMem {α : EuclideanSpace ℝ (Fin n)} (h : α ∈ positiveRootsB n) :
    -α ∉ positiveRootsB n := by
  have key : ∀ β ∈ positiveRootsB n, 0 < ∑ k : Fin n, (n - (k : ℕ) : ℝ) * β k := by
    rintro β (⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩)
    · have := i.isLt
      simp [this]
    · simp [mul_sub, Finset.sum_sub_distrib, hij]
    · have hi : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.isLt
      have hj : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
      simp only [PiLp.add_apply, PiLp.single_apply, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith
  intro h'
  have h1 := key _ h
  have h2 := key _ h'
  simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib] at h2
  linarith

/-- A positive root is a sum of simple roots. -/
theorem exists_eq_sum_simpleRoot {α : EuclideanSpace ℝ (Fin n)} (h : α ∈ positiveRootsB n) :
    ∃ c : Fin n → ℕ, ∀ l, α l = ∑ i : Fin n, c i * (ClassicalSeries.B.simpleRoot n i l : ℝ) := by
  suffices h' : ∃ y : Fin n → ℤ, (∀ l, α l = y l) ∧ ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, y j by
    obtain ⟨y, h1, h2⟩ := h'
    refine ⟨fun i => (∑ j ∈ Finset.Iic i, y j).toNat, fun l => ?_⟩
    rw [h1, ← TypeB.sum_sum_mul_simpleRoot y l, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (h2 i)).symm
  have hs (i j : Fin n) : 0 ≤ (Pi.single i 1 : Fin n → ℤ) j := by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
  · refine ⟨Pi.single i 1, fun l => by simp [Pi.single_apply], fun k => ?_⟩
    exact Finset.sum_nonneg fun j _ => hs i j
  · refine ⟨Pi.single i 1 - Pi.single j 1, fun l => by simp [Pi.single_apply], fun k => ?_⟩
    simp only [Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_Iic]
    split_ifs with h1 h2 h2 <;> first | exact absurd (hij.le.trans h2) h1 | norm_num
  · refine ⟨Pi.single i 1 + Pi.single j 1, fun l => by simp [Pi.single_apply], fun k => ?_⟩
    exact Finset.sum_nonneg fun l _ => add_nonneg (hs i l) (hs j l)

/-- The product of the sines of the positive roots, which is the numerator of a quantum
dimension. -/
theorem finprod_sin_eq (m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∏ᶠ β ∈ positiveRootsB n, Real.sin (Real.pi * inner ℝ β x / m) =
      ∏ i, (Real.sin (Real.pi * x i / m) * ∏ j ∈ Finset.Ioi i,
        Real.sin (Real.pi * (x i - x j) / m) * Real.sin (Real.pi * (x i + x j) / m)) := by
  set f : Fin n → Fin n → ℝ := fun i j =>
    Real.sin (Real.pi * inner ℝ (rootOfPair (i, j)) x / m) with hf
  have h1 (i : Fin n) : f i i = Real.sin (Real.pi * x i / m) := by
    rw [hf]
    simp only [rootOfPair_self, EuclideanSpace.inner_single_left, map_one, one_mul]
  have h2 {i j : Fin n} (h : i < j) : f i j = Real.sin (Real.pi * (x i - x j) / m) := by
    rw [hf]
    simp only [rootOfPair_of_lt h, inner_sub_left, EuclideanSpace.inner_single_left, map_one,
      one_mul]
  have h3 {i j : Fin n} (h : i < j) : f j i = Real.sin (Real.pi * (x i + x j) / m) := by
    rw [hf]
    simp only [rootOfPair_of_gt h, inner_add_left, EuclideanSpace.inner_single_left, map_one,
      one_mul]
  have h4 (i : Fin n) : ∏ j, f i j =
      f i i * (∏ j ∈ Finset.Ioi i, f i j) * ∏ j ∈ Finset.Iio i, f i j := by
    have h (j : Fin n) : f i j = (if j = i then f i j else 1) * (if i < j then f i j else 1) *
        if j < i then f i j else 1 := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne', h.not_gt]
      · simp
      · simp [h, h.ne, h.not_gt]
    rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter, Finset.filter_lt_eq_Ioi,
      Finset.filter_gt_eq_Iio, Finset.filter_eq', if_pos (Finset.mem_univ i),
      Finset.prod_singleton]
  rw [← range_rootOfPair, finprod_mem_range rootOfPair_injective, finprod_eq_prod_of_fintype,
    Fintype.prod_prod_type, Finset.prod_congr rfl fun i _ => h4 i, Finset.prod_mul_distrib,
    Finset.prod_comm' (s := Finset.univ) (t := Finset.Iio) (s' := Finset.Ioi) (t' := Finset.univ)
      (by simp), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h1, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  rw [h2 (Finset.mem_Ioi.1 hj), h3 (Finset.mem_Ioi.1 hj)]

end Published3.PositiveRootsBSanity
