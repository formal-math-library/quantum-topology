import Canon.Topology.Knot.Braid.Dehornoy
import Canon.Lemmas.Braid.Dehornoy.CoxeterBraidGroup
import Canon.Lemmas.BraidGroup.SigmaWord

namespace BraidGroup

open SigmaWord

/-- The word `σ₂⁻¹ σ₁⁻¹ σ₂²` of `B_3` is `1`-negative (index `0` here), so its braid is. -/
theorem isSigmaNegativeAt_example_three :
    IsSigmaNegativeAt (0 : Fin (3 - 1))
      (ofWord 3 [(1, false), (0, false), (1, true), (1, true)]) :=
  ⟨_, by decide, rfl⟩

/-- The word `σ₂⁻¹ σ₃⁻¹ σ₁ σ₂⁻¹ σ₁ σ₃ σ₂` of `B_4` is `σ₁`-positive (index `0` here), so its
braid is. -/
theorem isSigmaPositiveAt_example_four :
    IsSigmaPositiveAt (0 : Fin (4 - 1))
      (ofWord 4 [(1, false), (2, false), (0, true), (1, false), (0, true), (2, true),
        (1, true)]) :=
  ⟨_, by decide, rfl⟩

/-- Each generator is positive at its own index, and its inverse is negative there. -/
theorem isSigmaPositiveAt_sigma {n : ℕ} (i : Fin (n - 1)) :
    IsSigmaPositiveAt i (sigma i) ∧ IsSigmaNegativeAt i (sigma i)⁻¹ :=
  ⟨⟨[(i, true)], ⟨by simp, by simp, by simp⟩, by simp [ofWord]⟩,
    ⟨[(i, false)], ⟨by simp, by simp, by simp⟩, by simp [ofWord]⟩⟩

/-- Generators of larger index may occur with either sign: `σ₁ σ₂` and `σ₁ σ₂⁻¹` are both
positive at the first index in `B_3`, and `σ₁⁻¹ σ₂` is negative there. -/
theorem isSigmaPositiveAt_sigma_mul_sigma :
    IsSigmaPositiveAt (0 : Fin (3 - 1)) (sigma 0 * sigma 1 : BraidGroup 3) ∧
      IsSigmaPositiveAt (0 : Fin (3 - 1)) (sigma 0 * (sigma 1)⁻¹ : BraidGroup 3) ∧
      IsSigmaNegativeAt (0 : Fin (3 - 1)) ((sigma 0)⁻¹ * sigma 1 : BraidGroup 3) :=
  ⟨⟨[(0, true), (1, true)], by decide, by simp [ofWord]⟩,
    ⟨[(0, true), (1, false)], by decide, by simp [ofWord]⟩,
    ⟨[(0, false), (1, true)], by decide, by simp [ofWord]⟩⟩

/-- Positivity of a braid asks for one positive word, not for all: the word `σ₁ σ₁⁻¹ σ₁` of
`B_2` is not a positive word, yet the braid it represents is positive. -/
theorem isSigmaPositiveAt_of_nonpositive_word :
    ¬ IsSigmaPositiveWord 2 0 [(0, true), (0, false), (0, true)] ∧
      IsSigmaPositiveAt (0 : Fin (2 - 1)) (ofWord 2 [(0, true), (0, false), (0, true)]) :=
  ⟨by decide, ⟨[(0, true)], by decide, by simp [ofWord]⟩⟩

/-- A braid is positive at `i` exactly when its inverse is negative at `i`: invert a word by
reversing it and changing the sign of every letter. -/
theorem isSigmaPositiveAt_iff_isSigmaNegativeAt_inv {n : ℕ} (i : Fin (n - 1))
    (β : BraidGroup n) : IsSigmaPositiveAt i β ↔ IsSigmaNegativeAt i β⁻¹ := by
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨invWord w, ⟨(mem_invWord w i false).2 h1, fun h => h2 ((mem_invWord w i true).1 h),
      fun a ha => ?_⟩, ofWord_invWord n w⟩
    exact h3 (a.1, !a.2) ((mem_invWord w a.1 a.2).1 ha)
  · rintro ⟨w, ⟨h1, h2, h3⟩, hw⟩
    refine ⟨invWord w, ⟨(mem_invWord w i true).2 h1, fun h => h2 ((mem_invWord w i false).1 h),
      fun a ha => ?_⟩, by rw [ofWord_invWord, hw, inv_inv]⟩
    exact h3 (a.1, !a.2) ((mem_invWord w a.1 a.2).1 ha)

/-- The braids positive at `i` are closed under multiplication: concatenate positive words. -/
theorem IsSigmaPositiveAt.mul {n : ℕ} {i : Fin (n - 1)} {β γ : BraidGroup n}
    (hβ : IsSigmaPositiveAt i β) (hγ : IsSigmaPositiveAt i γ) : IsSigmaPositiveAt i (β * γ) := by
  obtain ⟨v, ⟨h1, h2, h3⟩, rfl⟩ := hβ
  obtain ⟨w, ⟨-, k2, k3⟩, rfl⟩ := hγ
  refine ⟨v ++ w, ⟨List.mem_append_left _ h1, ?_, ?_⟩, ofWord_append n v w⟩
  · simp only [List.mem_append, not_or]
    exact ⟨h2, k2⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    exacts [h3 a ha, k3 a ha]

/-- The braids negative at `i` are closed under multiplication. -/
theorem IsSigmaNegativeAt.mul {n : ℕ} {i : Fin (n - 1)} {β γ : BraidGroup n}
    (hβ : IsSigmaNegativeAt i β) (hγ : IsSigmaNegativeAt i γ) : IsSigmaNegativeAt i (β * γ) := by
  obtain ⟨v, ⟨h1, h2, h3⟩, rfl⟩ := hβ
  obtain ⟨w, ⟨-, k2, k3⟩, rfl⟩ := hγ
  refine ⟨v ++ w, ⟨List.mem_append_left _ h1, ?_, ?_⟩, ofWord_append n v w⟩
  · simp only [List.mem_append, not_or]
    exact ⟨h2, k2⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    exacts [h3 a ha, k3 a ha]

/-- In `B_2`, the infinite cyclic group on `σ₁`, the power `σ₁ᵏ` is positive exactly when
`k > 0`. In particular the trivial braid and `σ₁⁻¹` are not positive. -/
theorem isSigmaPositiveAt_sigma_zpow_two_iff (k : ℤ) :
    IsSigmaPositiveAt (0 : Fin (2 - 1)) ((sigma 0 : BraidGroup 2) ^ k) ↔ 0 < k := by
  constructor
  · rintro ⟨w, ⟨h1, h2, -⟩, hw⟩
    have hall : ∀ a ∈ w, a = ((0 : Fin (2 - 1)), true) := by
      rintro ⟨j, b⟩ ha
      obtain rfl : j = 0 := Fin.ext (by have := j.isLt; show j.val = 0; omega)
      cases b
      · exact absurd ha h2
      · rfl
    rw [ofWord_eq_pow_of_forall_eq 2 0 w hall] at hw
    have hk := congrArg (fun x => Multiplicative.toAdd (exponentSum 2 x)) hw
    simp only [toAdd_exponentSum_sigma_pow, toAdd_exponentSum_sigma_zpow] at hk
    have hpos : 0 < w.length := List.length_pos_of_mem h1
    omega
  · intro hk
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by omega
    refine ⟨List.replicate m (0, true), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact List.mem_replicate.2 ⟨by omega, rfl⟩
    · intro h
      exact absurd (List.eq_of_mem_replicate h) (by decide)
    · intro a _
      exact Fin.zero_le _
    · rw [ofWord_eq_pow_of_forall_eq 2 0 _ fun a ha => List.eq_of_mem_replicate ha]
      simp

/-- In `B_2` the power `σ₁ᵏ` is negative exactly when `k < 0`. -/
theorem isSigmaNegativeAt_sigma_zpow_two_iff (k : ℤ) :
    IsSigmaNegativeAt (0 : Fin (2 - 1)) ((sigma 0 : BraidGroup 2) ^ k) ↔ k < 0 := by
  rw [← inv_inv ((sigma 0 : BraidGroup 2) ^ k), ← isSigmaPositiveAt_iff_isSigmaNegativeAt_inv,
    ← zpow_neg, isSigmaPositiveAt_sigma_zpow_two_iff]
  omega

/-- The trivial braid of `B_2` is neither positive nor negative. -/
theorem not_isSigmaPositiveAt_one_two :
    ¬ IsSigmaPositiveAt (0 : Fin (2 - 1)) (1 : BraidGroup 2) ∧
      ¬ IsSigmaNegativeAt (0 : Fin (2 - 1)) (1 : BraidGroup 2) := by
  have h1 := isSigmaPositiveAt_sigma_zpow_two_iff 0
  have h2 := isSigmaNegativeAt_sigma_zpow_two_iff 0
  rw [zpow_zero] at h1 h2
  exact ⟨fun h => absurd (h1.1 h) (by decide), fun h => absurd (h2.1 h) (by decide)⟩

/-- No generator of smaller index may occur: in `B_3` the generator `σ₁` is not positive at
the second index, where the positive braids are the positive powers of `σ₂`. -/
theorem not_isSigmaPositiveAt_one_sigma_zero :
    ¬ IsSigmaPositiveAt (1 : Fin (3 - 1)) (sigma 0 : BraidGroup 3) := by
  rintro ⟨w, ⟨h1, h2, h3⟩, hw⟩
  have hall : ∀ a ∈ w, a = ((1 : Fin (3 - 1)), true) := by
    rintro ⟨j, b⟩ ha
    have hj : (1 : Fin (3 - 1)) ≤ j := h3 _ ha
    obtain rfl : j = 1 := by
      apply Fin.ext
      have := j.isLt
      have hj' : ((1 : Fin (3 - 1)) : ℕ) ≤ j.val := hj
      have h1' : ((1 : Fin (3 - 1)) : ℕ) = 1 := rfl
      show j.val = 1
      omega
    cases b
    · exact absurd ha h2
    · rfl
  rw [ofWord_eq_pow_of_forall_eq 3 1 w hall] at hw
  have hk := congrArg (fun x => Multiplicative.toAdd (exponentSum 3 x)) hw
  simp only [toAdd_exponentSum_sigma_pow, exponentSum_sigma, toAdd_ofAdd] at hk
  have hlen : w.length = 1 := by exact_mod_cast hk
  rw [hlen, pow_one] at hw
  exact sigma_zero_ne_sigma_one hw.symm

/-! ### Positive and negative braids: Dehornoy's properties -/

/-- The word predicate agrees with the one of the braid group of Artin's presentation. -/
theorem isSigmaPositiveWord_iff_braid {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    IsSigmaPositiveWord n i w ↔ Braid.IsSigmaPositiveWord i w :=
  Iff.rfl

/-- A braid is positive at `i` exactly when its image in the braid group of Artin's presentation
is the product of the letters of a `σ_i`-positive word. -/
theorem isSigmaPositiveAt_iff_exists_artin {n : ℕ} (i : Fin (n - 1)) (β : BraidGroup n) :
    IsSigmaPositiveAt i β ↔ ∃ w : List (Fin (n - 1) × Bool), Braid.IsSigmaPositiveWord i w ∧
      (w.map fun p => cond p.2 (Braid.BraidGroup.σ p.1) (Braid.BraidGroup.σ p.1)⁻¹).prod =
        artinEquiv n β :=
  isSigmaPositiveAt_iff_artin

/-- Dehornoy's property A: a braid that is positive at some index is not trivial, and neither is
one that is negative at some index. -/
theorem ne_one_of_isSigmaPositiveAt {n : ℕ} {i : Fin (n - 1)} {β : BraidGroup n} :
    (IsSigmaPositiveAt i β → β ≠ 1) ∧ (IsSigmaNegativeAt i β → β ≠ 1) :=
  ⟨IsSigmaPositiveAt.ne_one, IsSigmaNegativeAt.ne_one⟩

/-- A braid that is positive at some index is not negative at any index. -/
theorem not_isSigmaNegativeAt_of_isSigmaPositiveAt {n : ℕ} {i j : Fin (n - 1)}
    {β : BraidGroup n} (h : IsSigmaPositiveAt i β) : ¬ IsSigmaNegativeAt j β :=
  h.not_isSigmaNegativeAt

/-- The index at which a braid is positive is determined by the braid. -/
theorem eq_of_isSigmaPositiveAt {n : ℕ} {i j : Fin (n - 1)} {β : BraidGroup n}
    (hi : IsSigmaPositiveAt i β) (hj : IsSigmaPositiveAt j β) : i = j :=
  hi.index_unique hj

/-- Dehornoy's property C: every braid is trivial, positive at some index, or negative at some
index. -/
theorem eq_one_or_exists_isSigmaPositiveAt_or_exists_isSigmaNegativeAt {n : ℕ}
    (β : BraidGroup n) :
    β = 1 ∨ (∃ i : Fin (n - 1), IsSigmaPositiveAt i β) ∨
      ∃ i : Fin (n - 1), IsSigmaNegativeAt i β :=
  eq_one_or_isSigmaPositiveAt_or_isSigmaNegativeAt β

/-! ### The Dehornoy cone -/

/-- Every generator lies in the Dehornoy cone. -/
theorem sigma_mem_dehornoyCone {n : ℕ} (i : Fin (n - 1)) : sigma i ∈ dehornoyCone n :=
  ⟨i, isSigmaPositiveAt_sigma_self i⟩

/-- The trivial braid does not lie in the Dehornoy cone. -/
theorem one_notMem_dehornoyCone (n : ℕ) : (1 : BraidGroup n) ∉ dehornoyCone n :=
  (isPositiveCone_dehornoyCone n).2.1

/-- The inverse of a generator does not lie in the Dehornoy cone. -/
theorem sigma_inv_notMem_dehornoyCone {n : ℕ} (i : Fin (n - 1)) :
    (sigma i)⁻¹ ∉ dehornoyCone n :=
  (isPositiveCone_dehornoyCone n).2.2.1 _ (sigma_mem_dehornoyCone i)

/-- For `n = 0` and `n = 1` there is no generator, and the Dehornoy cone is empty. -/
theorem dehornoyCone_zero_one_eq_empty : dehornoyCone 0 = ∅ ∧ dehornoyCone 1 = ∅ := by
  constructor <;> ext β <;> simp only [Set.mem_empty_iff_false, iff_false] <;>
    rintro ⟨i, -⟩ <;> exact i.elim0

/-- In `B_2` the Dehornoy cone consists of the positive powers of the generator. -/
theorem sigma_zpow_mem_dehornoyCone_two_iff (k : ℤ) :
    (sigma 0 : BraidGroup 2) ^ k ∈ dehornoyCone 2 ↔ 0 < k := by
  rw [← isSigmaPositiveAt_sigma_zpow_two_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    exact hi
  · exact fun h => ⟨0, h⟩

/-- In `B_3` the braids `σ₁ σ₂` and `σ₁ σ₂⁻¹` lie in the Dehornoy cone, and `σ₁⁻¹ σ₂` and
`σ₂ σ₁⁻¹` do not: only the sign of the generator of least index counts. -/
theorem mem_dehornoyCone_three_examples :
    (sigma 0 * sigma 1 : BraidGroup 3) ∈ dehornoyCone 3 ∧
      (sigma 0 * (sigma 1)⁻¹ : BraidGroup 3) ∈ dehornoyCone 3 ∧
      ((sigma 0)⁻¹ * sigma 1 : BraidGroup 3) ∉ dehornoyCone 3 ∧
      (sigma 1 * (sigma 0)⁻¹ : BraidGroup 3) ∉ dehornoyCone 3 := by
  obtain ⟨h1, h2, h3⟩ := isSigmaPositiveAt_sigma_mul_sigma
  refine ⟨⟨0, h1⟩, ⟨0, h2⟩, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact hi.not_isSigmaNegativeAt h3
  · rintro ⟨i, hi⟩
    refine hi.not_isSigmaNegativeAt (j := 0) (isSigmaNegativeAt_iff_inv.2 ?_)
    rw [mul_inv_rev, inv_inv]
    exact h2

/-- Dehornoy's theorem: the Dehornoy cone is a positive cone of `B_n`, for every `n`. -/
theorem dehornoyCone_isPositiveCone (n : ℕ) : Group.IsPositiveCone (dehornoyCone n) :=
  isPositiveCone_dehornoyCone n

/-- The Dehornoy cone corresponds to the `σ`-positive braids of the braid group of Artin's
presentation under the isomorphism matching the generators. -/
theorem mem_dehornoyCone_iff_isSigmaPositive_artinEquiv {n : ℕ} (β : BraidGroup n) :
    β ∈ dehornoyCone n ↔ (artinEquiv n β).IsSigmaPositive :=
  mem_dehornoyCone_iff_artin

/-- The Dehornoy cone of `B_3` is not invariant under conjugation: `σ₁ σ₂⁻¹` lies in it, and
its conjugate by `σ₁ σ₂ σ₁`, the braid `σ₂ σ₁⁻¹`, does not. -/
theorem conj_notMem_dehornoyCone_three :
    (sigma 0 * (sigma 1)⁻¹ : BraidGroup 3) ∈ dehornoyCone 3 ∧
      (sigma 0 * sigma 1 * sigma 0 * (sigma 0 * (sigma 1)⁻¹) * (sigma 0 * sigma 1 * sigma 0)⁻¹ :
        BraidGroup 3) ∉ dehornoyCone 3 := by
  rw [conj_mul_inv_eq_of_braid sigma_braid_three]
  exact ⟨mem_dehornoyCone_three_examples.2.1, mem_dehornoyCone_three_examples.2.2.2⟩

/-! ### The Dehornoy ordering -/

/-- Dehornoy's theorem: the Dehornoy ordering is a left ordering of `B_n`, for every `n`. -/
theorem dehornoyLT_isLeftOrdering (n : ℕ) :
    Group.IsLeftOrdering (DehornoyLT : BraidGroup n → BraidGroup n → Prop) :=
  isLeftOrdering_dehornoyLT n

/-- The positive cone of the Dehornoy ordering is the Dehornoy cone. -/
theorem positiveCone_dehornoyLT (n : ℕ) :
    Group.positiveCone (DehornoyLT : BraidGroup n → BraidGroup n → Prop) = dehornoyCone n := by
  ext β
  exact mem_dehornoyCone_iff_dehornoyLT_one.symm

/-- Every generator is larger than the trivial braid. -/
theorem dehornoyLT_one_sigma {n : ℕ} (i : Fin (n - 1)) : DehornoyLT 1 (sigma i) :=
  mem_dehornoyCone_iff_dehornoyLT_one.1 (sigma_mem_dehornoyCone i)

/-- A generator is larger than every power of a generator of larger index: `σ_j ^ k <_D σ_i`
for `i < j` and every integer `k`. In particular `σ_1 >_D σ_2 >_D ⋯ >_D σ_{n-1}`, and the
ordering is not Archimedean for `n ≥ 3`. -/
theorem dehornoyLT_sigma_zpow_sigma {n : ℕ} {i j : Fin (n - 1)} (hij : i < j) (k : ℤ) :
    DehornoyLT (sigma j ^ k) (sigma i) := by
  obtain ⟨w, hw, hk⟩ : ∃ w : List (Fin (n - 1) × Bool), (∀ a ∈ w, a.1 = j) ∧
      ofWord n w = (sigma j ^ k)⁻¹ := by
    rcases le_total 0 k with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      refine ⟨List.replicate m (j, false), fun a ha => by rw [List.eq_of_mem_replicate ha], ?_⟩
      rw [ofWord_eq_inv_pow_of_forall_eq n j _ fun a ha => List.eq_of_mem_replicate ha,
        List.length_replicate, zpow_natCast, inv_pow]
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h
      refine ⟨List.replicate m (j, true), fun a ha => by rw [List.eq_of_mem_replicate ha], ?_⟩
      rw [ofWord_eq_pow_of_forall_eq n j _ fun a ha => List.eq_of_mem_replicate ha,
        List.length_replicate, zpow_neg, inv_inv, zpow_natCast]
  refine ⟨i, w ++ [(i, true)], ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact absurd (hw _ h) (ne_of_lt hij)
    · simp at h
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rw [hw a ha]
      exact hij.le
    · rw [List.mem_singleton.1 ha]
  · rw [ofWord_append, hk]
    simp [ofWord]

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem dehornoyLT_mul_left {n : ℕ} (α β β' : BraidGroup n) :
    DehornoyLT (α * β) (α * β') ↔ DehornoyLT β β' :=
  dehornoyLT_mul_left_iff α β β'

/-- The Dehornoy ordering of `B_3` is not invariant under multiplication on the right:
`1 <_D σ₁ σ₂⁻¹`, and multiplication by `(σ₁ σ₂ σ₁)⁻¹` on the right reverses the inequality. -/
theorem not_dehornoyLT_mul_right :
    ∃ α β β' : BraidGroup 3, DehornoyLT β β' ∧ ¬ DehornoyLT (β * α) (β' * α) := by
  refine ⟨(sigma 0 * sigma 1 * sigma 0)⁻¹, 1, sigma 0 * (sigma 1)⁻¹,
    mem_dehornoyCone_iff_dehornoyLT_one.1 mem_dehornoyCone_three_examples.2.1, fun h => ?_⟩
  have h2 : (1 * (sigma 0 * sigma 1 * sigma 0 : BraidGroup 3)⁻¹)⁻¹ *
      (sigma 0 * (sigma 1)⁻¹ * (sigma 0 * sigma 1 * sigma 0)⁻¹) = sigma 1 * (sigma 0)⁻¹ := by
    rw [← conj_mul_inv_eq_of_braid sigma_braid_three]
    group
  exact mem_dehornoyCone_three_examples.2.2.2 (h2 ▸ h)

/-- In `B_2` the Dehornoy ordering of the powers of the generator is the ordering of the
exponents. -/
theorem dehornoyLT_sigma_zpow_two_iff (k l : ℤ) :
    DehornoyLT ((sigma 0 : BraidGroup 2) ^ k) (sigma 0 ^ l) ↔ k < l := by
  have h : ((sigma 0 : BraidGroup 2) ^ k)⁻¹ * sigma 0 ^ l = sigma 0 ^ (l - k) := by
    rw [← zpow_neg, ← zpow_add]
    congr 1
    ring
  show ((sigma 0 : BraidGroup 2) ^ k)⁻¹ * sigma 0 ^ l ∈ dehornoyCone 2 ↔ k < l
  rw [h, sigma_zpow_mem_dehornoyCone_two_iff]
  omega

/-- The braid of the word `σ₁² σ₂⁻¹ σ₁⁻¹` of `B_3` is smaller than the trivial braid, though the
word is neither positive nor negative: the braid is also that of the negative word
`σ₂⁻¹ σ₁⁻¹ σ₂²`. -/
theorem dehornoyLT_one_of_word_three :
    DehornoyLT (ofWord 3 [(0, true), (0, true), (1, false), (0, false)]) 1 ∧
      ofWord 3 [(0, true), (0, true), (1, false), (0, false)] ∉ dehornoyCone 3 := by
  have h : ofWord 3 [(0, true), (0, true), (1, false), (0, false)] =
      ofWord 3 [(1, false), (0, false), (1, true), (1, true)] := by
    simp only [ofWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      if_true, Bool.false_eq_true, if_false, ← mul_assoc]
    exact sq_mul_inv_mul_inv_eq_of_braid sigma_braid_three
  have hneg : IsSigmaPositiveAt (0 : Fin (3 - 1))
      (ofWord 3 [(0, true), (0, true), (1, false), (0, false)])⁻¹ := by
    rw [h]
    exact isSigmaNegativeAt_iff_inv.1 isSigmaNegativeAt_example_three
  refine ⟨?_, fun hpos => ?_⟩
  · show (ofWord 3 [(0, true), (0, true), (1, false), (0, false)])⁻¹ * 1 ∈ dehornoyCone 3
    rw [mul_one]
    exact ⟨0, hneg⟩
  · exact (isPositiveCone_dehornoyCone 3).2.2.1 _ hpos ⟨0, hneg⟩

/-- The Dehornoy ordering corresponds to the Dehornoy ordering of the braid group of Artin's
presentation under the isomorphism matching the generators. -/
theorem dehornoyLT_iff_dehornoyLT_artinEquiv {n : ℕ} (β β' : BraidGroup n) :
    DehornoyLT β β' ↔ Braid.BraidGroup.DehornoyLT (artinEquiv n β) (artinEquiv n β') :=
  dehornoyLT_iff_artin

end BraidGroup
