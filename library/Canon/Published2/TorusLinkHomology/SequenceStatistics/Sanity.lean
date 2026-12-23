/-
Tests for the statistics of sequences of natural numbers.
-/
import Canon.Published2.TorusLinkHomology.SequenceStatistics
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Tests for the statistics of sequences of natural numbers

The numbers as counts of pairs, the sum over all natural numbers in place of the values, the
statistic `dinv`, constant and injective functions, and the series for two strands.
-/

namespace Published2.TorusLinkHomology.SequenceStatisticsSanity

open Finset

variable {n : ℕ}

private theorem card_lt_eq_choose (s : Finset (Fin n)) :
    #{p ∈ s ×ˢ s | p.1 < p.2} = s.card.choose 2 := by
  have h₁ : #{p ∈ s ×ˢ s | p.1 < p.2} = #{p ∈ s ×ˢ s | p.2 < p.1} :=
    card_bij (fun p _ => p.swap) (by simp +contextual) (by simp) fun p hp =>
      ⟨p.swap, by simpa [and_comm, and_left_comm, and_assoc] using hp, by simp⟩
  have h₂ : s.offDiag = {p ∈ s ×ˢ s | p.1 < p.2} ∪ {p ∈ s ×ˢ s | p.2 < p.1} := by
    ext p
    simp only [mem_offDiag, mem_union, mem_filter, mem_product, ← lt_or_lt_iff_ne]
    tauto
  have h₃ : Disjoint {p ∈ s ×ˢ s | p.1 < p.2} {p ∈ s ×ˢ s | p.2 < p.1} :=
    disjoint_filter.2 fun p _ h => h.le.not_gt
  have h₄ := s.offDiag_card
  rw [h₂, card_union_of_disjoint h₃, ← h₁] at h₄
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  omega

/-- The number `a(σ)` counts the pairs `i < j` with `σ(i) = σ(j)`. -/
theorem equalPairs_eq_card (σ : Fin n → ℕ) :
    equalPairs σ = #{p : Fin n × Fin n | p.1 < p.2 ∧ σ p.1 = σ p.2} := by
  rw [card_eq_sum_card_fiberwise (f := fun p => σ p.1) (t := univ.image σ)
    fun p _ => mem_coe.2 (mem_image_of_mem σ (mem_univ p.1))]
  refine sum_congr rfl fun k _ => ?_
  rw [← card_lt_eq_choose]
  congr 1
  ext p
  simp only [mem_filter, mem_product, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₃, h₁.trans h₂.symm⟩, h₁⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₃, h₂ ▸ h₃⟩, h₁⟩

/-- In the sum for `a(σ)` all natural numbers may be taken in place of the values of `σ`. -/
theorem equalPairs_eq_finsum (σ : Fin n → ℕ) :
    equalPairs σ = ∑ᶠ k : ℕ, (#{i | σ i = k}).choose 2 := by
  refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
  by_contra h
  refine hk ?_
  have : #{i | σ i = k} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi =>
    h (mem_coe.2 (mem_image.2 ⟨i, mem_univ i, hi⟩)))
  simp [this]

/-- Read backwards, the sum of the two numbers is Haglund's statistic `dinv`, the number of pairs
`i < j` with `σ(i) = σ(j)` or `σ(i) = σ(j) + 1`. -/
theorem dinv_eq (σ : Fin n → ℕ) :
    equalPairs (σ ∘ Fin.rev) + successorPairs (σ ∘ Fin.rev) =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ (σ p.1 = σ p.2 ∨ σ p.1 = σ p.2 + 1)} := by
  rw [equalPairs_eq_card, successorPairs, ← card_union_of_disjoint
    (disjoint_filter.2 fun p _ h h' => by omega)]
  refine card_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_union, mem_filter, mem_univ, true_and, Function.comp_apply] at hp ⊢
    rw [Fin.rev_lt_rev]
    rcases hp with hp | hp
    · exact ⟨hp.1, .inl hp.2.symm⟩
    · exact ⟨hp.1, .inr hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simpa [and_comm] using h
  · rintro ⟨a, b⟩ h
    refine ⟨(b.rev, a.rev), ?_, by simp⟩
    simp only [mem_union, mem_filter, mem_univ, true_and, Function.comp_apply, Fin.rev_rev,
      Fin.rev_lt_rev] at h ⊢
    rcases h with ⟨h₁, h₂ | h₂⟩
    · exact .inl ⟨h₁, h₂.symm⟩
    · exact .inr ⟨h₁, h₂⟩

/-- All pairs of places are equal for a constant function. -/
theorem equalPairs_const (k : ℕ) : equalPairs (fun _ : Fin n => k) = n.choose 2 := by
  rw [equalPairs_eq_card]
  simpa using card_lt_eq_choose (univ : Finset (Fin n))

/-- The number `a(σ)` vanishes exactly for the injective functions. -/
theorem equalPairs_eq_zero_iff (σ : Fin n → ℕ) : equalPairs σ = 0 ↔ Function.Injective σ := by
  rw [equalPairs_eq_card, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd ⟨hlt, hij⟩ (h (mem_univ (i, j)))
    · exact heq
    · exact absurd ⟨hgt, hij.symm⟩ (h (mem_univ (j, i)))
  · rintro h p - ⟨h₁, h₂⟩
    exact h₁.ne (h h₂)

/-- The number `a(σ)` does not depend on the order of the places. -/
theorem equalPairs_comp_perm (σ : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    equalPairs (σ ∘ e) = equalPairs σ := by
  rw [equalPairs_eq_finsum, equalPairs_eq_finsum]
  refine finsum_congr fun k => congrArg (Nat.choose · 2) ?_
  exact card_bij (fun i _ => e i) (by simp) (by simp) fun i hi => ⟨e.symm i, by simpa using hi, by simp⟩

/-- The sequence `1, 2, 2, 3`: one pair of equal values, and the pairs `1, 2`, `1, 2`, `2, 3`,
`2, 3`. -/
theorem values_example : equalPairs ![1, 2, 2, 3] = 1 ∧ successorPairs ![1, 2, 2, 3] = 4 := by
  decide

/-- The order matters for `b(σ)`. -/
theorem successorPairs_example : successorPairs ![3, 2, 2, 1] = 0 := by
  decide

/-- For two strands the variable `t` occurs exactly in the monomials of the functions with
`σ(2) = σ(1)` or `σ(2) = σ(1) + 1`, and there once. -/
theorem two_strands (σ : Fin 2 → ℕ) :
    equalPairs σ + successorPairs σ = if σ 1 = σ 0 ∨ σ 1 = σ 0 + 1 then 1 else 0 := by
  have h : ({p : Fin 2 × Fin 2 | p.1 < p.2} : Finset _) = {(0, 1)} := by decide
  rw [equalPairs_eq_card, successorPairs, ← filter_filter, ← filter_filter, h, filter_singleton,
    filter_singleton]
  split_ifs <;> simp_all

end Published2.TorusLinkHomology.SequenceStatisticsSanity
