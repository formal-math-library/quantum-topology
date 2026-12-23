import Canon.Published3.Combinatorics.MongeArray
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.InitialSeg
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of strict Monge arrays

* The identity is the only permutation of least weight, which fails for constant arrays.
* Consecutive rows and columns suffice; transposition and adding constants to rows and columns keep
  the property.
* The squares of the differences of the indices form a strict Monge array, their products do not.
-/

namespace Published3

open Finset

variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ] [AddCommGroup α] [LinearOrder α]
  [IsOrderedAddMonoid α]

/-- **The identity is the only permutation of least weight.** -/
theorem IsStrictMonge.sum_lt [Fintype ι] {φ : ι → ι → α} (h : IsStrictMonge φ)
    {σ : Equiv.Perm ι} (hσ : σ ≠ 1) : ∑ i, φ i i < ∑ i, φ i (σ i) := by
  have key : ∀ ρ : Equiv.Perm ι, (∀ ρ' : Equiv.Perm ι, ∑ i, φ i (ρ i) ≤ ∑ i, φ i (ρ' i)) →
      ρ = 1 := by
    intro ρ hρ
    by_contra hne
    obtain ⟨i, i', hi, hj⟩ : ∃ i i', i < i' ∧ ρ i' < ρ i := by
      by_contra hno
      push Not at hno
      have hmono : StrictMono ρ := fun i i' hi =>
        lt_of_le_of_ne (hno i i' hi) fun e => hi.ne (ρ.injective e)
      have h1 : hmono.orderIsoOfSurjective ρ ρ.surjective = OrderIso.refl ι := Subsingleton.elim _ _
      exact hne (Equiv.ext fun i => congrArg (fun e : ι ≃o ι => e i) h1)
    have h1 := h hi hj
    have h2 := hρ (ρ * Equiv.swap i i')
    have hmem : i' ∈ univ.erase i := mem_erase.2 ⟨hi.ne', mem_univ _⟩
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem,
      sum_congr (g := fun k => φ k ((ρ * Equiv.swap i i') k)) rfl fun k hk => ?_] at h2
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
      rw [← add_assoc, ← add_assoc, add_le_add_iff_right] at h2
      exact absurd h1 (not_lt.2 h2)
    · obtain ⟨h3, h4, -⟩ : k ≠ i' ∧ k ≠ i ∧ True := by simpa using hk
      simp [Equiv.swap_apply_of_ne_of_ne h4 h3]
  obtain ⟨τ, -, hτ⟩ := exists_min_image (univ : Finset (Equiv.Perm ι))
    (fun ρ => ∑ i, φ i (ρ i)) ⟨1, mem_univ _⟩
  obtain rfl := key τ fun ρ => hτ ρ (mem_univ _)
  refine lt_of_le_of_ne (hτ σ (mem_univ _)) fun e => hσ (key σ fun ρ => ?_)
  exact e.symm.le.trans (hτ ρ (mem_univ _))

/-- For a constant array all permutations have the same weight, and it is not strictly Monge. -/
theorem not_isStrictMonge_const (c : ℤ) : ¬ IsStrictMonge fun _ _ : Fin 2 => c := fun h =>
  lt_irrefl _ (h (show (0 : Fin 2) < 1 by decide) (show (0 : Fin 2) < 1 by decide))

/-- An array is strictly Monge when the difference of any two columns decreases. -/
theorem isStrictMonge_iff_strictAnti {φ : ι → κ → α} :
    IsStrictMonge φ ↔ ∀ ⦃j j'⦄, j < j' → StrictAnti fun i => φ i j' - φ i j := by
  have key : ∀ a b c d : α, a + b < c + d ↔ b - d < c - a := fun a b c d => by
    rw [sub_lt_iff_lt_add, sub_add_eq_add_sub, lt_sub_iff_add_lt, add_comm a b]
  exact ⟨fun h j j' hj i i' hi => (key _ _ _ _).1 (h hi hj),
    fun h i i' hi j j' hj => (key _ _ _ _).2 (h hj hi)⟩

omit [IsOrderedAddMonoid α] in
/-- The transpose of a strict Monge array is strictly Monge. -/
theorem IsStrictMonge.swap {φ : ι → κ → α} (h : IsStrictMonge φ) :
    IsStrictMonge fun j i => φ i j := fun j j' hj i i' hi => by
  rw [add_comm (φ i' j)]
  exact h hi hj

/-- Constants may be added to the rows and to the columns. -/
theorem isStrictMonge_add_iff {φ : ι → κ → α} (r : ι → α) (c : κ → α) :
    IsStrictMonge (fun i j => r i + φ i j + c j) ↔ IsStrictMonge φ := by
  have key : ∀ i i' j j', r i + φ i j + c j + (r i' + φ i' j' + c j') <
      r i + φ i j' + c j' + (r i' + φ i' j + c j) ↔ φ i j + φ i' j' < φ i j' + φ i' j :=
    fun i i' j j' => by
      have h1 : r i + φ i j + c j + (r i' + φ i' j' + c j') =
          r i + r i' + c j + c j' + (φ i j + φ i' j') := by abel
      have h2 : r i + φ i j' + c j' + (r i' + φ i' j + c j) =
          r i + r i' + c j + c j' + (φ i j' + φ i' j) := by abel
      rw [h1, h2, add_lt_add_iff_left]
  exact forall₂_congr fun i i' => forall_congr' fun _ => forall₂_congr fun j j' =>
    forall_congr' fun _ => key i i' j j'

/-- Consecutive rows and columns suffice. -/
theorem isStrictMonge_iff_succ {φ : ℕ → ℕ → α} :
    IsStrictMonge φ ↔ ∀ i j, φ i j + φ (i + 1) (j + 1) < φ i (j + 1) + φ (i + 1) j := by
  refine ⟨fun h i j => h (Nat.lt_succ_self i) (Nat.lt_succ_self j), fun h => ?_⟩
  have h1 : ∀ i, StrictAnti fun j => φ (i + 1) j - φ i j := fun i =>
    strictAnti_nat_of_succ_lt fun j => by
      have := h i j
      rw [sub_lt_sub_iff, add_comm (φ (i + 1) (j + 1)), add_comm (φ (i + 1) j)]
      exact this
  refine isStrictMonge_iff_strictAnti.2 fun j j' hj => strictAnti_nat_of_succ_lt fun i => ?_
  have h2 := h1 i hj
  rw [sub_lt_sub_iff] at h2 ⊢
  rw [add_comm (φ i j')]
  exact h2

/-- The squares of the differences of the indices form a strict Monge array. -/
theorem isStrictMonge_sq : IsStrictMonge fun i j : ℤ => (i - j) ^ 2 := fun i i' hi j j' hj => by
  nlinarith [mul_pos (sub_pos.2 hi) (sub_pos.2 hj)]

/-- The products of the indices do not: there the diagonal sums are the larger ones. -/
theorem not_isStrictMonge_mul : ¬ IsStrictMonge fun i j : ℤ => i * j := fun h =>
  absurd (h (zero_lt_one' ℤ) (zero_lt_one' ℤ)) (by decide)

end Published3
