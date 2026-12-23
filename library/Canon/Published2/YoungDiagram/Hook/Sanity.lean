/-
Tests for hook partitions.
-/
import Canon.Published2.YoungDiagram.Hook
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Tests for hook partitions

Rows and columns of hooks, the hooks of a single row or column, the conjugate of a hook, and the
characterisation of the hooks as the nonempty diagrams that do not contain the second cell of the
diagonal. The sum of the powers `s ^ (2 c)` over the contents `c` of the cells is `s ^ (a - b)`
times a quantum integer.
-/

namespace Published2.YoungDiagram.HookSanity

open Finset

/-- The hook with arm `2` and leg `1`. -/
theorem cells_hook_two_one : (hook 2 1).cells = {(0, 0), (0, 1), (0, 2), (1, 0)} := by
  decide

variable (a b : ℕ)

/-- The cells of a hook. -/
theorem mem_hook {i j : ℕ} : (i, j) ∈ hook a b ↔ i = 0 ∧ j ≤ a ∨ j = 0 ∧ i ≤ b := by
  rw [← YoungDiagram.mem_cells, hook]
  simp only [mem_filter, mem_product, mem_range]
  omega

/-- The rows of a hook. -/
theorem rowLen_hook (i : ℕ) :
    (hook a b).rowLen i = if i = 0 then a + 1 else if i ≤ b then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_hook]
  split_ifs <;> omega

/-- The conjugate of the hook `(a|b)` is the hook `(b|a)`. -/
theorem transpose_hook : (hook a b).transpose = hook b a := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    mem_hook, mem_hook]
  omega

/-- A sum over the cells of a hook is a sum over its row and one over the rest of its column. -/
theorem sum_hook {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ c ∈ (hook a b).cells, f c = ∑ j ∈ range (a + 1), f (0, j) + ∑ i ∈ range b, f (i + 1, 0) := by
  have h1 : (hook a b).cells = (range (a + 1)).image (fun j => (0, j)) ∪
      (range b).image fun i => (i + 1, 0) := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, mem_hook]
    simp only [mem_union, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨j, by omega, rfl, rfl⟩
      · rcases i with - | i
        exacts [Or.inl ⟨0, by omega, rfl, rfl⟩, Or.inr ⟨i, by omega, rfl, rfl⟩]
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩) <;> omega
  rw [h1, sum_union, sum_image (by simp), sum_image (by simp)]
  rw [disjoint_left]
  simp

/-- A hook has `a + b + 1` cells. -/
theorem card_hook : (hook a b).card = a + b + 1 := by
  rw [YoungDiagram.card, card_eq_sum_ones, sum_hook]
  simp
  omega

/-- The hooks are the nonempty diagrams without the second cell of the diagonal. -/
theorem exists_eq_hook_iff {μ : YoungDiagram} :
    (∃ a b, μ = hook a b) ↔ (0, 0) ∈ μ ∧ (1, 1) ∉ μ := by
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [mem_hook]
  · rintro ⟨h0, h1⟩
    have hr : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.1 h0
    have hc : 0 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1 h0
    refine ⟨μ.rowLen 0 - 1, μ.colLen 0 - 1, YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_hook]
    rcases i with - | i
    · rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    rcases j with - | j
    · rw [YoungDiagram.mem_iff_lt_colLen]
      omega
    · refine iff_of_false (fun h => h1 (μ.isLowerSet ?_ h)) (by omega)
      exact ⟨by simp, by simp⟩

/-- The contents of the cells of a hook. -/
theorem sum_content_hook {R : Type*} [CommRing R] (s : Rˣ) :
    ∑ c ∈ (hook a b).cells, ((s ^ (2 * ((c.2 : ℤ) - c.1)) : Rˣ) : R) =
      ((s ^ ((a : ℤ) - b) : Rˣ) : R) * QuantumGroup.qInt s (a + b + 1) := by
  have h1 : ((a : ℤ) + b + 1).natAbs = a + 1 + b := by omega
  have h2 : ((a : ℤ) + b + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [sum_hook, QuantumGroup.qInt, h1, h2, Int.cast_one, one_mul, mul_sum,
    sum_range_add _ (a + 1) b, ← sum_range_reflect _ (a + 1)]
  congr 1 <;> refine sum_congr rfl fun k hk => ?_
  · rw [mem_range] at hk
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast [show a + 1 - 1 - k = a - k by omega, Nat.cast_sub (show k ≤ a by omega)]
    ring
  · rw [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end Published2.YoungDiagram.HookSanity
