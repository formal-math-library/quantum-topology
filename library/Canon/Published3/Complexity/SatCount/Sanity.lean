/-
Tests of the number of satisfying assignments.
-/
import Canon.Published3.Complexity.SatCount

/-!
# The number of satisfying assignments, tested

The numbers of a few formulas are computed, with variables that do not occur in the formula counted
too. The number is positive exactly for satisfiable formulas, it does not depend on the names of the
variables, and it is multiplicative for formulas without common variables.
-/

namespace Published3.SatCountSanity

open Std.Sat

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂)` has four satisfying assignments. -/
theorem satCount_two_clauses :
    satCount (⟨#[[((0 : Fin 3), true), (1, true)], [(0, false), (2, true)]]⟩ : CNF (Fin 3)) = 4 := by
  decide +kernel

/-- The formula `x₀` has two satisfying assignments in two variables, and one in one variable. -/
theorem satCount_literal :
    satCount (⟨#[[((0 : Fin 2), true)]]⟩ : CNF (Fin 2)) = 2 ∧
      satCount (⟨#[[((0 : Fin 1), true)]]⟩ : CNF (Fin 1)) = 1 := by
  constructor <;> decide +kernel

/-- A clause that holds for one of its two variables fails for one assignment of the four. -/
theorem satCount_clause :
    satCount (⟨#[[((0 : Fin 2), true), (1, false)]]⟩ : CNF (Fin 2)) = 3 := by
  decide +kernel

/-- The formula without clauses holds always. -/
theorem satCount_empty : satCount (CNF.empty : CNF α) = 2 ^ Fintype.card α := by
  simp [satCount]

/-- A formula with the empty clause never holds. -/
theorem satCount_add_nil (f : CNF α) : satCount (f.add []) = 0 := by
  simp [satCount]

/-- The number is positive exactly for satisfiable formulas. -/
theorem satCount_pos_iff (f : CNF α) : 0 < satCount f ↔ ∃ a, f.Sat a := by
  simp [satCount, Finset.card_pos, Finset.filter_nonempty_iff, CNF.sat_def]

/-- More clauses leave fewer satisfying assignments. -/
theorem satCount_append_le (f g : CNF α) : satCount (f ++ g) ≤ satCount f := by
  refine Finset.card_le_card fun a ha => ?_
  simp only [CNF.eval_append, Bool.and_eq_true, Finset.mem_filter_univ] at ha ⊢
  exact ha.1

/-- The names of the variables do not matter. -/
theorem satCount_relabel (e : α ≃ β) (f : CNF α) : satCount (f.relabel e) = satCount f := by
  refine Finset.card_equiv (e.symm.arrowCongr (Equiv.refl Bool)) fun a => ?_
  simp only [Finset.mem_filter_univ, CNF.eval_relabel]
  rfl

/-- For two formulas without common variables the numbers are multiplied. -/
theorem satCount_disjoint (f : CNF α) (g : CNF β) :
    satCount (f.relabel (Sum.inl : α → α ⊕ β) ++ g.relabel Sum.inr) = satCount f * satCount g := by
  rw [satCount, satCount, satCount, ← Finset.card_product]
  refine Finset.card_equiv (Equiv.sumArrowEquivProdArrow α β Bool) fun a => ?_
  simp only [CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true, Finset.mem_filter_univ,
    Finset.mem_product]
  rfl

end Published3.SatCountSanity
