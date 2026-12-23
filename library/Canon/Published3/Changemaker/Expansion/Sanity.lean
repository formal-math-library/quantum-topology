/-
Tests for expansions of standard bases.
-/
import Canon.Published3.Changemaker.Expansion

/-!
# Tests for expansions

A changemaker is a weight expansion, a list of side lengths of the squares that tile a rectangle, if
and only if its standard basis is built from the empty one by expansions.
-/

namespace Published3.Changemaker.ExpansionTest

/-- The weight expansion of a rectangle with the sides `25` and `59`. -/
theorem weight_expansion : ∀ m : Fin 9, m ≠ 0 →
    IsExpansionAt ![1, 1, 2, 2, 2, 7, 9, 9, 25] m := by
  decide +kernel

/-- There are four weight expansions with four entries.  They are the vectors `(1, a, b, c)`, here
with entries up to `5`, such that all `S_m` are expansions. -/
theorem four_entries : ∀ a b c : Fin 6,
    (∀ m : Fin 4, m ≠ 0 → IsExpansionAt ![1, a.val, b.val, c.val] m) ↔
      (a, b, c) ∈ [(1, 1, 1), (1, 1, 3), (1, 2, 2), ((1 : Fin 6), (2 : Fin 6), (3 : Fin 6))] := by
  decide +kernel

open Matrix in
/-- A vector that is added by an expansion has a product other than zero with at most one of the
vectors before it. -/
theorem one_neighbour : ∀ a b c : Fin 6, IsExpansionAt ![1, a.val, b.val, c.val] 3 →
    standardVector ![1, a.val, b.val, c.val] 3 ⬝ᵥ standardVector ![1, a.val, b.val, c.val] 1 = 0 ∨
      standardVector ![1, a.val, b.val, c.val] 3 ⬝ᵥ
        standardVector ![1, a.val, b.val, c.val] 2 = 0 := by
  decide +kernel

/-- The vectors `-e₂ + e₁` and `-e₂ + e₁ + e₀` are expansions of the tight vector `-e₁ + 2 e₀`. -/
theorem after_tight : IsExpansionAt ![1, 2, 2] 2 ∧ IsExpansionAt ![1, 2, 3] 2 := by
  decide +kernel

/-- A gappy vector, here `-e₃ + e₂ + e₀`, is never added by an expansion. -/
theorem not_gappy : ¬ IsExpansionAt ![1, 2, 2, 3] 3 := by
  decide +kernel

end Published3.Changemaker.ExpansionTest
