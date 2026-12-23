import Canon.Published.ToricCode.SpacetimeLattice
import Canon.Published.ToricCode.TorusLattice
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the space-time lattice

For the toric code the space-time lattice is the simple cubic lattice that is periodic in the two
directions of space. Its links are counted, and it is shown which sites they join.
-/

namespace Published.ToricCode.SpacetimeLatticeSanity

section Torus

variable (L T : ℕ) [NeZero L]

/-- The space-time lattice of the toric code has `3 L² T` links: `2 L² T` horizontal and `L² T`
vertical ones. -/
theorem card_links : Fintype.card (spacetimeLattice (torusLattice L) T).I₁ =
    2 * L ^ 2 * T + L ^ 2 * T := by
  simp only [Fintype.card_prod, Fintype.card_sum, ZMod.card, Fintype.card_fin]
  ring

variable {L T}

/-- The links of the space-time lattice of the toric code are those of a simple cubic lattice: from
each site one link leads one step further in each of the two directions of space, except in the last
slice, and one link leads to the same place at the next time. -/
theorem exists_link_iff (a b : (ZMod L × ZMod L) × Fin (T + 1)) :
    (∃ l, (spacetimeLattice (torusLattice L) T).s l = a ∧
      (spacetimeLattice (torusLattice L) T).t l = b) ↔
      (a.2 : ℕ) < T ∧ (b = ((a.1.1 + 1, a.1.2), a.2) ∨ b = ((a.1.1, a.1.2 + 1), a.2) ∨
        b.1 = a.1 ∧ (b.2 : ℕ) = a.2 + 1) := by
  constructor
  · rintro ⟨⟨⟨x, y, k⟩ | x, t⟩, rfl, rfl⟩
    · refine ⟨t.2, ?_⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact ⟨t.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · obtain ⟨⟨x, y⟩, t⟩ := a
    rintro ⟨ht, rfl | rfl | ⟨h, h'⟩⟩
    · exact ⟨(.inl (x, y, 0), ⟨t, ht⟩), rfl, rfl⟩
    · exact ⟨(.inl (x, y, 1), ⟨t, ht⟩), rfl, rfl⟩
    · exact ⟨(.inr (x, y), ⟨t, ht⟩), rfl, Prod.ext h.symm (Fin.ext h'.symm)⟩

end Torus

end Published.ToricCode.SpacetimeLatticeSanity
