import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Published.ToricCode.TorusLattice

/-!
# Tests for the two lattices of the toric code

The ends of the links are computed, and the incidence of links and sites is shown to be that of the
combinatorial map `CombinatorialMapB.squareTorus` and of its dual map.
-/

namespace Published.ToricCode.TorusLatticeSanity

open CombinatorialMapB

variable (L : ℕ) [NeZero L]

/-- The links of the square lattice lead to the right and upwards. -/
theorem torusLattice_ends (x y : ZMod L) :
    (torusLattice L).s (x, y, 0) = (x, y) ∧ (torusLattice L).t (x, y, 0) = (x + 1, y) ∧
      (torusLattice L).s (x, y, 1) = (x, y) ∧ (torusLattice L).t (x, y, 1) = (x, y + 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The links of the dual lattice lead downwards across the horizontal links and to the right
across the vertical ones. -/
theorem dualTorusLattice_ends (x y : ZMod L) :
    (dualTorusLattice L).s (x, y, 0) = (x, y) ∧ (dualTorusLattice L).t (x, y, 0) = (x, y - 1) ∧
      (dualTorusLattice L).s (x, y, 1) = (x - 1, y) ∧ (dualTorusLattice L).t (x, y, 1) = (x, y) :=
  ⟨rfl, Prod.ext (add_sub_cancel_right x 1) rfl, rfl, Prod.ext rfl (add_sub_cancel_right y 1)⟩

/-- The number of ends modulo 2 of a link at a site is that of the combinatorial map. -/
theorem torusLattice_incidence (e : ZMod L × ZMod L × Fin 2) (v : ZMod L × ZMod L) :
    ((if (torusLattice L).s e = v then 1 else 0) + if (torusLattice L).t e = v then 1 else 0) =
      (squareTorus L).star v e := by
  obtain ⟨x, y, k⟩ := e
  have h : (squareTorus L).edge (x, y, k.castAdd 2) = (x, y, k) := by fin_cases k <;> rfl
  rw [← h, star_edge, h]

/-- The number of ends modulo 2 of a dual link at a face is that of the dual combinatorial map. -/
theorem dualTorusLattice_incidence (e : ZMod L × ZMod L × Fin 2) (v : ZMod L × ZMod L) :
    ((if (dualTorusLattice L).s e = v then 1 else 0) +
      if (dualTorusLattice L).t e = v then 1 else 0) = (squareTorus L).dual.star v e := by
  obtain ⟨x, y, k⟩ := e
  have h : (squareTorus L).dual.edge (x, y, k.castAdd 2) = (x, y, k) := by fin_cases k <;> rfl
  rw [← h, star_edge, h]

end Published.ToricCode.TorusLatticeSanity
