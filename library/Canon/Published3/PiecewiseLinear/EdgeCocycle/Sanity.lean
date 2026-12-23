/-
Tests of the 1-cocycles on glued tetrahedra.
-/
import Canon.Lemmas.Links3.PiecewiseLinear.CocycleCover
import Canon.Published3.PiecewiseLinear.EdgeCocycle
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the 1-cocycles on glued tetrahedra

One tetrahedron with its corners rotated modulo `4` carries the 1-cocycle `j - i` with values in
`ℤ/4`, which is not exact. A tetrahedron folded to two vertices has a nonzero exact cocycle.
-/

namespace Published3

/-- The difference of two corners modulo `4` is a 1-cocycle on the tetrahedron glued by rotations.
-/
theorem isEdgeCocycle_rotation :
    IsEdgeCocycle rotationGluing fun _ i j => ((j : ℕ) - (i : ℕ) : ZMod 4) :=
  ⟨by decide, by decide⟩

/-- This cocycle is not exact: there is only one vertex. -/
theorem not_isExactCocycle_rotation :
    ¬IsExactCocycle rotationGluing fun _ i j => ((j : ℕ) - (i : ℕ) : ZMod 4) := by
  rintro ⟨h, hg, hc⟩
  have h1 := hg ((), 2) 0 (by decide)
  have h2 := hc () 0 1
  rw [show h () 1 = h () 0 from h1, sub_self] at h2
  revert h2
  decide

/-- The values `2 ^ j - 2 ^ i` add up along triangles, but the rotations do not preserve them. -/
theorem not_isEdgeCocycle_pow :
    ¬IsEdgeCocycle rotationGluing fun _ i j => (2 ^ (j : ℕ) - 2 ^ (i : ℕ) : ℤ) := fun h => by
  have := h.glue_eq ((), 0) 1 2 (by decide) (by decide)
  revert this
  decide

/-- A cochain with the value `1` on all edges does not add up along triangles. -/
theorem not_isEdgeCocycle_one : ¬IsEdgeCocycle rotationGluing fun _ _ _ => (1 : ℤ) := fun h => by
  have := h.add_eq () 0 1 2
  revert this
  decide

/-- On the tetrahedron folded to two vertices, the function with the values `0` and `1` at these has
the coboundary `1` on the edges from the first vertex to the second. -/
theorem isExactCocycle_folded :
    IsExactCocycle foldedGluing fun _ i j => (((j : ℕ) / 2 : ℕ) - ((i : ℕ) / 2 : ℕ) : ℤ) :=
  ⟨fun _ i => ((i : ℕ) / 2 : ℕ), by decide, fun _ _ _ => rfl⟩

/-- Every cochain that is alternating and has equal values on glued edges is not yet a cocycle: in
`ℤ/2` the value `1` on all edges does not add up along a triangle. -/
theorem not_isEdgeCocycle_alternating :
    ¬IsEdgeCocycle rotationGluing fun _ i j => (if i = j then 0 else 1 : ZMod 2) := fun h => by
  have := h.add_eq () 0 1 2
  revert this
  decide

variable {τ A : Type} [AddCommGroup A] {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A}

/-- The coboundaries are the differences of the functions on the vertices of the glued space. -/
theorem isExactCocycle_iff_vertices : IsExactCocycle g c ↔
    ∃ h : g.space → A, ∀ t i j, c t i j = h (g.vertex t j) - h (g.vertex t i) :=
  isExactCocycle_iff

/-- Every coboundary is a cocycle. -/
theorem isEdgeCocycle_of_exact (h : IsExactCocycle g c) : IsEdgeCocycle g c :=
  h.isEdgeCocycle

end Published3
