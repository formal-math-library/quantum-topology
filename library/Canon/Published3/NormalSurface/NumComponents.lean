import Canon.NormalSurface.Gluing

/-!
# The number of components of a normal surface given by its coordinates

A normal surface in a triangulated 3-manifold is known up to normal isotopy from its coordinates,
the numbers of its pieces of each type in each tetrahedron.  So the coordinates determine the number
of its connected components, which the algorithm of Agol, Hass and Thurston computes.

## Main definition

* `Published3.NormalSurface.numComponents g x`: the number of components of the normal surface with
  the coordinates `x`.
-/

namespace Published3.NormalSurface

/-- The **number of connected components** of the normal, or octagonal almost normal, surface with
the coordinates `x` in a space glued from tetrahedra.  All surfaces with these coordinates are
normally isotopic, and so have equally many components.

See more: lackenby-algorithms-3-manifold-theory p.21
Convention: octagons are allowed besides the triangles and squares of the source; the number is `0` if no surface has the coordinates, or if there are infinitely many components. -/
noncomputable def numComponents {τ : Type*} (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) : ℕ :=
  sInf {n | ∃ S : Set g.space, g.HasPieceCoordinates S x ∧ Nat.card (ConnectedComponents S) = n}

end Published3.NormalSurface
