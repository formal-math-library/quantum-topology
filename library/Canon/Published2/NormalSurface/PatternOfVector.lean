/-
Patterns of the normal surfaces with given normal coordinates.
-/
import Canon.Export.Knot.NormalPattern
import Canon.Published2.NormalSurface.Coordinates

/-!
# Patterns of vectors of disc numbers

The normal coordinates of a normal surface determine it up to normal isotopy. Its trace on the
triangles is a normal pattern of arcs with the right number of points on each edge, and these
numbers determine the pattern up to isotopy: the arcs round each corner of a triangle are nested.

## Main definitions

* `IsPatternOf P v`: the pattern `P` is the trace of the normal surface with the coordinates `v`.
-/

namespace Published2.NormalSurface

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The pattern `P` of arcs on the triangles of `K` is the **trace of the normal surface with the
coordinates** `v`: the vector `v` satisfies the conditions on normal coordinates, each arc joins two
sides of its triangle and each edge has as many points as `v` says.

See more: hass-lagarias-pippenger-complexity p.12
Convention: patterns that differ only in the places of the points on the edges, in the same order, belong to isotopic surfaces. The complex `K` is meant to be a triangulated 3-manifold or pseudomanifold; elsewhere tetrahedra at one edge may give it different numbers of points, and then there is no pattern. -/
structure IsPatternOf (P : Export.ArcPattern K) (v : Finset V → Finset V → ℤ) : Prop where
  /-- The numbers `v s P` are the normal coordinates of a surface. -/
  satisfiesConditions : SatisfiesConditions K v
  /-- Every arc joins two different sides of its triangle. -/
  isNormal : P.IsNormal
  /-- An edge of a tetrahedron has as many points as discs of the tetrahedron meet it. -/
  count_eq : ∀ s ∈ K, s.card = 4 → ∀ e ⊆ s, e.card = 2 → P.count e = edgePoints (v s) s e

end Published2.NormalSurface
