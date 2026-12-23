/-
Regular hyperbolic drums.
-/
import Canon.Published2.Hyperbolic.Hull
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Regular hyperbolic drums

A regular hyperbolic drum has two opposite faces that are regular polygons with all vertices at
infinity, one the translate of the other along the line through their centres. The other faces are
quadrilaterals, and the distance of the two polygons is chosen to make them ideal squares.

## Main definitions

* `Published2.Hyperbolic.regularDrumHeight k`: the distance of the two `k`-gons.
* `Published2.Hyperbolic.regularDrumVertices k`: the vertices of the drum.
* `Published2.Hyperbolic.regularDrum k`: the drum.
-/

noncomputable section

namespace Published2.Hyperbolic

/-- The height of the regular hyperbolic drum with `k`-gonal faces, for `k ≥ 3`: the distance of
the planes of the two `k`-gons, which lies between their centres. It is the one for which the
reflection of a side of the drum in a diagonal preserves the side.

See more: thurston-gt3m-notes p.159
Convention: the condition on the sides determines the height, and the definition gives the solution `2 arsinh (sin (π / k))`; the page asks for an isometry of the drum, which is read as one of the side, since for `k ≠ 4` no such reflection preserves the whole drum. -/
def regularDrumHeight (k : ℕ) : ℝ :=
  2 * Real.arsinh (Real.sin (Real.pi / k))

/-- The `2 k` vertices of the regular hyperbolic drum with `k`-gonal faces, for `k ≥ 3`, as points
of the plane `ℂ` that bounds the upper half-space: the `k`-th roots of unity, which span a regular
ideal `k`-gon with centre `(0, 1)`, and their images under the translation by the height of the drum
along the vertical line through this centre.

See more: thurston-gt3m-notes p.159
Convention: the drum, which is determined up to isometry, is placed with its axis on the vertical line over `0` and with the centre of its lower face at height one. -/
def regularDrumVertices (k : ℕ) : Set ℂ :=
  {z | z ^ k = 1} ∪ (fun z => Real.exp (regularDrumHeight k) * z) '' {z | z ^ k = 1}

/-- The regular hyperbolic drum with `k`-gonal faces, for `k ≥ 3`: the polyhedron that joins a
regular `k`-gon with all vertices at infinity to its translate along the perpendicular through its
centre, at the distance `regularDrumHeight k`. It is the hyperbolic convex hull of its `2 k`
vertices.

See more: thurston-gt3m-notes p.159
Convention: a closed solid subset of the upper half-space, in the position of `regularDrumVertices`, without its vertices, which lie at infinity. -/
def regularDrum (k : ℕ) : Set Hyperbolic.UpperHalfSpace :=
  hull ((fun z : ℂ => Sum.inr (z : OnePoint ℂ)) '' regularDrumVertices k)

end Published2.Hyperbolic
