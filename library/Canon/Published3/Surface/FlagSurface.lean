import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Surfaces given by flags

Glue polygons along some of their sides.  The result is a surface, possibly with boundary, cut into
vertices, edges and faces.  A flag of it is a side of one of the polygons together with one of the
two ends of the side, or a triangle of the barycentric subdivision.  The surface is known up to
homeomorphism from its set of flags and from three involutions: each passes to the neighbouring flag
that differs in the vertex, in the edge or in the face alone.

## Main definitions

* `Published3.FlagSurface Φ`: a surface with the set `Φ` of flags.
* `Published3.FlagSurface.Cell S k`: the vertices, the edges and the faces, for `k = 0, 1, 2`, as
  orbits of flags, and `Published3.FlagSurface.cellOf`, the cell of a flag.
* `Published3.FlagSurface.eulerChar`: the Euler characteristic.
-/

namespace Published3

/-- A **surface given by flags** (a map on a surface with or without boundary, or a generalized map
of dimension two), with the set `Φ` of flags.  The surface is glued from polygons.  A flag is a side
of a polygon with one of its two ends; it has a vertex, an edge and a face.  The flag `switch k x`
differs from `x` in the cell of dimension `k` alone:

* `switch 0 x` is the same side with its other end;
* `switch 1 x` is the other side of the polygon at the same corner;
* `switch 2 x` is the side that is glued to that of `x`, with the end that is glued to that of `x`.
  If the side is not glued to any other then it lies on the boundary, and `switch 2 x = x`.

These are involutions.  The first two have no fixed point, the first and the last commute, and no
side is glued to itself by a reflection.

The surface is compact when `Φ` is finite.  Infinite sets of flags are allowed, also of flags at one
vertex or in one face.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Damiand, Gonzalez-Diaz and Peltier, Removal and Contraction Operations in nD
Generalized Maps for Efficient Homology Computation, arXiv:1403.3683, §2.1, Definition 1 (after
Bryant and Singerman, 1985; Lienhardt, 1994); Kawarabayashi, Mohar, Nedela and Zeman, Automorphism
groups of maps in linear time, arXiv:2008.01616; Colin de Verdière, Computational topology of graphs
on surfaces, arXiv:1702.05358)
Convention: a side is glued along its whole length or not at all, so the boundary is a union of edges; loops, multiple edges and polygons with one or two sides are allowed, and the surface may be disconnected or empty. -/
structure FlagSurface (Φ : Type*) where
  /-- The flag that differs from the given one in the cell of dimension `k` alone. -/
  switch : Fin 3 → Equiv.Perm Φ
  switch_switch : ∀ k x, switch k (switch k x) = x
  switch_comm : ∀ x, switch 0 (switch 2 x) = switch 2 (switch 0 x)
  switch_zero_ne : ∀ x, switch 0 x ≠ x
  switch_one_ne : ∀ x, switch 1 x ≠ x
  switch_two_ne : ∀ x, switch 2 x ≠ switch 0 x

namespace FlagSurface

variable {Φ : Type*}

/-- The **cells of dimension** `k` of a surface given by flags: its vertices for `k = 0`, its edges
for `k = 1` and its faces for `k = 2`.  They are the orbits of the flags under the two switches that
keep the cell of dimension `k`.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Damiand, Gonzalez-Diaz and Peltier, Removal and Contraction Operations in nD
Generalized Maps for Efficient Homology Computation, arXiv:1403.3683, §2.1, Definition 3 (after
Lienhardt, 1994); Kawarabayashi, Mohar, Nedela and Zeman, Automorphism groups of maps in linear
time, arXiv:2008.01616; Erickson, One-Dimensional Computational Topology, Surface Maps) -/
def Cell (S : FlagSurface Φ) (k : Fin 3) : Type _ :=
  MulAction.orbitRel.Quotient (Subgroup.closure (S.switch '' {k}ᶜ)) Φ

/-- The **cell of dimension** `k` **of a flag**.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Damiand, Gonzalez-Diaz and Peltier, Removal and Contraction Operations in nD
Generalized Maps for Efficient Homology Computation, arXiv:1403.3683, §2.1, Definition 3 (after
Lienhardt, 1994); Kawarabayashi, Mohar, Nedela and Zeman, Automorphism groups of maps in linear
time, arXiv:2008.01616; Erickson, One-Dimensional Computational Topology, Surface Maps) -/
def cellOf (S : FlagSurface Φ) (k : Fin 3) (x : Φ) : S.Cell k :=
  Quotient.mk'' x

/-- The **Euler characteristic** of a surface given by finitely many flags: the number of vertices,
minus the number of edges, plus the number of faces.

See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.2, Glossary: Euler characteristic (after Bryant and Singerman, 1985); Gallier, Notes on Convex
Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi Diagrams and Delaunay Triangulations,
arXiv:0805.0292, Definition 7.3; Looijenga, Riemann Surfaces) -/
noncomputable def eulerChar [Finite Φ] (S : FlagSurface Φ) : ℤ :=
  Nat.card (S.Cell 0) - Nat.card (S.Cell 1) + Nat.card (S.Cell 2)

end FlagSurface

end Published3
