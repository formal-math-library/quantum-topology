/-
Arcs, octagons and the Euler characteristic in terms of the coordinates of a surface.
-/
import Canon.NormalSurface.Gluing
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Coordinates of normal and octagonal almost normal surfaces

A normal surface, or an almost normal surface with an octagon, is described by the numbers `x (t,
k)` of its pieces of the type `k` in the tetrahedron `t`.  The ten types are those of
`TetrahedralGluing.HasPieceCoordinates`: triangles at the vertices `0` to `3`, three types of
squares and three types of octagons.  A square or octagon has the vertices `0` and `1`, or `0` and
`2`, or `0` and `3`, on one side and the other two vertices on its other side.

The pieces form a cell structure of the surface.  Its cells are the points on the edges of the
triangulation, the normal arcs in the faces and the pieces, and their numbers are linear functions
of the coordinates.

## Main definitions

* `Published3.NormalSurface.arcCount`: the number of normal arcs that cut off a corner of a face.
* `Published3.NormalSurface.IsOctagonal`: one octagon, and no two types of pieces that must meet.
* `Published3.NormalSurface.eulerCharacteristic`: the Euler characteristic of the surface.
-/

namespace Published3.NormalSurface

open Finset TuraevViro

variable {τ : Type*}

/-- The vertices of the tetrahedron on the first side of a piece of the type `k`. -/
def pieceSide : Fin 10 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {0, 1}, {0, 2}, {0, 3}]

/-- The types of pieces with a normal arc that cuts off the corner `b ≠ a` of the face opposite to
the vertex `a`: the triangle at `b`, the square with `a` and `b` on the same side, and the two
octagons with `a` and `b` on different sides. -/
def arcTypes (a b : Fin 4) : Finset (Fin 10) :=
  {k | k.val = b.val ∨ (4 ≤ k ∧ k < 7 ∧ (a ∈ pieceSide k ↔ b ∈ pieceSide k)) ∨
    (7 ≤ k ∧ ¬(a ∈ pieceSide k ↔ b ∈ pieceSide k))}

/-- The **number of normal arcs of one type** in a face of a tetrahedron: the arcs that cut off the
corner `b` of the face of `t` opposite to the vertex `a`, for the surface with the coordinates `x`.

See more: lackenby-algorithms-3-manifold-theory p.13
Convention: `b` is different from `a`; octagons are counted along with the triangles and squares of the source, and the coordinates may lie in any additive monoid. -/
def arcCount {R : Type*} [AddCommMonoid R] (x : τ × Fin 10 → R) (t : τ) (a b : Fin 4) : R :=
  ∑ k ∈ arcTypes a b, x (t, k)

variable [Fintype τ]

/-- The coordinates `x` satisfy the **conditions for an octagonal almost normal surface** besides
the matching equations: there is exactly one octagon, and no tetrahedron contains squares or
octagons of two different types, which would meet.

See more: lackenby-algorithms-3-manifold-theory p.34
Convention: the almost normal piece is an octagon, not a tubed piece, which has no coordinate. -/
def IsOctagonal (x : τ × Fin 10 → ℕ) : Prop :=
  (∑ t, ∑ k with 7 ≤ k, x (t, k)) = 1 ∧
    ∀ t k l, 4 ≤ k → 4 ≤ l → x (t, k) ≠ 0 → x (t, l) ≠ 0 → k = l

/-- The number of points in which a piece of the type `k` meets an edge of its tetrahedron: one if
the ends of the edge lie on different sides of the piece, and otherwise two for octagons and none
for triangles and squares. -/
def edgePoints (k : Fin 10) (s : TetrahedronEdge) : ℕ :=
  if #{i ∈ pieceSide k | i ∈ s.1} = 1 then 1 else if 7 ≤ k then 2 else 0

/-- The valency of the edge of the triangulation that an edge of a tetrahedron forms: the number of
all edges of tetrahedra that form it. -/
noncomputable def valency (g : TetrahedralGluing τ) (e : τ × TetrahedronEdge) : ℕ :=
  Nat.card {e' // Quot.mk g.EdgeGlued e' = Quot.mk g.EdgeGlued e}

/-- The **Euler characteristic** `V - E + F` of the normal or almost normal surface with the
coordinates `x`.  The points on an edge of the triangulation are counted in each edge of a
tetrahedron that forms it, and so divided by its valency; the normal arcs are counted on both sides
of their faces.

See more: schleimer-sphere-recognition-lies p.7
See more: lackenby-algorithms-3-manifold-theory p.14
Convention: a linear function of all coordinate vectors, with rational values; it is the Euler characteristic of the surface when `x` solves the matching equations; tubed pieces have no coordinate. -/
noncomputable def eulerCharacteristic (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) : ℚ :=
  ∑ e : τ × TetrahedronEdge, (∑ k, edgePoints k e.2 * x (e.1, k) : ℕ) / (valency g e : ℚ) -
    (∑ t, ∑ a, ∑ b with b ≠ a, arcCount x t a b : ℕ) / 2 + (∑ p, x p : ℕ)

end Published3.NormalSurface
