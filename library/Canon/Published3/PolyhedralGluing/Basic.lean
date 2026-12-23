import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Gluings of polyhedra

A compact oriented 3-manifold can be cut along surfaces into polyhedra. It is given back by the
pairs of faces that are glued. Surfaces in such a manifold are described by the discs in which they
meet the polyhedra, and these by the crossings of their boundary curves with the edges and by the
arcs in which the curves run through the faces.

## Main definitions

* `Published3.PolyhedralGluing`: polyhedra with some of their faces glued in pairs.
* `Published3.PolyhedralGluing.DiscSystem`: finitely many disjoint discs in the polyhedra.
* `Published3.PolyhedralGluing.Surface`: a surface that meets every polyhedron in discs.
-/

namespace Published3

/-- A **gluing of polyhedra** along pairs of faces, by identifications that reverse the orientation.

A dart is a side of a face, that is, an edge of a polyhedron together with one of the two faces at
it. It is directed so that the face lies on its left, seen from outside of the polyhedron. The dart
`next d` is the side that follows `d` along the boundary of the face, `flip d` is the same edge as a
side of the other face, and `glue d` is the side to which `d` is glued. A face that is not glued
lies in the boundary; its sides are fixed by `glue`. No face is glued to itself.

See more: thurston-gt3m-notes p.11
Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Damiand, Combinatorial Maps, CGAL User Manual, Section Combinatorial Map and Darts
(after Lienhardt, 1994); Purcell, Hyperbolic Knot Theory, arXiv:2002.12652)
Convention: the surface of a cell is any closed connected oriented surface with a decomposition into faces; for a polyhedron it is a sphere. -/
structure PolyhedralGluing (D : Type*) [Finite D] where
  /-- The next side of the same face. -/
  next : Equiv.Perm D
  /-- The same edge as a side of the other face of the polyhedron at it. -/
  flip : Equiv.Perm D
  /-- The side to which a side of a glued face is glued. -/
  glue : Equiv.Perm D
  flip_flip (d : D) : flip (flip d) = d
  flip_ne (d : D) : flip d ≠ d
  glue_glue (d : D) : glue (glue d) = d
  next_glue_next (d : D) : glue d ≠ d → next (glue (next d)) = glue d
  not_sameCycle_glue (d : D) : glue d ≠ d → ¬ next.SameCycle d (glue d)

namespace PolyhedralGluing

variable {D : Type*} [Finite D]

/-- The crossings of a family of curves with the edges, when `count d` of them lie on the side `d`.
They are numbered from the start of the side. -/
abbrev Crossing (count : D → ℕ) : Type _ :=
  Σ d, Fin (count d)

/-- The places along the boundaries of the faces: the place `0` of a side is the vertex at which it
starts, and the place `i + 1` is its crossing `i`. -/
abbrev Place (count : D → ℕ) : Type _ :=
  Σ d, Fin (count d + 1)

/-- A crossing as a place. -/
def Crossing.place {count : D → ℕ} (p : Crossing count) : Place count :=
  ⟨p.1, p.2.succ⟩

/-- The crossing `p` seen from the side `f d`, when `f` reverses the sides. -/
def Crossing.reverse {count : D → ℕ} (f : D → D) (hf : ∀ d, count (f d) = count d)
    (p : Crossing count) : Crossing count :=
  ⟨f p.1, p.2.rev.cast (hf p.1).symm⟩

variable (G : PolyhedralGluing D)

/-- The next place along the boundary of the face. -/
def nextPlace (count : D → ℕ) (x : Place count) : Place count :=
  if h : x.2.1 < count x.1 then ⟨x.1, ⟨x.2.1 + 1, Nat.succ_lt_succ h⟩⟩ else ⟨G.next x.1, 0⟩

/-- On the way along the boundary of a face from the place `x` to the place `y` one comes through
the place `z`. -/
def Passes (count : D → ℕ) (x y z : Place count) : Prop :=
  ∃ k, 0 < k ∧ (G.nextPlace count)^[k] x = z ∧ ∀ j ≤ k, (G.nextPlace count)^[j] x ≠ y

/-- A **system of discs** in the polyhedra: finitely many disjoint properly embedded discs whose
boundary curves avoid the vertices and cross the edges, up to an isotopy that preserves the faces.

It is given by the number `count d` of crossings of the boundary curves with each side `d`, and by
the arcs in which the curves run through the faces. The arc that starts at a crossing `p` ends at
the crossing `arc p` of the same face. Two arcs of a face do not meet: the ends of one are on the
same side of the other.

See more: standard notion (W. Haken, Theorie der Normalflächen, 1961)
Convention: the discs are in general position and need not be normal. -/
@[ext]
structure DiscSystem where
  /-- The number of crossings on a side. -/
  count : D → ℕ
  /-- The other end of the arc at a crossing. -/
  arc : Crossing count → Crossing count
  count_flip (d : D) : count (G.flip d) = count d
  arc_arc (p : Crossing count) : arc (arc p) = p
  arc_ne (p : Crossing count) : arc p ≠ p
  sameCycle_arc (p : Crossing count) : G.next.SameCycle p.1 (arc p).1
  passes_arc (p q : Crossing count) : G.Passes count p.place (arc p).place q.place →
    G.Passes count p.place (arc p).place (arc q).place

/-- A **surface** in the manifold of a gluing of polyhedra, properly embedded and in general
position, that meets every polyhedron in discs: a system of discs whose arcs in every two glued
faces correspond.

See more: standard notion (W. Haken, Theorie der Normalflächen, 1961)
Convention: the surface need not be normal. -/
@[ext]
structure Surface extends DiscSystem G where
  count_glue (d : D) : count (G.glue d) = count d
  arc_glue (p : Crossing count) : G.glue p.1 ≠ p.1 →
    arc (p.reverse G.glue count_glue) = (arc p).reverse G.glue count_glue

end PolyhedralGluing

end Published3
