/-
The parameter set of a surface with holes: ideal triangulations with oriented holes.
-/
import Canon.FareySet.IdealTriangulation
import Mathlib.Algebra.Group.Int.Units

/-!
# The parameter set of a surface with holes

Fock and Goncharov index the coordinate systems on the space of `X`-laminations of a surface `S`
with holes by a set `C_S`: its elements are the pairs of an ideal triangulation of `S`, taken up
to isotopy, and a choice of an orientation of the boundary of every hole.

In the lifted picture of `FareySet.IdealTriangulation` the ideal points of `S` are the orbits of
the fundamental group `G` on the Farey set `C`, and the isotopy class of an ideal triangulation
is the set of the pairs of cusps joined by the lifts of its edges.  An ideal point is a hole
unless it lies on the boundary of `S`, where it is an end of boundary arcs; a cusp over it is
then next to another cusp in the cyclic order.  The boundary of a hole has two orientations,
and one of them is induced by the orientation of the surface; a choice of orientations is a
sign for every hole.

## Main definitions

* `FareySet.IsHoleCusp c`: the cusp `c` lies over a hole.
* `FareySet.Hole G C`: the holes of the surface.
* `FareySet.ParameterSet G p cusp`: the parameter set `C_S`.
-/

namespace FareySet

/-- The cusp `c` lies over a hole of the surface and not on the boundary of the surface: it is
not an end of a boundary arc.  In the cyclic order of the cusps, there are cusps on both sides
between `c` and any other cusp `d`. -/
def IsHoleCusp {C : Type*} [CircularOrder C] (c : C) : Prop :=
  ∀ d : C, d ≠ c → (∃ e : C, sbtw c e d) ∧ ∃ e : C, sbtw d e c

/-- The *holes* of the surface with the fundamental group `G` and the Farey set `C`: the orbits
of `G` on the cusps all of whose cusps lie over a hole. -/
def Hole (G : Type*) (C : Type*) [Group G] [CircularOrder C] [MulAction G C] : Type _ :=
  {h : MulAction.orbitRel.Quotient G C // ∀ c : C, Quotient.mk'' c = h → IsHoleCusp c}

/-- The *parameter set* `C_S` of the surface `S` with holes: the set of the pairs of an ideal
triangulation of `S`, up to isotopy, and a choice of an orientation of the boundary of every
hole of `S`.  The triangulation is given by the set `edges` of the pairs of cusps that the lifts
of its edges join in the universal cover, for which no numbering of the edges is chosen; the
choice of orientations is the function `orientation` on the set of holes.

See more: fock-goncharov-moduli-local-systems p.203
Convention: a hole is an orbit of the fundamental group `G` on the cusps that are not ends of boundary arcs (all the cusps, on the surfaces of the source); the orientation of its boundary is a sign, `1` for the one induced by `S`; a triangulation up to isotopy is the set of the lifts of its edges, unnumbered. -/
structure ParameterSet {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {C : Type*}
    [CircularOrder C] (G : Type*) [Group G] [MulAction G C] [MulAction G E]
    [SimplyConnectedSpace E] (p : E → S) (cusp : C → Filter E) where
  /-- The pairs of cusps joined by the lifts of the edges of the triangulation. -/
  edges : Set (Sym2 C)
  /-- These pairs are the lifts of the edges of an ideal triangulation of the surface, whose
  edges may be numbered in some way. -/
  exists_isEdge_iff : ∃ (n : ℕ) (T : IdealTriangulation G p cusp (Fin n)),
    ∀ s : Sym2 C, T.IsEdge s ↔ s ∈ edges
  /-- The orientation of the boundary of each hole. -/
  orientation : Hole G C → ℤˣ

end FareySet
