import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Gluings of polygons along their sides

A closed oriented surface with a cell decomposition in which every 2-cell is a polygon with at
least one side is recorded by the polygons and by the pairing of their sides: every edge, with
either orientation, is the side of exactly one polygon, traversed counterclockwise. The surface
need not be connected. The vertices are the classes of corners that the gluing identifies.
-/

namespace Canon

/-- A gluing of oriented polygons into a closed oriented surface: finitely many polygons, each
with at least one side, and a bijection between their sides and the oriented edges. The oriented
edge `(e, true)` is the edge `e` with its own orientation and `(e, false)` the reversed one; the
side numbered `i + 1` follows the side numbered `i` counterclockwise around the polygon.


-/
structure PolygonGluing where
  /-- The 2-cells. -/
  Face : Type
  /-- The edges, each with a chosen orientation. -/
  Edge : Type
  [fintypeFace : Fintype Face]
  [fintypeEdge : Fintype Edge]
  [decEqEdge : DecidableEq Edge]
  /-- The number of sides of a polygon. -/
  numSides : Face → ℕ
  numSides_pos : ∀ p, 0 < numSides p
  /-- The oriented edge along which a side runs counterclockwise. -/
  side : (Σ p : Face, Fin (numSides p)) ≃ Edge × Bool

namespace PolygonGluing

instance (G : PolygonGluing) : Fintype G.Face :=
  G.fintypeFace

instance (G : PolygonGluing) : Fintype G.Edge :=
  G.fintypeEdge

instance (G : PolygonGluing) : DecidableEq G.Edge :=
  G.decEqEdge

variable (G : PolygonGluing)

/-- An oriented edge with its orientation reversed. -/
def reverse : Equiv.Perm (G.Edge × Bool) :=
  (Equiv.refl G.Edge).prodCongr (Function.Involutive.toPerm not Bool.not_not)

/-- The side that follows a side counterclockwise around its polygon. -/
def next : Equiv.Perm (G.Edge × Bool) :=
  G.side.permCongr (Equiv.sigmaCongrRight fun p => finRotate (G.numSides p))

/-- The permutation of the oriented edges that leave the same corner: reverse the edge and go on
to the following side. It turns clockwise around the initial point. -/
def aroundVertex : Equiv.Perm (G.Edge × Bool) :=
  G.next * G.reverse

/-- The vertices: the orbits of turning around the initial point of an oriented edge.

-/
abbrev Vertex : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.aroundVertex)

noncomputable instance : Fintype G.Vertex := Fintype.ofFinite _

noncomputable instance : DecidableEq G.Vertex := Classical.decEq _

/-- The initial point of an oriented edge.

-/
def origin (d : G.Edge × Bool) : G.Vertex :=
  Quotient.mk _ d

/-- The Euler characteristic `V - E + F` of the glued surface.

-/
noncomputable def eulerChar : ℤ :=
  (Nat.card G.Vertex : ℤ) - Fintype.card G.Edge + Fintype.card G.Face

@[simp]
theorem reverse_apply (d : G.Edge × Bool) : G.reverse d = (d.1, !d.2) := rfl

@[simp]
theorem next_side (p : G.Face) (i : Fin (G.numSides p)) :
    G.next (G.side ⟨p, i⟩) = G.side ⟨p, finRotate _ i⟩ := by
  simp [next, Equiv.permCongr_apply]

/-- Consecutive sides meet: the end of a side is the initial point of the following one. -/
theorem origin_reverse (d : G.Edge × Bool) : G.origin (G.reverse d) = G.origin (G.next d) := by
  refine Quotient.sound ⟨1, ?_⟩
  simp [aroundVertex]

end PolygonGluing

end Canon
