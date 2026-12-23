import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-!
# Trivalent lattices in surfaces with boundary

A lattice of a string-net model with boundary is a finite trivalent oriented graph on an oriented
surface with boundary, the boundary being made of edges of the graph. It is given here by its
incidences: the cyclic order at a vertex determines the corners, the corners determine the
plaquettes, and gluing a disc to each plaquette gives back the surface.

## Main definitions

* `StringNet.BoundaryLattice`: such a lattice.
* `StringNet.BoundaryLattice.Plaquette`: its plaquettes.
* `StringNet.BoundaryLattice.edgePos`: where a plaquette lies relative to an edge.
-/

namespace StringNet

/-- The position of a plaquette relative to an oriented edge: on its left, on its right, or
away from it. -/
abbrev EdgePos := Option Bool

/-- The plaquette is on the left of the edge. -/
@[match_pattern]
abbrev EdgePos.left : EdgePos := some true

/-- The plaquette is on the right of the edge. -/
@[match_pattern]
abbrev EdgePos.right : EdgePos := some false

/-- The plaquette is not next to the edge. -/
@[match_pattern]
abbrev EdgePos.away : EdgePos := none

/-- A side: the left side (`true`) or the right side (`false`) of a bulk edge, or the bulk side,
which is the left one, of the boundary edge that starts at a boundary vertex. -/
abbrev Side (W E : Type*) := E × Bool ⊕ W

/-- A corner: one of the three at a bulk vertex, numbered by the leg opposite to it, or one of
the two at a boundary vertex, `true` for the one on the left of the bulk edge. -/
abbrev Corner (V W : Type*) := V × Fin 3 ⊕ W × Bool

namespace BoundaryLattice

variable {V W E : Type*} (split : V → Bool) (leg : V → Fin 3 → E) (boundarySplit : W → Bool)
  (boundaryLeg : W → E) (next : Equiv.Perm W)

/-- The edge at an end of a bulk edge, an end being a bulk vertex with the number of a leg or a
boundary vertex. -/
def endEdgeOf : V × Fin 3 ⊕ W → E :=
  Sum.elim (fun x => leg x.1 x.2) boundaryLeg

/-- Whether the edge leaves the vertex at this end. -/
def leavesOf : V × Fin 3 ⊕ W → Bool :=
  Sum.elim (fun x => if x.2 = 0 then !split x.1 else split x.1) boundarySplit

/-- The two sides that meet at a corner. At a bulk vertex the corner opposite to the single leg
is between the right of the left leg and the left of the right leg, the one opposite to the
right leg is on the left of the single and the left leg, and the one opposite to the left leg is
on their right. At a boundary vertex the left of a bulk edge that leaves it faces the boundary
edge that comes in, and the left of one that comes in faces the boundary edge that goes out. -/
def cornerSidesOf : Corner V W → Side W E × Side W E
  | .inl (v, i) =>
    (![.inl (leg v 1, false), .inl (leg v 0, false), .inl (leg v 0, true)] i,
      ![.inl (leg v 2, true), .inl (leg v 2, false), .inl (leg v 1, true)] i)
  | .inr (w, b) =>
    (.inl (boundaryLeg w, b), .inr (if boundarySplit w = b then next.symm w else w))

/-- Two sides are adjacent when they meet at a corner. -/
def SidesMeetOf (s t : Side W E) : Prop :=
  ∃ c, cornerSidesOf leg boundarySplit boundaryLeg next c = (s, t)

end BoundaryLattice

/-- A finite regular trivalent lattice in a compact oriented surface, possibly with boundary.
A bulk vertex `v` has three edges `leg v 0`, `leg v 1`, `leg v 2`: when `split v` holds the first
comes in from below and the other two leave upwards, the second on the left, and otherwise the
first leaves upwards and the other two come in from below, the second on the left. A boundary
vertex `w` has one edge `boundaryLeg w` into the bulk, which leaves `w` when `boundarySplit w`
holds; the boundary edge that starts at `w` ends at `next w` and has the bulk on its left. Every
bulk edge leaves one end and comes into one end. Regular means: no plaquette, a class of sides
that meet at corners, is on both sides of an edge, so a loop in it meets every edge and turns at
every vertex at most once. The surface is the graph with a disc glued to each plaquette; its
boundary circles are the cycles of `next`.

See more: kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10
Convention: regular trivalent lattices without external edges in oriented surfaces (p. 7): no plaquette is on both sides of an edge (in the plane: no bridge). No bulk vertex is a source or sink; reversing edges, immaterial by p. 8, brings any trivalent graph to this form. Bulk left of the boundary. -/
structure BoundaryLattice (V W E : Type*) where
  /-- Whether one edge comes in at a bulk vertex and two go out. -/
  split : V → Bool
  /-- The three edges at a bulk vertex: the single one, the left one and the right one. -/
  leg : V → Fin 3 → E
  /-- Whether the bulk edge at a boundary vertex leaves it. -/
  boundarySplit : W → Bool
  /-- The bulk edge at a boundary vertex. -/
  boundaryLeg : W → E
  /-- The boundary vertex that follows along the boundary. -/
  next : Equiv.Perm W
  finite_vertex : Finite V := by infer_instance
  finite_boundaryVertex : Finite W := by infer_instance
  finite_edge : Finite E := by infer_instance
  existsUnique_end : ∀ (e : E) (b : Bool),
    ∃! x, BoundaryLattice.endEdgeOf leg boundaryLeg x = e ∧
      BoundaryLattice.leavesOf split boundarySplit x = b
  left_ne_right : ∀ e : E,
    ¬ Relation.EqvGen (BoundaryLattice.SidesMeetOf leg boundarySplit boundaryLeg next)
      (.inl (e, true)) (.inl (e, false))

namespace BoundaryLattice

variable {V W E : Type*} (L : BoundaryLattice V W E)

/-- The two sides that meet at a corner of the lattice. -/
def cornerSides : Corner V W → Side W E × Side W E :=
  cornerSidesOf L.leg L.boundarySplit L.boundaryLeg L.next

/-- The plaquettes of a lattice: the classes of sides, two sides that meet at a corner being on
one plaquette.

See more: kitaev-kong-models-gapped-boundaries p.8
Convention: a plaquette is given by the sides of edges around it, in place of a face of the drawn graph. -/
def Plaquette : Type _ :=
  Quot (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next)

/-- The plaquette on a side. -/
def plaquetteAt (s : Side W E) : L.Plaquette :=
  Quot.mk _ s

instance : Finite L.Plaquette :=
  haveI := L.finite_boundaryVertex
  haveI := L.finite_edge
  Finite.of_surjective L.plaquetteAt Quot.mk_surjective

open Classical in
/-- The position of the plaquette `p` relative to the bulk edge `e`. -/
noncomputable def edgePos (p : L.Plaquette) (e : E) : EdgePos :=
  if L.plaquetteAt (.inl (e, true)) = p then .left
  else if L.plaquetteAt (.inl (e, false)) = p then .right else .away

open Classical in
/-- The position of the plaquette `p` relative to the boundary edge that starts at `w`: on its
left or not next to it. -/
noncomputable def boundaryEdgePos (p : L.Plaquette) (w : W) : EdgePos :=
  if L.plaquetteAt (.inr w) = p then .left else .away

end BoundaryLattice

end StringNet
