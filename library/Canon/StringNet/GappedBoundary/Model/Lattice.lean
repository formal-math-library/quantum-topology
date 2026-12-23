import Canon.StringNet.GappedBoundary.Lattice

/-!
# Trivalent lattices in surfaces

The lattice of a string-net model with boundary is any finite trivalent oriented graph on an
oriented surface with boundary, the boundary being made of edges of the graph and the plaquettes
being discs. A plaquette may lie on both sides of an edge, as it does at an edge that joins a loop
to the rest of the graph, or for the graph that cuts a torus into a single hexagon. The lattices of
`StringNet.BoundaryLattice` are those in which this does not happen.

## Main definitions

* `StringNet.SurfaceLattice`: such a lattice.
* `StringNet.SurfaceLattice.Plaquette`: its plaquettes.
* `StringNet.SurfaceLattice.edgePos`: on which sides of an edge a plaquette lies.
-/

namespace StringNet

/-- On which sides of an oriented edge a plaquette lies: whether it is on the left, and whether it
is on the right. -/
abbrev EdgeSides := Bool × Bool

/-- The plaquette is on the left of the edge only. -/
@[match_pattern]
abbrev EdgeSides.left : EdgeSides := (true, false)

/-- The plaquette is on the right of the edge only. -/
@[match_pattern]
abbrev EdgeSides.right : EdgeSides := (false, true)

/-- The plaquette is on both sides of the edge. -/
@[match_pattern]
abbrev EdgeSides.both : EdgeSides := (true, true)

/-- The plaquette is not next to the edge. -/
@[match_pattern]
abbrev EdgeSides.away : EdgeSides := (false, false)

/-- A finite trivalent lattice in a compact oriented surface, possibly with boundary.
A bulk vertex `v` has three edges `leg v 0`, `leg v 1`, `leg v 2`: when `split v` holds the first
comes in from below and the other two leave upwards, the second on the left, and otherwise the
first leaves upwards and the other two come in from below, the second on the left. A boundary
vertex `w` has one edge `boundaryLeg w` into the bulk, which leaves `w` when `boundarySplit w`
holds; the boundary edge that starts at `w` ends at `next w` and has the bulk on its left. Every
bulk edge leaves one end and comes into one end. The surface is the graph with a disc glued to each
plaquette, a class of sides that meet at corners; its boundary circles are the cycles of `next`.

See more: kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10
Convention: trivalent lattices without external edges in oriented surfaces (p. 7): the graph with a disc glued to each plaquette. No bulk vertex is a source or sink: reversing edges, immaterial by p. 8, brings any graph to this form. Legs clockwise: 0, 1, 2 if `split`, else 0, 2, 1. Bulk left of the boundary. -/
structure SurfaceLattice (V W E : Type*) where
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

namespace SurfaceLattice

variable {V W E : Type*} (L : SurfaceLattice V W E)

/-- The two sides that meet at a corner of the lattice. -/
def cornerSides : Corner V W → Side W E × Side W E :=
  BoundaryLattice.cornerSidesOf L.leg L.boundarySplit L.boundaryLeg L.next

/-- The plaquettes of a lattice: the classes of sides, two sides that meet at a corner being on
one plaquette.

See more: kitaev-kong-models-gapped-boundaries p.9
Convention: a plaquette is given by the sides of edges around it, in place of a face of the drawn graph. -/
def Plaquette : Type _ :=
  Quot (BoundaryLattice.SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next)

/-- The plaquette on a side. -/
def plaquetteAt (s : Side W E) : L.Plaquette :=
  Quot.mk _ s

instance : Finite L.Plaquette :=
  haveI := L.finite_boundaryVertex
  haveI := L.finite_edge
  Finite.of_surjective L.plaquetteAt Quot.mk_surjective

open Classical in
/-- On which sides of the bulk edge `e` the plaquette `p` lies. -/
noncomputable def edgePos (p : L.Plaquette) (e : E) : EdgeSides :=
  (decide (L.plaquetteAt (.inl (e, true)) = p), decide (L.plaquetteAt (.inl (e, false)) = p))

open Classical in
/-- Whether the plaquette `p` lies next to the boundary edge that starts at `w`. -/
noncomputable def boundaryEdgePos (p : L.Plaquette) (w : W) : Bool :=
  decide (L.plaquetteAt (.inr w) = p)

end SurfaceLattice

end StringNet
