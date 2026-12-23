import Canon.Other.Proofs.Manifold.SurfaceOrientation
import Canon.Other.Proofs.QuantumInvariant.StringNet.SlicedNet
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Coloured graphs on an oriented surface

A coloured graph on an oriented surface consists of points and embedded arcs, with an object on
each arc and, at each vertex, a morphism from the unit to the tensor product of the colours of the
half-edges leaving it, taken anticlockwise. What anticlockwise means is said by a disc around the
vertex in which the graph is the picture of that vertex alone. A disc presents a sliced picture
when the part of the graph in it is that picture; two graphs agree outside a set when their
vertices and the pieces of their edges there are the same.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Complex

noncomputable section

namespace Canon.StringNet

universe s v u

/-- The closed unit square of the plane. -/
def unitSquare : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1

/-- The points of the unit square that are on none of its sides. -/
def openUnitSquare : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1

variable {S : Type s} [TopologicalSpace S]

/-- An embedded closed disc of an oriented surface inside a set `U`, given as a map of the plane
whose restriction to the closed unit square is a topological embedding, positively oriented at the
inner points.


-/
structure IsEmbeddedSquare (o : SurfaceOrientation S) (U : Set S) (h : ℂ → S) : Prop where
  /-- It embeds the square. -/
  isEmbedding : Topology.IsEmbedding (unitSquare.domRestrict h)
  /-- It lands in `U`. -/
  mapsTo : MapsTo h unitSquare U
  /-- It preserves orientation inside. -/
  positive : ∀ z ∈ openUnitSquare, o.IsPositiveAt h z

namespace IsEmbeddedSquare

variable {o : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

theorem continuousOn (hh : IsEmbeddedSquare o U h) : ContinuousOn h unitSquare :=
  continuousOn_iff_continuous_domRestrict.2 hh.isEmbedding.continuous

theorem injOn (hh : IsEmbeddedSquare o U h) : InjOn h unitSquare :=
  injOn_iff_injective.2 hh.isEmbedding.injective

end IsEmbeddedSquare

variable (S) in
/-- A boundary value for coloured graphs: finitely many points of the surface, each with the
object that colours the leg ending there, read towards the point.


-/
structure BoundaryValue (C : Type u) where
  /-- The number of points. -/
  size : ℕ
  /-- The points. -/
  point : Fin size → S
  /-- Their colours. -/
  colour : Fin size → C
  /-- The points are distinct. -/
  point_injective : Injective point

/-- The empty boundary value, with no points. -/
instance {C : Type u} : EmptyCollection (BoundaryValue S C) :=
  ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An unchecked auxiliary record: numbered points and paths, for each path two indices and an
object, for each point a list of signed paths and a morphism from the unit. It has no laws; they
are fields of the structure that extends it.

-/
structure GraphData (B : BoundaryValue S C) where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The vertices. -/
  vertex : Fin numVertices → S
  /-- The edges, parametrised by `[0, 1]`. -/
  edge : Fin numEdges → ℝ → S
  /-- The vertex at which an edge starts. -/
  source : Fin numEdges → Fin numVertices
  /-- The vertex or boundary point at which it ends. -/
  target : Fin numEdges → Fin numVertices ⊕ Fin B.size
  /-- The colour of an edge in its direction. -/
  colour : Fin numEdges → C
  /-- The half-edges leaving a vertex, in order. -/
  halfEdges : Fin numVertices → List (TangleEnd (Fin numEdges))
  /-- The colour of a vertex, in the morphisms from the unit to the tensor product of the colours
  of its half-edges taken outgoing: the dual of an edge's colour for an edge that ends there. -/
  vertexColour : ∀ v, 𝟙_ C ⟶ endsObject id ((halfEdges v).map fun a => (colour a.1, a.2))

namespace GraphData

variable {B : BoundaryValue S C} (G G' : GraphData B)

/-- The colours of the half-edges leaving a vertex. -/
abbrev ends (v : Fin G.numVertices) : List (TangleEnd C) :=
  (G.halfEdges v).map fun a => (G.colour a.1, a.2)

/-- The segment of a picture, carried by `h`, runs along the edge `e` by the increasing change of
parameter `φ`, with the same colour. -/
def RunsAlong (h : ℂ → S) (s : SlicedNet.Segment C) (e : Fin G.numEdges) (φ : ℝ → ℝ) : Prop :=
  s.colour = G.colour e ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
    MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, G.edge e (φ t) = h (s.path t)

/-- The vertex `v` is the vertex `w` of a picture carried by `h`: it is at the same point, with
the same ordered ends and colour, and each segment of `w` begins the corresponding half-edge. -/
def IsPictureVertex (h : ℂ → S) (v : Fin G.numVertices) (w : SlicedNet.PictureVertex C) : Prop :=
  G.vertex v = h w.point ∧
    ∃ he : G.ends v = w.ends,
      G.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = w.colour ∧
      ∀ i : Fin w.ends.length, ∃ (a : TangleEnd (Fin G.numEdges)) (φ : ℝ → ℝ),
        (G.halfEdges v)[i.1]? = some a ∧ G.RunsAlong h (w.segment i) a.1 φ ∧
          cond a.2 (φ 0 = 0) (φ 1 = 1)

/-- The disc `h` presents the sliced picture `N`: the part of the graph in it is the picture of
`N`, with the same colours, orientations and orders at the vertices.


-/
structure Presents (h : ℂ → S) {L : List (TangleEnd C)} (N : SlicedNet C L) : Prop where
  /-- Each segment of the picture is a piece of an edge. -/
  segment : ∀ s ∈ N.segments, ∃ e φ, G.RunsAlong h s e φ
  /-- The edges meet the disc in the segments alone. -/
  edge_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' unitSquare →
    ∃ s ∈ N.segments, ∃ u ∈ Icc (0 : ℝ) 1, G.edge e t = h (s.path u)
  /-- Each vertex of the picture is a vertex of the graph. -/
  vertex : ∀ w ∈ N.vertices, ∃ v, G.IsPictureVertex h v w
  /-- The vertices in the disc are the vertices of the picture alone. -/
  vertex_mem : ∀ v, G.vertex v ∈ h '' unitSquare → ∃ w ∈ N.vertices, G.vertex v = h w.point

/-- The half-edge as a path starting at its vertex. -/
def germ (a : TangleEnd (Fin G.numEdges)) (t : ℝ) : S :=
  G.edge a.1 (cond a.2 t (1 - t))

/-- Outside `K` everything of `G` occurs in `G'`: pieces of edges with their colours and
directions, vertices with their ordered half-edges and colours. -/
def OccursOutside (K : Set S) : Prop :=
  (∀ e, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
    (∀ t ∈ Icc a b, G.edge e t ∉ K) →
    ∃ e' ψ, G'.colour e' = G.colour e ∧ StrictMonoOn ψ (Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
      MapsTo ψ (Icc a b) (Icc 0 1) ∧ ∀ t ∈ Icc a b, G'.edge e' (ψ t) = G.edge e t) ∧
  ∀ v, G.vertex v ∉ K → ∃ v', G'.vertex v' = G.vertex v ∧
    ∃ he : G.ends v = G'.ends v',
      G.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = G'.vertexColour v' ∧
      ∀ (i : ℕ) a, (G.halfEdges v)[i]? = some a → ∃ a', (G'.halfEdges v')[i]? = some a' ∧
        ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
          ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) ε, G'.germ a' (ψ t) = G.germ a t

/-- Two coloured graphs, each drawn with a chosen direction on every edge, coincide outside `K`:
the pieces of edges and the vertices of either that lie outside `K` are those of the other, with the
same colours.


-/
def AgreeOutside (K : Set S) : Prop :=
  G.OccursOutside G' K ∧ G'.OccursOutside G K

end GraphData

/-- A coloured graph in the part `U` of an oriented surface, with a boundary value `B`: distinct
vertices, edges which are embedded arcs or loops meeting one another and the vertices at their
ends only, one leg with the given colour at each point of `B`, and at each vertex a disc in which
the graph is that vertex alone, its half-edges anticlockwise in their order.


-/
structure ColouredGraph (o : SurfaceOrientation S) (U : Set S) (B : BoundaryValue S C)
    extends GraphData B where
  /-- The vertices are distinct. -/
  vertex_injective : Injective vertex
  /-- The edges are continuous. -/
  continuousOn_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  /-- An edge starts at its source. -/
  edge_zero : ∀ e, edge e 0 = vertex (source e)
  /-- An edge ends at its target. -/
  edge_one : ∀ e, edge e 1 = Sum.elim vertex B.point (target e)
  /-- An edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (edge e) (Ioo 0 1)
  /-- Edges lie in `U`, in the interior of the surface, away from vertices and boundary points. -/
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, edge e t ∈ (U ∩ manifoldInterior 2 S) \
    (range vertex ∪ range B.point)
  /-- Two edges do not meet away from their ends. -/
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    edge e t ≠ edge e' t'
  /-- One leg ends at each boundary point. -/
  existsUnique_leg : ∀ b, ∃! e, target e = Sum.inr b
  /-- A leg has the colour of its boundary point. -/
  leg_colour : ∀ e b, target e = Sum.inr b → colour e = B.colour b
  /-- No half-edge is listed twice. -/
  nodup_halfEdges : ∀ v, (halfEdges v).Nodup
  /-- The half-edges at a vertex are the edge starts and edge ends there. -/
  mem_halfEdges : ∀ v a, a ∈ halfEdges v ↔
    cond a.2 (source a.1 = v) (target a.1 = Sum.inl v)
  /-- Around a vertex the graph is that vertex, the order of half-edges being anticlockwise. -/
  star : ∀ v, ∃ h : ℂ → S, IsEmbeddedSquare o (U \ range B.point) h ∧
    vertex v ∈ h '' unitSquare ∧
    toGraphData.Presents h (.vertex [] [] .empty (toGraphData.ends v) (vertexColour v))

/-- A coloured graph in `U` seen in a larger set. -/
def ColouredGraph.ofSubset {o : SurfaceOrientation S} {U U' : Set S} {B : BoundaryValue S C}
    (hU : U ⊆ U') (G : ColouredGraph o U B) : ColouredGraph o U' B where
  toGraphData := G.toGraphData
  vertex_injective := G.vertex_injective
  continuousOn_edge := G.continuousOn_edge
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_injOn := G.edge_injOn
  edge_mem e t ht :=
    ⟨⟨hU (G.edge_mem e t ht).1.1, (G.edge_mem e t ht).1.2⟩, (G.edge_mem e t ht).2⟩
  edge_disjoint := G.edge_disjoint
  existsUnique_leg := G.existsUnique_leg
  leg_colour := G.leg_colour
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v :=
    let ⟨h, hh, hv, hp⟩ := G.star v
    ⟨h, ⟨hh.isEmbedding, fun _ hz => ⟨hU (hh.mapsTo hz).1, (hh.mapsTo hz).2⟩, hh.positive⟩, hv,
      hp⟩

end Canon.StringNet
