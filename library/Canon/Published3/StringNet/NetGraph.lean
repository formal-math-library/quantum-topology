/-
Coloured graphs with a boundary value on an oriented surface.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.Published3.StringNet.BoundaryValue
import Canon.Topology.OrientationPreserving
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Coloured graphs with a boundary value

A coloured graph on an oriented surface with boundary may have legs, edges that end on the boundary.
The points where they end and their colours are a boundary value.  The edges are embedded arcs and
need not be piecewise linear, so that graphs may be moved by any isotopy.

## Main definitions

* `Published3.NetGraph o U V`: the coloured graphs in the part `U` of a surface with the boundary
  value `V`.
* `Published3.NetGraph.IsIsotopic`: two of them are isotopic.
-/

open CategoryTheory MonoidalCategory Set Topology BordismPresentation.StringNet

universe s v u

namespace Published3

variable {S : Type s} [TopologicalSpace S]

variable (S) in
/-- The orientations of a topological surface `S`, with or without boundary: sets of charts with
values in the plane which cover all such charts, and so the interior of the surface, and whose
changes of coordinates preserve orientation. -/
abbrev OrientedAtlas : Type s :=
  {o : Set (OpenPartialHomeomorph S ℂ) //
    (∀ e : OpenPartialHomeomorph S ℂ, e.source ⊆ ⋃ e' ∈ o, e'.source) ∧
      ∀ e ∈ o, ∀ e' ∈ o, ∀ x ∈ e.source ∩ e'.source, IsOrientationPreservingAt (e' ∘ e.symm) (e x)}

/-- The interior of an oriented surface. -/
def OrientedAtlas.interior (o : OrientedAtlas S) : Set S :=
  ⋃ e ∈ o.1, e.source

/-- An **embedded disc** in the part `U` of an oriented surface: a map of the plane that embeds the
unit square in `U` and preserves the orientation in the interior of the square.

See more: kirillov-string-net-turaev-viro p.2
See more: kirillov-string-net-turaev-viro p.6
Convention: in the topological category, with local degree one for the orientation; the standard disc is the square [0, 1]², and only the values of the map on the square matter. -/
structure IsNetDisc (o : OrientedAtlas S) (U : Set S) (h : ℂ → S) : Prop where
  /-- It embeds the square. -/
  isEmbedding : IsEmbedding (unitSquare.domRestrict h)
  /-- It lands in `U`. -/
  mapsTo : MapsTo h unitSquare U
  /-- It preserves the orientation inside the square. -/
  positive : ∀ z ∈ openUnitSquare, ∃ e ∈ o.1, h z ∈ e.source ∧ IsOrientationPreservingAt (e ∘ h) z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A **coloured graph** in the part `U` of an oriented surface with the **boundary value** `V`.
Its edges are arcs and loops that start at a vertex and meet one another and the vertices at their
ends only.  An edge ends at a vertex, or it is a leg and ends at a point of `V`; one leg ends at
every point of `V`, and it has the colour of the point.  At every vertex there is a morphism from
the unit to the product of the colours of the half-edges there, taken outgoing and counterclockwise.

See more: kirillov-string-net-turaev-viro p.3
See more: kirillov-string-net-turaev-viro p.4
Convention: `U` is meant to be open, like the surface without its boundary; edges are continuous arcs, not only piecewise linear ones; an edge is stored in one direction, a leg in the outgoing one with its source as target; a circle, and an arc between boundary points, has a vertex on it; the points of `V` may lie anywhere, for instance at punctures. -/
structure NetGraph (o : OrientedAtlas S) (U : Set S) (V : BoundaryValue S C)
    extends GraphData C S where
  /-- The vertices are distinct. -/
  vertex_injective : Function.Injective vertex
  /-- The edges are continuous. -/
  continuousOn_edge : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  /-- An edge starts at its source. -/
  edge_zero : ∀ e, edge e 0 = vertex (source e)
  /-- An edge ends at its target, or it is a leg and ends at a point of the boundary value. -/
  edge_one : ∀ e, edge e 1 = vertex (target e) ∨ edge e 1 ∈ V.points ∧ target e = source e
  /-- An edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (edge e) (Ioo 0 1)
  /-- Away from its ends an edge lies in `U` and inside the surface, off the vertices and the points
  of `V`. -/
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1,
    edge e t ∈ (U ∩ o.interior) \ (range vertex ∪ V.points)
  /-- Two edges do not meet away from their ends. -/
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    edge e t ≠ edge e' t'
  /-- One leg ends at every point of `V`. -/
  existsUnique_leg : ∀ b ∈ V.points, ∃! e, edge e 1 = b
  /-- It has the colour of the point. -/
  colour_leg : ∀ e (b : V.points), edge e 1 = b → colour e = V.colour b
  /-- No half-edge is listed twice. -/
  nodup_halfEdges : ∀ v, (halfEdges v).Nodup
  /-- The half-edges at a vertex are the starts and ends of edges there. -/
  mem_halfEdges : ∀ v a, a ∈ halfEdges v ↔ cond a.2 (source a.1 = v) (edge a.1 1 = vertex v)
  /-- Around a vertex the graph is that vertex, its half-edges counterclockwise in their order. -/
  star : ∀ v, ∃ h : ℂ → S, IsNetDisc o (U \ V.points) h ∧
    toGraphData.IsStar h unitSquare v ⟨1 / 2, 1 / 4⟩
      ((List.range (halfEdges v).length).map fun i : ℕ =>
        ⟨(i + 1) / ((halfEdges v).length + 1), 0⟩)

variable {o : OrientedAtlas S} {U : Set S} {V : BoundaryValue S C}

/-- Two coloured graphs `G` and `G'` with the same boundary value are **isotopic**: a continuous
family `H` of coloured graphs with this boundary value starts at a graph that coincides with `G` and
ends at one that coincides with `G'`.  Its vertices `p` and edges `γ` move, and the incidences and
colours, those of `D`, stay.  Graphs that differ in the numbering of their vertices and edges or in
the parametrisations coincide.

See more: kirillov-string-net-turaev-viro p.7
Convention: an isotopy of embedded graphs, not of the whole surface; the end points of the legs stay fixed. -/
def NetGraph.IsIsotopic (G G' : NetGraph o U V) : Prop :=
  ∃ (D : GraphData C S) (p : ℝ → Fin D.numVertices → S) (γ : ℝ → Fin D.numEdges → ℝ → S)
    (H : ℝ → NetGraph o U V),
    (∀ v, ContinuousOn (fun t => p t v) (Icc 0 1)) ∧
    (∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (H t).toGraphData = { D with vertex := p t, edge := γ t }) ∧
    (H 0).AgreeOutside G.toGraphData ∅ ∧ (H 1).AgreeOutside G'.toGraphData ∅

/-- A coloured graph in `U` seen in a larger part of the surface. -/
def NetGraph.ofSubset {U' : Set S} (hU : U ⊆ U') (G : NetGraph o U V) : NetGraph o U' V :=
  { G with
    edge_mem := fun e t ht =>
      sdiff_subset_sdiff_left (inter_subset_inter_left _ hU) (G.edge_mem e t ht)
    star := fun v =>
      let ⟨h, hh, hp⟩ := G.star v
      ⟨h, ⟨hh.isEmbedding, hh.mapsTo.mono_right (sdiff_subset_sdiff_left hU), hh.positive⟩, hp⟩ }

end Published3
