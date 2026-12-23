import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# Cut systems and transversal graphs

A cut system is a finite family of disjoint arcs across a part `U` of a surface, with ends outside
`U`: the edges of a cell decomposition in the punctured surface, or a radius of the annulus. A
coloured graph is transversal to it when no vertex lies on a cut and there are finitely many
crossings, each with a disc in which graph and cut are the two middle lines of a square.

## Main definitions

* `Canon.StringNet.IsCutSystem`: the cut systems.
* `Canon.StringNet.GraphData.support`: the points of a graph.
* `Canon.StringNet.GraphData.IsTransversal`: the graphs in general position to a cut system.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe s v u

variable {S : Type s} [TopologicalSpace S] {C : Type u}

/-- Arcs with disjoint interiors in `U`, with ends outside `U` and away from the boundary
points. -/
structure IsCutSystem {κ : Type*} (U : Set S) (B : BoundaryValue S C) (a : κ → ℝ → S) : Prop where
  /-- The arcs are continuous. -/
  continuousOn : ∀ i, ContinuousOn (a i) (Icc 0 1)
  /-- An arc does not meet itself away from its ends. -/
  injOn : ∀ i, InjOn (a i) (Ioo 0 1)
  /-- Two arcs do not meet away from their ends. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (a i '' Ioo 0 1) (a j '' Ioo 0 1)
  /-- Away from their ends the arcs lie in `U`, inside the surface. -/
  mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, a i t ∈ U ∩ manifoldInterior 2 S
  /-- The arcs start outside `U`. -/
  zero_notMem : ∀ i, a i 0 ∉ U
  /-- The arcs end outside `U`. -/
  one_notMem : ∀ i, a i 1 ∉ U
  /-- No boundary point is on an arc. -/
  point_notMem : ∀ i b, B.point b ∉ a i '' Icc 0 1

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {B : BoundaryValue S C}

/-- The points of a graph: its vertices and edges. -/
def GraphData.support (G : GraphData B) : Set S :=
  range G.vertex ∪ ⋃ e, G.edge e '' Icc 0 1

/-- No vertex is on a cut, each cut meets the graph finitely often, and around each crossing
there is a disc, with centre the crossing, in which the graph is the vertical middle line of the
square and the cuts are the horizontal one. -/
structure GraphData.IsTransversal {κ : Type*} (G : GraphData B) (o : SurfaceOrientation S)
    (U : Set S) (a : κ → ℝ → S) : Prop where
  /-- No vertex is on a cut. -/
  vertex_notMem : ∀ v i, G.vertex v ∉ a i '' Icc 0 1
  /-- Each cut has finitely many crossings. -/
  finite : ∀ i, {t ∈ Icc (0 : ℝ) 1 | a i t ∈ G.support}.Finite
  /-- Each crossing is a straight one. -/
  crossing : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, a i t ∈ G.support →
    ∃ h : ℂ → S, IsEmbeddedSquare o (U \ range B.point) h ∧ h ⟨1 / 2, 1 / 2⟩ = a i t ∧
      ∀ z ∈ unitSquare, (h z ∈ G.support ↔ z.re = 1 / 2) ∧
        ∀ j, (h z ∈ a j '' Icc 0 1 ↔ j = i ∧ z.im = 1 / 2)

end Canon.StringNet
