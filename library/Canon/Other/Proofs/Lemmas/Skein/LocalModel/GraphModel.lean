import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Relation

/-!
# Thickened graphs in a three-manifold

A graph model is a finite graph embedded in an oriented three-manifold with a thickening: a
coordinate ball of radius three around each vertex and a coordinate slab around each edge. An end
of an edge enters its ball straight along a radius in the horizontal plane, and there the two
systems of coordinates differ by a fixed affine map, so that height is common to all of them.
Diagrams in the balls and the slabs are the diagrams of the skeins of the thickening.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric

namespace Canon.Skein

/-- The sign of an end of an edge: `1` for `true`, `-1` for `false`. -/
def endSign (s : Bool) : ℝ := if s then 1 else -1

/-- The horizontal unit vector of a given angle. -/
def radialVector (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ, Real.sin θ, 0]

/-- The point of a ball that is glued to the point `p` of a slab at the end `s` of its edge, when
that end enters along the direction `θ` and the slab has half width `w` there. The first
coordinate of the slab becomes the radius `4 - |p 0|`, the second runs across the radius and the
third is the height; the standard frame stays positive at both ends. -/
def portMap (w θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (4 - endSign s * p 0) • radialVector θ
    - (endSign s * w * p 1) • radialVector (θ + Real.pi / 2) + (w * p 2) • !₂[0, 0, 1]

/-- The closed slab of an edge. -/
def closedSlab : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| ≤ 2 ∧ |p 1| ≤ 1 ∧ |p 2| ≤ 1}

/-- The open slab of an edge. -/
def openSlab : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| < 2 ∧ |p 1| < 1 ∧ |p 2| < 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A thickened graph in an oriented three-manifold: coordinate balls at the vertices and
coordinate slabs along the edges, which meet only at the ports, where they are glued by
`portMap`. -/
structure GraphModel (o : ManifoldOrientation I M) where
  /-- The vertices. -/
  Vertex : Type
  /-- The edges. -/
  Edge : Type
  [fintypeVertex : Fintype Vertex]
  [fintypeEdge : Fintype Edge]
  /-- The vertex at each end of each edge. -/
  endPoint : Edge × Bool → Vertex
  /-- The direction in which each end enters its ball. -/
  angle : Edge × Bool → ℝ
  /-- The half width of the ports. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 4
  /-- The coordinates at a vertex. -/
  ball : Vertex → EuclideanSpace ℝ (Fin 3) → M
  /-- The coordinates along an edge. -/
  tube : Edge → EuclideanSpace ℝ (Fin 3) → M
  isPositiveEmbedding_ball : ∀ v, IsPositiveEmbedding o (ball v)
  isPositiveEmbedding_tube : ∀ e, IsPositiveEmbedding o (tube e)
  disjoint_ball : ∀ v v', v ≠ v' → Disjoint (ball v '' closedBall 0 3) (ball v' '' closedBall 0 3)
  disjoint_tube : ∀ e e', e ≠ e' → Disjoint (tube e '' closedSlab) (tube e' '' closedSlab)
  tube_eq_ball : ∀ e s, ∀ p ∈ closedSlab, 1 / 2 ≤ endSign s * p 0 →
    tube e p = ball (endPoint (e, s)) (portMap width (angle (e, s)) s p)
  eq_portMap_of_ball_eq_tube : ∀ v e, ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3,
    ∀ p ∈ closedSlab, ball v q = tube e p → ∃ s, 1 / 2 ≤ endSign s * p 0 ∧
      endPoint (e, s) = v ∧ q = portMap width (angle (e, s)) s p

namespace GraphModel

variable {o : ManifoldOrientation I M}

instance (Γ : GraphModel o) : Fintype Γ.Vertex := Γ.fintypeVertex

instance (Γ : GraphModel o) : Fintype Γ.Edge := Γ.fintypeEdge

/-- The open thickening: the open balls and the open slabs. -/
def region (Γ : GraphModel o) : Set M :=
  (⋃ v, Γ.ball v '' Metric.ball 0 3) ∪ ⋃ e, Γ.tube e '' openSlab

/-- The closed thickening. -/
def closedRegion (Γ : GraphModel o) : Set M :=
  (⋃ v, Γ.ball v '' closedBall 0 3) ∪ ⋃ e, Γ.tube e '' closedSlab

/-- The graph itself: the centres of the balls, their radii towards the ports and the middle
parts of the axes of the slabs. -/
def spine (Γ : GraphModel o) : Set M :=
  (⋃ v, {Γ.ball v 0}) ∪
    (⋃ a, (fun r : ℝ => Γ.ball (Γ.endPoint a) (r • radialVector (Γ.angle a))) '' Icc 0 3) ∪
    ⋃ e, (fun t : ℝ => Γ.tube e !₂[t, 0, 0]) '' Icc (-1) 1

/-- Two vertices are adjacent if an edge joins them. -/
def Adjacent (Γ : GraphModel o) (v v' : Γ.Vertex) : Prop :=
  ∃ e s, Γ.endPoint (e, s) = v ∧ Γ.endPoint (e, !s) = v'

/-- A graph model is connected if any two vertices are joined by a path of edges. -/
def IsConnectedGraph (Γ : GraphModel o) : Prop :=
  Nonempty Γ.Vertex ∧ ∀ v v', Relation.ReflTransGen Γ.Adjacent v v'

/-- The first Betti number of the graph, when it is connected. -/
def genus (Γ : GraphModel o) : ℤ :=
  (Fintype.card Γ.Edge : ℤ) - Fintype.card Γ.Vertex + 1

/-- The open thickening is open. -/
theorem isOpen_region (Γ : GraphModel o) : IsOpen Γ.region := by
  refine (isOpen_iUnion fun v => ?_).union (isOpen_iUnion fun e => ?_)
  · exact (Γ.isPositiveEmbedding_ball v).1.isOpenMap _ Metric.isOpen_ball
  · refine (Γ.isPositiveEmbedding_tube e).1.isOpenMap _ ?_
    simp only [openSlab, setOf_and]
    exact ((isOpen_lt (by fun_prop) continuous_const)).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const))

end GraphModel

end Canon.Skein
