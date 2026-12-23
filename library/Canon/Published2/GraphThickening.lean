import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.UnitInterval

/-!
# Thickened graphs

A regular neighbourhood of a finite graph in a space consists of a ball around every vertex, the
0-handles, and of a tube along every edge, the 1-handles. A tube is the product of a disc and an
interval, and it is attached to the balls along its two end discs.

## Main definitions

* `Published2.GraphThickening n V E X`: a thickened graph in the space `X`, with vertices `V`, edges
  `E` and tubes whose discs have dimension `n`.
* `Published2.GraphThickening.body`: the regular neighbourhood, the union of the handles.
* `Published2.GraphThickening.core`: the graph itself.
* `Published2.GraphThickening.cocore`: the disc across a tube halfway along its edge.
-/

open Metric Set Topology

namespace Published2

/-- A thickened graph in the topological space `X`: a regular neighbourhood of a finite graph with
vertices `V` and edges `E`, with its decomposition into handles. It has a 0-handle `ball v` for
every vertex, an embedded closed ball of dimension `n + 1`, and a 1-handle `tube e` for every edge,
the embedded product of a closed ball of dimension `n` and the unit interval, whose coordinate
tells how far one has come along the edge. The 0-handles are pairwise disjoint, the 1-handles are
pairwise disjoint, and a 1-handle meets the 0-handles exactly in its two end discs, which lie on
the boundary spheres of the 0-handles at the two ends of its edge.

The handles are tame: each of them extends to a homeomorphism from a neighbourhood of the ball or
of the product in the Euclidean space of dimension `n + 1` onto an open subset of `X`. So near the
handles `X` is a manifold of this dimension without boundary.

See more: lackenby-algorithms-3-manifold-theory p.35
See more: piergallini-bobtcheva-four-dimensional-2 p.22
Convention: the graph may have loops and multiple edges and need not be connected; the handles are topological, where the sources have smooth or piecewise linear ones, and `X` need not be a manifold away from them. -/
structure GraphThickening (n : ℕ) (V E X : Type*) [TopologicalSpace X] where
  /-- The vertices at the two ends of an edge: `ends e false` where its coordinate is `0`, and
  `ends e true` where it is `1`. -/
  ends : E → Bool → V
  /-- The 0-handles. -/
  ball : V → closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → X
  /-- The 1-handles. -/
  tube : E → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval → X
  /-- There are finitely many vertices. -/
  finite_vertices : Finite V
  /-- There are finitely many edges. -/
  finite_edges : Finite E
  /-- The 0-handles are embedded and pairwise disjoint. -/
  isEmbedding_ball : IsEmbedding
    fun p : Σ _ : V, closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => ball p.1 p.2
  /-- The 1-handles are embedded and pairwise disjoint. -/
  isEmbedding_tube : IsEmbedding
    fun p : Σ _ : E, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval => tube p.1 p.2
  /-- The 0-handles are tame. -/
  exists_extend_ball : ∀ v, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) X,
    closedBall 0 1 ⊆ φ.source ∧ ∀ y, ball v y = φ y
  /-- The 1-handles are tame. -/
  exists_extend_tube : ∀ e, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) X,
    closedBall 0 1 ×ˢ Icc 0 1 ⊆ φ.source ∧ ∀ p, tube e p = φ (p.1, p.2)
  /-- The two end discs of a 1-handle lie on the boundary spheres of the 0-handles at its ends. -/
  tube_end_mem : ∀ e b x, tube e (x, if b then 1 else 0) ∈ ball (ends e b) '' {y | ‖y.1‖ = 1}
  /-- Apart from its end discs a 1-handle does not meet the 0-handles. -/
  eq_zero_or_eq_one_of_tube_eq_ball : ∀ e p v y, tube e p = ball v y → p.2 = 0 ∨ p.2 = 1

namespace GraphThickening

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : GraphThickening n V E X)

/-- The regular neighbourhood of the graph: the union of the 0-handles and the 1-handles.

See more: lackenby-algorithms-3-manifold-theory p.35 -/
def body : Set X :=
  (⋃ v, range (T.ball v)) ∪ ⋃ e, range (T.tube e)

/-- The graph that is thickened, the core of its regular neighbourhood: a vertex at the centre of
every 0-handle, and for every 1-handle an edge that runs along the axis of the tube and is joined to
the vertices at its two ends by straight segments of the 0-handles.

See more: lackenby-algorithms-3-manifold-theory p.35
Convention: inside a 0-handle an edge runs along the radius from the centre to the point where the axis of the tube ends. -/
def core : Set X :=
  (⋃ v, T.ball v '' {y | y.1 = 0}) ∪ (⋃ e, T.tube e '' {p | p.1.1 = 0}) ∪
    ⋃ (e) (b : Bool), T.ball (T.ends e b) '' {z | ∃ x y, x.1 = 0 ∧
      T.tube e (x, if b then 1 else 0) = T.ball (T.ends e b) y ∧ z.1 ∈ segment ℝ 0 y.1}

/-- The cocore of the 1-handle of an edge, also called its meridian disc: the disc across the tube
halfway along the edge.

See more: piergallini-bobtcheva-four-dimensional-2 p.22 -/
def cocore (e : E) : Set X :=
  T.tube e '' {p | (p.2 : ℝ) = 1 / 2}

end GraphThickening

end Published2
