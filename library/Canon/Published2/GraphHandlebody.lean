/-
Handlebodies in an oriented 3-manifold, presented as thickened graphs.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Handlebodies as thickened graphs

A handlebody in an oriented 3-manifold is a regular neighbourhood of a finite graph: it consists
of a ball around every vertex, the 0-handles, and of a solid cylinder along every edge, the
1-handles, each attached to the balls along its two end discs.

## Main definitions

* `Published2.oneHandle`: the standard 1-handle `B¹ × B²` in `ℝ³`.
* `Published2.GraphHandlebody o V E`: a handlebody in the oriented manifold `(M, o)` with 0-handles
  numbered by `V` and 1-handles numbered by `E`.
* `Published2.GraphHandlebody.body`: the union of the handles, a compact subset of `M`.
* `Published2.GraphHandlebody.region`: the open handlebody, an open set whose closure is the body.
* `Published2.GraphHandlebody.core`: the graph that the handlebody is a neighbourhood of.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Published2

/-- The standard 3-dimensional 1-handle `B¹ × B²`, a solid cylinder in `ℝ³`: the first coordinate
runs along its core `B¹ × {0}`, and the points whose first coordinate is `-1` or `1` form the
attaching region `S⁰ × B²`, two discs.

See more: piergallini-bobtcheva-four-dimensional-2 p.22
See more: barenz-barrett-dichromatic-state-sum p.18 -/
def oneHandle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ closedBall 0 1 ∧ !₂[p 1, p 2] ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A handlebody in the oriented 3-manifold `(M, o)`, presented as a thickened graph with finitely
many vertices `V` and edges `E`. It has a 0-handle `ball v` for every vertex, the image of the
closed unit ball of `ℝ³`, and a 1-handle `tube e` for every edge, the image of the standard
1-handle `B¹ × B²`. All these maps are smooth embeddings that preserve orientation. The 0-handles
are pairwise disjoint, the 1-handles are pairwise disjoint, and a 1-handle meets the 0-handles
exactly in its attaching region: the two end discs of `tube e` lie on the boundary spheres of the
0-handles at the two ends of the edge `e`.

See more: lackenby-algorithms-3-manifold-theory p.35
See more: piergallini-bobtcheva-four-dimensional-2 p.22
See more: piergallini-bobtcheva-four-dimensional-2 p.23
Convention: the handlebody lies in an oriented manifold and need not be connected; the handles are parametrised by orientation-preserving maps given on a neighbourhood of the standard handles; loops and multiple edges are allowed. -/
structure GraphHandlebody (o : Manifold.Orientation I M) (V E : Type*) where
  /-- The vertices at the two ends of an edge: `ends e false` where the first coordinate of the
  1-handle is `-1`, and `ends e true` where it is `1`. -/
  ends : E → Bool → V
  /-- The 0-handles. -/
  ball : V → EuclideanSpace ℝ (Fin 3) → M
  /-- The 1-handles. -/
  tube : E → EuclideanSpace ℝ (Fin 3) → M
  /-- There are finitely many vertices. -/
  finite_vertices : Finite V
  /-- There are finitely many edges. -/
  finite_edges : Finite E
  /-- The 0-handles are smooth up to the boundary. -/
  isLocalDiffeomorphOn_ball : ∀ v, IsLocalDiffeomorphOn (𝓡 3) I ∞ (ball v) (closedBall 0 1)
  /-- The 0-handles preserve orientation. -/
  preservesAt_ball : ∀ v, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (Manifold.Orientation.euclidean 3).PreservesAt o (ball v) x
  /-- The 0-handles are embedded and pairwise disjoint. -/
  ball_inj : ∀ v v', ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ball v x = ball v' x' → v = v' ∧ x = x'
  /-- The 1-handles are smooth up to the boundary. -/
  isLocalDiffeomorphOn_tube : ∀ e, IsLocalDiffeomorphOn (𝓡 3) I ∞ (tube e) oneHandle
  /-- The 1-handles preserve orientation. -/
  preservesAt_tube : ∀ e, ∀ p ∈ oneHandle,
    (Manifold.Orientation.euclidean 3).PreservesAt o (tube e) p
  /-- The 1-handles are embedded and pairwise disjoint. -/
  tube_inj : ∀ e e', ∀ p ∈ oneHandle, ∀ p' ∈ oneHandle, tube e p = tube e' p' → e = e' ∧ p = p'
  /-- The two end discs of a 1-handle lie on the boundary spheres of the 0-handles at its ends. -/
  tube_end_mem : ∀ e b, ∀ p ∈ oneHandle, p 0 = (if b then 1 else -1) →
    tube e p ∈ ball (ends e b) '' sphere 0 1
  /-- Apart from its end discs a 1-handle does not meet the 0-handles. -/
  abs_eq_one_of_tube_eq_ball : ∀ e v, ∀ p ∈ oneHandle,
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, tube e p = ball v x → |p 0| = 1

namespace GraphHandlebody

variable {o : Manifold.Orientation I M} {V E : Type*} (G : GraphHandlebody o V E)

/-- The handlebody as a subset of the manifold: the union of its 0-handles and 1-handles.

See more: lackenby-algorithms-3-manifold-theory p.35
See more: piergallini-bobtcheva-four-dimensional-2 p.23 -/
def body : Set M :=
  (⋃ v, G.ball v '' closedBall 0 1) ∪ ⋃ e, G.tube e '' oneHandle

/-- The open handlebody, an open regular neighbourhood of the core graph: the union of the open
0-handles and of the 1-handles without their side walls `B¹ × S¹`. Each open end disc of a 1-handle
is included.

See more: lackenby-algorithms-3-manifold-theory p.35
Convention: the open handlebody leaves out the free boundary of the handles and contains the open discs along which the 1-handles are attached. -/
def region : Set M :=
  (⋃ v, G.ball v '' Metric.ball 0 1) ∪
    ⋃ e, G.tube e ''
      {p | p 0 ∈ closedBall 0 1 ∧ !₂[p 1, p 2] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1}

/-- The core of the handlebody, or its spine, an embedded graph: a vertex at the centre of every
0-handle, and for every 1-handle an edge that runs along the core `B¹ × {0}` of the 1-handle and is
joined to the vertices at its two ends by straight segments of the 0-handles.

See more: lackenby-algorithms-3-manifold-theory p.35
Convention: inside a 0-handle an edge runs along the radius from the centre to the point where the core of the 1-handle ends. -/
def core : Set M :=
  range (fun v => G.ball v 0) ∪
    (⋃ e, G.tube e '' {p | p 0 ∈ closedBall 0 1 ∧ !₂[p 1, p 2] = (0 : EuclideanSpace ℝ (Fin 2))}) ∪
    {m | ∃ e b, ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      G.ball (G.ends e b) x = G.tube e (EuclideanSpace.single 0 (if b then 1 else -1)) ∧
        m = G.ball (G.ends e b) (s • x)}

end GraphHandlebody

end Published2

end
