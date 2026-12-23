/-
Drawings of systems of curves in the plane with a height: immersed drawings, double points, and
Morse drawings of graphs.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Order.LocalExtr

/-!
# Morse drawings

A system of strands in space is drawn by projecting it to the plane.  The drawing is a family of
plane curves `c i : ℝ → ℝ × ℝ`, of which the times in `K i` count: an interval `[0, 1]` for an arc,
and a period `[0, 1)` for a closed strand.  So distinct points of the strands are distinct pairs
`(i, s)`.  The second coordinate of the plane is the height.

A graph has strands and vertices.  The strands in a set `C` are closed.  The others are arcs with
the two ends `(i, 0)` and `(i, 1)`, and `E j` is the set of the ends that are joined at the vertex
`j`.  An end at no vertex is a free end, like those of a tangle.  In a drawing of the graph the
vertex `j` is a subset `v j` of the plane: a point, or a disc if it is the coupon of a ribbon graph.

## Main definitions

* `Published2.PlaneDrawing.IsImmersed K c`: the drawing has no cusps.
* `Published2.PlaneDrawing.IsDoublePoint K c a b`: two points of the strands lie over one point.
* `Published2.PlaneDrawing.IsFeature K c v F`: `F` is an extremum of the height, a crossing or a
  vertex.
* `Published2.PlaneDrawing.IsGeneric K c v`: the drawing is in general position for the height.
* `Published2.PlaneDrawing.IsMorse C E c v`: a Morse drawing of a graph.
-/

open Set
open scoped ContDiff

namespace Published2.PlaneDrawing

variable {ι ν : Type*}

section Strands

variable (K : ι → Set ℝ) (c : ι → ℝ → ℝ × ℝ) (v : ν → Set (ℝ × ℝ))

/-- The drawing is **immersed**: it has no cusps, as no strand has velocity zero in the plane.

See more: khovanov-functor-valued-tangles p.27
Convention: velocities are those of maps of the whole line. -/
def IsImmersed : Prop :=
  ∀ i, ∀ s ∈ K i, deriv (c i) s ≠ 0

/-- The points `a` and `b` of the strands form a **double point** of the drawing: they are distinct
and are drawn at one point of the plane.

See more: cdm-vassiliev-book p.21
Convention: the two branches may be tangent, and further ones may pass; a crossing of the source is a double point of a drawing in general position. -/
def IsDoublePoint (a b : ι × ℝ) : Prop :=
  a.2 ∈ K a.1 ∧ b.2 ∈ K b.1 ∧ a ≠ b ∧ c a.1 a.2 = c b.1 b.2

/-- The set `F` of points of the strands and of vertices is a **feature** of the drawing: one point
at which the height has a local minimum or maximum along its strand, the two points of a crossing,
or one vertex.

See more: bar-natan-dancso-w-knotted-ii p.58 -/
def IsFeature (F : Set (ι × ℝ ⊕ ν)) : Prop :=
  (∃ a : ι × ℝ, a.2 ∈ K a.1 ∧ IsLocalExtr (fun s ↦ (c a.1 s).2) a.2 ∧ F = {.inl a}) ∨
    (∃ a b, IsDoublePoint K c a b ∧ (∀ j, c a.1 a.2 ∉ v j) ∧ F = {.inl a, .inl b}) ∨
      ∃ j, F = {.inr j}

/-- At the times in `K` the drawing is in general position for the height: the strands are smooth
and immersed, the critical points of the height along them are nondegenerate, crossings are
transversal, and distinct features have different heights. -/
def IsGeneric : Prop :=
  (∀ i, ∀ s ∈ K i, ContDiffAt ℝ ∞ (c i) s) ∧ IsImmersed K c ∧
  (∀ i, ∀ s ∈ K i, deriv (fun r ↦ (c i r).2) s = 0 → deriv (deriv fun r ↦ (c i r).2) s ≠ 0) ∧
  (∀ a b, IsDoublePoint K c a b → (∀ j, c a.1 a.2 ∉ v j) →
    LinearIndependent ℝ ![deriv (c a.1) a.2, deriv (c b.1) b.2]) ∧
  ∀ F F' : Set (ι × ℝ ⊕ ν), IsFeature K c v F → IsFeature K c v F' →
    ∀ x ∈ F, ∀ y ∈ F', ∀ p ∈ Sum.elim (fun a ↦ {c a.1 a.2}) v x,
      ∀ q ∈ Sum.elim (fun a ↦ {c a.1 a.2}) v y, p.2 = q.2 → F = F'

end Strands

variable (C : Set ι) (E : ν → Set (ι × ℝ)) (c : ι → ℝ → ℝ × ℝ) (v : ν → Set (ℝ × ℝ))

/-- The times of the strand `i` of a graph with the closed strands `C`: all of `[0, 1]`, but `1`
does not count for a closed strand, as it gives the same point as `0`. -/
def times (i : ι) : Set ℝ :=
  {s | s ∈ Icc 0 1 ∧ (i ∈ C → s ≠ 1)}

/-- The plane curves `c i` and the subsets `v j` of the plane form a **Morse drawing** of the graph
with the closed strands `C` in which the ends `E j` of the other strands are joined at the vertex
`j`.

* Each vertex is a point or a connected set, and the strands meet it exactly in the ends that are
  joined there.
* The strands are smooth and immersed, and the height is a Morse function on them: its critical
  points are nondegenerate.
* At a crossing the two branches are transversal.
* Every feature of the drawing (local minima and maxima, crossings and vertices) has its own height.
  In particular no three points of the strands are drawn at one point, and no extremum lies on
  another strand.

See more: bar-natan-dancso-w-knotted-ii p.58
Convention: crossings are transversal, as in every knot diagram; strands may have free ends, as in a tangle; arcs are smooth beyond their ends; a vertex may be drawn as a connected set, like the coupon of a ribbon graph. -/
structure IsMorse : Prop where
  periodic : ∀ i ∈ C, Function.Periodic (c i) 1
  ends : ∀ j, ∀ a ∈ E j, a.1 ∉ C ∧ (a.2 = 0 ∨ a.2 = 1)
  isConnected_vertex : ∀ j, IsConnected (v j)
  mem_vertex : ∀ i, ∀ s ∈ times C i, ∀ j, c i s ∈ v j ↔ (i, s) ∈ E j
  generic : IsGeneric (times C) c v

end Published2.PlaneDrawing
