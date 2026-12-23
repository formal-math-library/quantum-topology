/-
Simple tangle diagrams on a surface with boundary.
-/
import Canon.Surface.Curve
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.UnitInterval

/-!
# Simple tangle diagrams

The stated skein algebra of a surface with boundary has a basis given by the diagrams of the
simplest kind: those without crossings in which no closed curve bounds a disc and no arc can be
moved into a boundary edge.  A diagram without crossings is given by the subset of the surface
that it covers, a finite system of disjoint closed curves and arcs.

## Main definitions

* `Skein.IsSimpleTangleDiagram I D`: the subset `D` of the surface is a simple tangle diagram.
-/

open scoped Manifold

open Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The arc `γ` of the surface `S` is a *trivial* arc of the diagram `D`: there is a homotopy
`h` of maps from `[0, 1]` to `S`, the first variable being the time, that starts at `γ`, keeps
the two end points `γ 0` and `γ 1` fixed at all times, never meets a point of `D` outside the
arc, and ends at a map into a single boundary edge of `S`, a connected component of the
boundary of `S`. -/
def IsTrivialArcOf (I : ModelWithCorners ℝ E H) (D : Set S) (γ : unitInterval → S) : Prop :=
  ∃ h : unitInterval × unitInterval → S, Continuous h ∧
    (∀ t, h (0, t) = γ t) ∧ (∀ s, h (s, 0) = γ 0 ∧ h (s, 1) = γ 1) ∧
    (∀ p, h p ∈ D → h p ∈ Set.range γ) ∧
    ∃ x, ∀ t, h (1, t) ∈ connectedComponentIn (I.boundary S) x

/-- The subset `D` of the surface `S` is a *simple `∂S`-tangle diagram*: a tangle diagram
without double points none of whose components is trivial.  That is, `D` is the union of
finitely many pairwise disjoint curves, its components, of two kinds:

* closed curves, which are simple closed curves that miss the boundary of `S`, none of them
  bounding a disc in `S`;
* arcs, the images of topological embeddings `γ` of `[0, 1]` that meet the boundary of `S`
  exactly in their end points `γ 0` and `γ 1`, none of them trivial (`Skein.IsTrivialArcOf`):
  no homotopy that fixes the end points of the arc and avoids the other components of `D`
  carries it into a single boundary edge of `S`.

There may be no components at all: the empty set is a simple diagram.

See more: le-triangular p.9
See more: costantino-le-stated-skein p.15; le-triangular p.9 ; costantino-le-stated-skein p.15
Convention: a diagram without double points has no over and under information and is given by the subset of the surface that it covers; its curves are topological; the surface is any manifold with boundary, and its boundary edges are the connected components of its boundary. -/
def IsSimpleTangleDiagram (I : ModelWithCorners ℝ E H) (D : Set S) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → Set S) (γ : Fin m → unitInterval → S),
    (∀ i, Surface.IsSimpleClosedCurve (c i) ∧ Disjoint (c i) (I.boundary S) ∧
      ¬ Surface.BoundsDisk (c i)) ∧
    (∀ j, IsEmbedding (γ j) ∧ (∀ t, γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1) ∧
      ¬ IsTrivialArcOf I D (γ j)) ∧
    Pairwise (Function.onFun Disjoint c) ∧
    Pairwise (Function.onFun Disjoint fun j => Set.range (γ j)) ∧
    (∀ i j, Disjoint (c i) (Set.range (γ j))) ∧
    D = (⋃ i, c i) ∪ ⋃ j, Set.range (γ j)

end Skein
