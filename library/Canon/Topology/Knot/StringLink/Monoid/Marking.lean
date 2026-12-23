/-
Marked points of a surface, over which string links are formed, after Habiro, Claspers and finite
type invariants of links, §5.1.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Markings of a surface

A marking of a surface `S` is a list of `n` distinct interior points.  String links over the
marking run in the cylinder `S × [0, 1]` from each point at the bottom to the same point at the
top.

## Main definitions

* `SurfaceMarking`: `n` marked points with disjoint closed squares centred at them.

## Implementation notes

Links of a `LinkPattern` come with a thickening of every component to an injective family of
squares, so a marking records that such squares exist around its points.  On a Hausdorff surface
this asks no more than that the points be distinct and lie in the interior; the tests prove it.
-/

open scoped unitInterval Manifold

/-- A choice of `n` distinct points in the interior of `S`, numbered by `Fin n`, which will carry
the ends of string links.  Distinctness is part of `exists_squares`: some injective continuous
map from `n` squares into `S` has the `i`-th point as the centre of the `i`-th square.

See more: habiro-claspers p.38
Convention: `S` is any space charted on a model with corners; connectedness, orientability and dimension two are assumed only where they are needed; on a Hausdorff `S` of dimension at least two, so on every surface, `exists_squares` asks only that the interior points be distinct, and for other `S`, outside the source's domain, the squares are what thickened links need. -/
structure SurfaceMarking {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (𝓢 : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] (n : ℕ) where
  /-- The marked points. -/
  point : Fin n → S
  /-- No marked point is on the boundary. -/
  point_mem_interior : ∀ i, point i ∈ 𝓢.interior S
  /-- The marked points are the centres of pairwise disjoint embedded squares. -/
  exists_squares : ∃ q : C(Fin n × I × I, S), Function.Injective q ∧
    ∀ i, q (i, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = point i
