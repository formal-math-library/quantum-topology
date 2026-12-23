/-
Systems of disjoint curves on a surface that do not separate it.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Non-separating systems of curves

A cut system of a closed surface consists of disjoint simple closed curves whose complement is
connected. The proofs that construct cut systems step by step look at such systems in a part of the
surface, for instance in the complement of the curves that are already chosen.

## Main definition

* `Published2.CurveSystem.IsNonseparatingIn J V c`: the curves `c` form a non-separating system in
  the part `V` of the surface.
-/

namespace Published2.CurveSystem

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The closed curves `c i` on the surface `S` form a **non-separating system** in the part `V` of
`S`: they are smooth simple closed curves in `V`, no two of them meet, and cutting `V` along all of
them leaves it connected. On a closed surface of genus `g` the systems of `g` curves with `V = S`
are the cut systems.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: the curves are parametrised by the unit circle and numbered by any set; `V` is any subset, usually an open one, and the empty system is non-separating when `V` is connected. -/
structure IsNonseparatingIn {ι : Type*} (V : Set S) (c : ι → Circle → S) : Prop where
  /-- The curves are smooth simple closed curves. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (c i)
  /-- The curves lie in `V`. -/
  range_subset : ∀ i, range (c i) ⊆ V
  /-- Different curves are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))
  /-- The curves together do not disconnect `V`. -/
  isConnected_diff : IsConnected (V \ ⋃ i, range (c i))

end Published2.CurveSystem
