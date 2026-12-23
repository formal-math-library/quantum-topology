/-
Charts that linearise a vector field on the basin of a source.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.Morse.GradientLike
import Canon.Published2.Morse.StableManifold

/-!
# Charts on the basin of a source

The basin of a source of a vector field consists of the points whose trajectories come from the
source. If the field is linear near the source, the coordinates there extend along the trajectories
to the whole basin, which becomes a copy of `ℝⁿ` on which the flow acts by dilations.

## Main definition

* `Published2.Morse.IsBasinChart o ξ p φ`: the chart `φ` identifies the basin of the source `p` of
  the field `ξ` with `ℝⁿ` in this way and is positive for the orientation `o`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The chart `φ` is a **basin chart** of the source `p` of the vector field `ξ` on the manifold `M`
with the orientation `o`: an orientation-preserving diffeomorphism from the basin of `p`, which is
its unstable manifold, onto the whole of `ℝⁿ` that sends `p` to the origin and carries `ξ` to the
field `v ↦ v`. So it carries the flow of `ξ` to the dilations by `e^t`.

Original citation: Palis, de Melo, Geometric Theory of Dynamical Systems.
See more: standard notion (Laudenbach, A proof of Reidemeister-Singer's theorem by Cerf's methods,
arXiv:1202.1130)
Convention: the field expands at the rate `1` in all directions, as a gradient-like field does at a minimum; sources with other rates have no such chart. -/
structure IsBasinChart [T2Space M] {n : ℕ} (o : Orientation I M) (ξ : ∀ x : M, TangentSpace I x)
    (p : M) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop extends
    IsLinearChart I ξ p 0 φ where
  /-- The chart is defined on the basin. -/
  source_eq : φ.source = unstableManifold ξ p
  /-- Every vector is the coordinate vector of a point. -/
  target_eq : φ.target = Set.univ
  /-- The chart preserves orientation. -/
  preservesAt : ∀ x ∈ φ.source, o.PreservesAt (Orientation.euclidean n) φ x

end Published2.Morse
