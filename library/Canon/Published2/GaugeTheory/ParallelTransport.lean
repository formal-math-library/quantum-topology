/-
The parallel transport of a flat connection, as a path transport.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Topology.PathTransport

/-!
# Parallel transport

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`, for a group `G` of
matrices.  Its parallel transport along a smooth path is the path ordered exponential `P exp ∫ A`.
For a flat connection it depends on the homotopy class of the path alone, so that it extends to all
continuous paths as a path transport, a representation of the fundamental groupoid of `M`.

## Main definition

* `Published2.GaugeTheory.IsParallelTransport A φ τ`: the path transport `τ` is the parallel
  transport of the flat connection `A`.
-/

namespace Published2.GaugeTheory

open Gauge Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The path transport `τ` with values in the group `K`, whose elements are given as matrices by
`φ`, is the **parallel transport** of the flat connection `A`: along every smooth path from a point
to another it is the path ordered exponential `P exp ∫ A` of the connection.

See more: standard textbooks
Convention: only flat connections have one in this sense, as a path transport depends on the homotopy class of the path alone; factors of later times stand to the right, so that the transport of `A = u⁻¹ du` from `x` to `y` is `(u x)⁻¹ * u y`; for `SU(n)` the map `φ` is the inclusion in the matrices. -/
def IsParallelTransport (A : Connection I M G) {K : Type*} [Group K] (φ : K →* 𝔸)
    (τ : PathTransport M K) : Prop :=
  ∀ {x y : M} (γ : Path x y), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) →
    A.HasHolonomyAlong γ.extend (φ (τ.toFun γ))

end Published2.GaugeTheory
