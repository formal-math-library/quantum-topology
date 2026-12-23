/-
Orthonormal parallel frames of the adjoint bundle.
-/
import Canon.Gauge.Connection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Parallel frames of the adjoint bundle

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`, for a group `G` of
matrices with Lie algebra `𝔤`, and let `B` be an inner product on `𝔤`.  Over an open set `U` the
adjoint bundle is the product of `U` and `𝔤`.  When `B` is invariant, a flat connection has an
orthonormal parallel frame of this bundle near each point; the transition matrices of such frames
are the locally constant coefficients from which the Reidemeister torsion of `A` is computed.

## Main definition

* `Published2.GaugeTheory.IsParallelFrameOn A B U e`: the family `e` is an orthonormal parallel
  frame of the adjoint bundle over `U`.
-/

namespace Published2.GaugeTheory

open Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The family `e` is an **orthonormal parallel frame** of the adjoint bundle over the open set `U`,
for the connection `A` on the trivial principal `G`-bundle over the manifold `M` and the inner
product `B` on the Lie algebra of `G`: its members are smooth maps from `U` to the Lie algebra with
`d_A e = de + [A, e] = 0`, and at each point of `U` their values are an orthonormal basis of the Lie
algebra.

See more: standard textbooks
Convention: the Lie algebra is the real span of `Gauge.lieAlgebra G`; `B` is given on all of the algebra `𝔸`, as is `-Re tr (X Y)`, but only its values on the Lie algebra matter; the values of `e` outside `U` play no part. -/
structure IsParallelFrameOn (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸) (U : Set M)
    {ι : Type*} (e : ι → M → 𝔸) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The members of the family are smooth on the set. -/
  contMDiffOn : ∀ i, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (e i) U
  /-- The members of the family are parallel. -/
  parallel : ∀ i, ∀ x ∈ U, ∀ v : TangentSpace I x,
    mvfderiv I (e i) x v + (A x ![v] * e i x - e i x * A x ![v]) = 0
  /-- The values at each point span the Lie algebra. -/
  span_eq : ∀ x ∈ U, Submodule.span ℝ (Set.range fun i => e i x) = Submodule.span ℝ (lieAlgebra G)
  /-- The values at each point have length one. -/
  apply_self : ∀ x ∈ U, ∀ i, B (e i x) (e i x) = 1
  /-- The values at each point are orthogonal. -/
  apply_ne : ∀ x ∈ U, ∀ i j, i ≠ j → B (e i x) (e j x) = 0

end Published2.GaugeTheory
