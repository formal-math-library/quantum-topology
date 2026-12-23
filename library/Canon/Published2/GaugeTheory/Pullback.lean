/-
The pullback of a connection along a smooth map.
-/
import Canon.Gauge.Connection
import Canon.Published2.DifferentialForm.Basic

/-!
# Pullback of connections

A smooth map `f : M → N` pulls the trivial principal bundle over `N` back to the trivial one over
`M`, and connections on the one to connections on the other.  The case of a covering projection,
such as that of `ℝᵈ` onto the torus `ℝᵈ / ℤᵈ`, gives the connection on the covering space.

## Main definitions

* `Published2.GaugeTheory.pullback f A`: the pullback of the connection `A` along `f`.
-/

noncomputable section

namespace Published2.GaugeTheory

open Gauge
open scoped Manifold ContDiff

/-- The *pullback* of a connection `A` on the trivial principal `G`-bundle over `N` along a smooth
map `f : M → N`: the connection on the trivial bundle over `M` whose form is the pullback of the
form of `A`.

See more: standard textbooks
Convention: on trivial bundles, where a connection is its form. -/
def pullback {E H E' H' M N 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (f : C^∞⟮I, M; J, N⟯)
    (A : Connection J N G) : Connection I M G where
  toFun := DifferentialForm.pullback I J f A
  smooth' := A.smooth'.pullback f.contMDiff
  mem_lieAlgebra' _ _ := A.mem_lieAlgebra' _ _

end Published2.GaugeTheory
