/-
Closed differential forms on a manifold.
-/
import Canon.Manifold.DeRham

/-!
# Closed differential forms

A smooth differential form on a manifold is closed if its exterior derivative vanishes.

## Main definitions

* `Published3.closedForms I M q`: the real vector space of the closed forms of degree `q` on `M`.
-/

open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The real vector space of the **closed forms** of degree `q` on the manifold `M`: the smooth
real differential forms `η` of degree `q` with `dη = 0`.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: standard notion (Michor, Topics in Differential Geometry, 11.1; Looijenga, Riemann Surfaces) -/
def closedForms (q : ℕ) : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :=
  (LinearMap.ker (extDerivLinear I M q)).map (smoothForms I M q).subtype

end Published3
