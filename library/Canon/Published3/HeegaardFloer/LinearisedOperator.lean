/-
The linearised equation of holomorphic strips.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# The linearised equation of holomorphic strips

A holomorphic disk, read on the strip `[0, 1] × ℝ` with the coordinates `(s, t)`, solves the
equation `∂u/∂s + J_s ∂u/∂t = 0`.  The derivative of this equation at a solution is a linear
operator on the vector fields along it.  It decides whether the solutions near `u` form a manifold.

## Main definition

* `Published3.linearisedOperator J u ν`: the linearised equation at the strip `u`, applied to `ν`.
-/

open scoped Manifold
open HeegaardFloer

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The **linearised equation of holomorphic strips**,
`D_u ν = dν/ds + J_s dν/dt + (∇_ν J_s) du/dt`,
at the point `p = (s, t)` of the strip `[0, 1] × ℝ`.  Here `u` is a map of the strip into the
manifold `X`, `ν` a vector field along `u`, and `J` a path of almost complex structures on `X`.  It
is the derivative of the equation `du/ds + J_s du/dt = 0` in the direction `ν`.

See more: ozsvath-szabo-holomorphic-disks p.21
Convention: `∇` is the flat connection of the chart of `X` at `u p`, where the source does not specify it; if `u` solves the equation at `p`, every chart gives the same value. Fields need not be Sobolev, decay at the ends or be tangent to `T_α` and `T_β` on the edges, where derivatives are one-sided. -/
def linearisedOperator
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : ℝ × ℝ → X)
    (ν : ∀ q, TangentSpace 𝓘(ℝ, E) (u q)) (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, E) (u p) :=
  let φ := extChartAt 𝓘(ℝ, E) (u p)
  let Js : E →L[ℝ] E := J p.1 (u p)
  let du : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p
  let dν : ℝ × ℝ →L[ℝ] E :=
    fderivWithin ℝ (fun q => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u q) (ν q) : E)) strip p
  let dJ : E →L[ℝ] E →L[ℝ] E :=
    fderiv ℝ (fun z => pathInChart 𝓘(ℝ, E) J (u p) (p.1, z)) (φ (u p))
  show E from dν (1, 0) + Js (dν (0, 1)) + dJ (ν p) (du (0, 1))

end Published3

end
