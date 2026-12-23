/-
The Cauchy-Riemann operator on maps of the strip.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The Cauchy-Riemann operator on maps of the strip

The coordinates of the strip `[0, 1] × ℝ` are `(s, t)`.  For a map `u` of the strip into a manifold
with a family `J_{s,t}` of almost complex structures, often a path `J_s`, the vector field
`∂̄_J u = ∂u/∂s + J_{s,t} ∂u/∂t` along `u` vanishes exactly when `u` is holomorphic.

## Main definition

* `Published2.DelBar.delbar I J U u`: the vector field `∂̄_J u` along the map `u` into a manifold.
-/

open scoped Manifold

noncomputable section

namespace Published2.DelBar

/-- The *Cauchy-Riemann operator* `∂̄_J` of a family `J = J_{s,t}` of almost complex structures on
the manifold `X`, applied to the map `u` of the strip `[0, 1] × ℝ`, or of a part `U` of it, into
`X`: the vector field `∂u/∂s + J_{s,t} ∂u/∂t` along `u`.  When `u` is differentiable on `U`, it is
zero exactly when `u` is holomorphic for `J`.  A path `J_s` is the case of a family that does not
depend on `t`.

See more: ozsvath-szabo-holomorphic-disks p.21
Convention: `U` is a set with unique derivatives, such as the closed strip, and derivatives are taken within it; where `u` has no derivative the value is zero; the vector is twice the value of the form `∂̄_J u` of type `(0, 1)` on `∂/∂s`. -/
def delbar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (J : ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → X)
    (p : ℝ × ℝ) : TangentSpace I (u p) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u U p ((1, 0) : ℝ × ℝ) +
    J p.1 p.2 (u p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u U p ((0, 1) : ℝ × ℝ))

end Published2.DelBar
