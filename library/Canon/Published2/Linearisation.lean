import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The isotopy from a diffeomorphism to its derivative

A map that fixes the origin is joined to its derivative at the origin by the maps `x ↦ f (t x) / t`.
If `f` is a diffeomorphism, this is an isotopy from its derivative, at the time `0`, to `f`, at the
time `1`.
-/

namespace Published2.Linearisation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **linearising family** of a map `f` that is differentiable at the origin and fixes it: at a
time `t ≠ 0` the map `x ↦ t⁻¹ • f (t • x)`, and at the time `0` the derivative of `f` at the origin.

See more: standard textbooks -/
noncomputable def family (f : E → F) (t : ℝ) (x : E) : F :=
  if t = 0 then fderiv ℝ f 0 x else t⁻¹ • f (t • x)

end Published2.Linearisation
