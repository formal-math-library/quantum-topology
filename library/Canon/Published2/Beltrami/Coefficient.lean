/-
The Beltrami coefficient of a map of the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The Beltrami coefficient of a map

A map `f` of the plane that is differentiable in the real sense has the derivatives
`f_z = (f_x - i f_y) / 2` and `f_z̄ = (f_x + i f_y) / 2`. Their quotient `f_z̄ / f_z` measures how
far `f` is from being conformal: the complex structure that `f` pulls back to the plane depends on
this quotient alone. Multiplying the quotient by numbers of absolute value at most one joins the
complex structure of `f` to the standard one.

## Main definition

* `Published2.Beltrami.coefficient`: the quotient `f_z̄ / f_z`.
-/

namespace Published2.Beltrami

/-- The *Beltrami coefficient*, or complex dilatation, of a map `f` of the plane at the point `z`:
the quotient `f_z̄ / f_z`, where `f_z̄ = (f_x + i f_y) / 2` and `f_z = (f_x - i f_y) / 2` are
formed from the partial derivatives `f_x` and `f_y` of `f` at `z` in the real coordinates of
`z = x + i y`.

See more: standard textbooks
Convention: the coefficient is meant where `f` is differentiable in the real sense and `f_z` is not zero; elsewhere it is `0`. -/
noncomputable def coefficient (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2) /
    ((fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2)

end Published2.Beltrami
