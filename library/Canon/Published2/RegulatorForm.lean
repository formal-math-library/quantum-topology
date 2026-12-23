/-
The regulator form of two functions and the variation of the volume of a knot complement.
-/
import Canon.APolynomial
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The regulator form

For two functions `f` and `g` without zeros the 1-form `log |f| d(arg g) - log |g| d(arg f)` is
closed if they are holomorphic functions of one variable. Its integrals give volumes of hyperbolic
3-manifolds.

## Main definitions

* `Published2.RegulatorForm.regulatorForm f g`: this 1-form.
* `Published2.RegulatorForm.volumeVariation p`: the differential of the volume of the complement of
  a knot, a 1-form on the curve `A(l, m) = 0` of its A-polynomial.
-/

open Metric MvPolynomial
open scoped Manifold

namespace Published2.RegulatorForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **regulator form** `η[f, g] = log |f| d(arg g) - log |g| d(arg f)` of two differentiable
functions `f` and `g` without zeros. The differential of a branch of `arg f` is the imaginary part
of `df / f`. For `f = z` and `g = 1 - z` it is the differential of the Bloch–Wigner dilogarithm of
`z`.

See more: borot-eynard-all-order-asymptotics p.14
Convention: the functions are given on a real normed space, such as the domain of a coordinate of the curve, or on the line of the parameter of a path; only points where both are differentiable and not zero matter. -/
noncomputable def regulatorForm (f g : E → ℂ) (x : E) : E →L[ℝ] ℝ :=
  Real.log ‖f x‖ • Complex.imCLM.comp ((g x)⁻¹ • fderiv ℝ g x) -
    Real.log ‖g x‖ • Complex.imCLM.comp ((f x)⁻¹ • fderiv ℝ f x)

/-- The curve `A(l, m) = 0` of a knot `K` in the 3-sphere, where `A` is the A-polynomial of `K`,
determined up to sign. Coordinate `0` of a point is the eigenvalue `l` of the longitude and
coordinate `1` the eigenvalue `m` of the meridian. -/
def eigenvalueCurve (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set (Fin 2 → ℂ) :=
  {p | ∃ A, Knot.IsAPolynomial K A ∧ aeval p A = 0}

/-- The **variation of the volume** of the complement of a knot `K`: the 1-form
`d Vol = 2 (-log |l| d(arg m) + log |m| d(arg l))` on the curve `A(l, m) = 0` of the A-polynomial of
`K`, where `l` and `m` are the eigenvalues of the holonomies of the longitude and of the meridian.
The form is given by its pull-backs along the maps `p` of real normed spaces to the curve, such as
paths and parametrisations.

See more: gukov-a-polynomial p.39
Convention: only the points of the normed space matter where `p` is differentiable and `l` and `m` are not zero. -/
noncomputable def volumeVariation
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (p : E → eigenvalueCurve K)
    (x : E) : E →L[ℝ] ℝ :=
  2 • regulatorForm (fun y => (p y).1 1) (fun y => (p y).1 0) x

end Published2.RegulatorForm
