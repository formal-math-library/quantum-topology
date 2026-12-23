import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Regular homotopy of framed closed curves

A regular homotopy of closed curves is a homotopy through immersed curves. If the curves carry
fields that are nowhere tangent to them, the fields are deformed too and stay nowhere tangent.

## Main definitions

* `Published3.FramedCurve.IsRegularHomotopy Γ W`: the smooth family of curves `Γ s` with the fields
  `W s` is a regular homotopy of framed curves.
* `Published3.FramedCurve.IsRegularlyHomotopic c w c' w'`: such a homotopy leads from the curve `c`
  with the field `w` to the curve `c'` with the field `w'`.
-/

open scoped ContDiff

namespace Published3.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The smooth family `Γ`, `W` is a **regular homotopy of framed closed curves** in `E`: each `Γ s`
is a closed curve of period `2π`, each `W s` is a field of period `2π` along it, and the velocity of
the curve and the vector of the field are linearly independent at every time. So all curves are
immersed, and the fields are nowhere tangent to them.

See more: standard notion (S. Smale, Regular curves on Riemannian manifolds, 1958: regular homotopy)
Convention: the curves and fields depend smoothly on both parameters, and each curve carries a field that is nowhere tangent to it, which in `ℝ³` is a framing; Smale's curves are once differentiable and carry none. -/
structure IsRegularHomotopy (Γ W : ℝ → ℝ → E) : Prop where
  /-- The curves depend smoothly on the parameters. -/
  contDiff_curve : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2
  /-- The fields depend smoothly on the parameters. -/
  contDiff_field : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2
  /-- The curves are closed. -/
  periodic_curve : ∀ s, Function.Periodic (Γ s) (2 * Real.pi)
  /-- The fields are periodic. -/
  periodic_field : ∀ s, Function.Periodic (W s) (2 * Real.pi)
  /-- The curves are immersed, and the fields are nowhere tangent to them. -/
  linearIndependent : ∀ s t, LinearIndependent ℝ ![deriv (Γ s) t, W s t]

/-- The closed curve `c` with the field `w` and the closed curve `c'` with the field `w'` are
**regularly homotopic as framed curves**: some regular homotopy of framed curves is `c`, `w` at the
parameter `0` and `c'`, `w'` at the parameter `1`.

See more: standard notion (S. Smale, Regular curves on Riemannian manifolds, 1958: regular homotopy)
Convention: the parametrisations are respected; as in `IsRegularHomotopy`, the homotopies are smooth and carry the fields along. -/
def IsRegularlyHomotopic (c w c' w' : ℝ → E) : Prop :=
  ∃ Γ W : ℝ → ℝ → E, IsRegularHomotopy Γ W ∧ (Γ 0 = c ∧ W 0 = w) ∧ Γ 1 = c' ∧ W 1 = w'

end Published3.FramedCurve
