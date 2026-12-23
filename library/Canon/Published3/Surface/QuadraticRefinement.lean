import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Quadratic refinements with prescribed values

A quadratic form on the homology of a surface modulo two that refines the intersection form is
determined by its values on a symplectic basis, and these may be prescribed.

## Main definition

* `Published3.quadraticRefinement ω e f s t`: the quadratic form with the values `s` and `t` on the
  symplectic basis `e`, `f`.
-/

namespace Published3

variable {ι H : Type*} [Fintype ι] [AddCommGroup H]

/-- The **quadratic form** associated to the mod two intersection form `ω` that takes prescribed
values `s i` at `e i` and `t i` at `f i`, for the members of a symplectic basis `e`, `f`. The
element with the coordinates `x_i` and `y_i` has the value `∑ i, (x_i y_i + x_i s_i + y_i t_i)`.
This is the only function `q` with these values and `q (x + y) = q x + q y + ω x y`, and every
function `q` with this property arises in this way.

See more: hain-looijenga-mapping-class-groups p.23
Original citation: Johnson, Spin structures and quadratic forms on surfaces.
See more: standard notion (Cimasoni, Reshetikhin, Dimers on surface graphs and spin structures. I,
arXiv:math-ph/0608070, Section 4.1 (after Johnson, 1980); Michel and Weber, Michel Kervaire work on
knots in higher dimensions, arXiv:1409.0704)
Convention: `H` is the homology modulo two, or the integral one, on which `q` depends only on the class modulo two; `ω (e i) (f i) = 1`, so that `x_i = ω x (f i)` and `y_i = ω (e i) x`; the formula makes sense for all families `e` and `f`. -/
def quadraticRefinement (ω : LinearMap.BilinMap ℤ H (ZMod 2)) (e f : ι → H) (s t : ι → ZMod 2)
    (x : H) : ZMod 2 :=
  ∑ i, (ω x (f i) * ω (e i) x + ω x (f i) * s i + ω (e i) x * t i)

end Published3
