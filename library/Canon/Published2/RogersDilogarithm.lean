/-
The Rogers dilogarithm of real cross-ratios, as a cochain on plane vectors.
-/
import Canon.StateIntegral.Dilogarithm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Rogers dilogarithm of real cross-ratios

On the interval from `0` to `1` the Rogers dilogarithm is `Li₂ x + log x log (1 - x) / 2`, up to a
constant. With the constant that makes it odd about `1 / 2` it extends to all real numbers but `0`
and `1` in such a way that it changes sign whenever two of four points with the given cross-ratio
are exchanged. So it gives an alternating function of four points of the real projective line, the
cochain by which Dupont computes the Cheeger-Chern-Simons class of flat `PSL(2, ℝ)`-bundles.

## Main definitions

* `Published2.RogersDilogarithm.real x`: the value at a number `x` between `0` and `1`.
* `Published2.RogersDilogarithm.ofRatio x`: the value at a real cross-ratio `x`.
* `Published2.RogersDilogarithm.cochain v`: the value at four vectors of the plane.
-/

noncomputable section

open scoped Real

namespace Published2.RogersDilogarithm

/-- The **Rogers dilogarithm** `L(x) = Li₂ x + log x log (1 - x) / 2 - π ^ 2 / 6` of a number `x`
between `0` and `1`. It tends to `0` at `1`.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.17
Convention: the function is meant for `0 < x < 1`, where it is real. -/
def real (x : ℝ) : ℝ :=
  (Complex.rogersDilogAt x (Complex.log x)).re

/-- The **Rogers dilogarithm of a real cross-ratio** `x`, any real number but `0` and `1`: on the
interval from `0` to `1` it is `L(x) + π ^ 2 / 12`, and it is extended to the numbers above `1` by
the rule that it changes sign from `x` to `1 / x`, and to the negative numbers by the rule that it
changes sign from `x` to `x / (x - 1)`.

See more: neumann-extended-bloch-group p.38
Convention: the function of Dupont to which the page refers, up to a constant on each of the three intervals, chosen here such that exchanging two points of the cross-ratio changes the sign; the value at `0` and `1` is set to `0`. -/
def ofRatio (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then real x + π ^ 2 / 12
  else if 1 < x then -(real x⁻¹ + π ^ 2 / 12)
  else if x < 0 then -(real (x / (x - 1)) + π ^ 2 / 12)
  else 0

/-- The **Rogers dilogarithm cochain** on the vectors of the plane: the Rogers dilogarithm of the
cross-ratio `[v₀ : v₁ : v₂ : v₃] = det (v₂, v₁) det (v₃, v₀) / (det (v₂, v₀) det (v₃, v₁))` of the
lines spanned by four vectors. It is `0` when two of the four vectors are linearly dependent.

See more: neumann-extended-bloch-group p.38
Convention: the cross-ratio is that of page 7 of the source; the value on degenerate quadruples is `0`. -/
def cochain (v : Fin 4 → Fin 2 → ℝ) : ℝ :=
  ofRatio ((Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 3, v 0]).det /
    ((Matrix.of ![v 2, v 0]).det * (Matrix.of ![v 3, v 1]).det))

end Published2.RogersDilogarithm
