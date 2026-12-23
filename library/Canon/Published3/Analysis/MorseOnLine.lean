/-
Real functions of one variable with non-degenerate critical points only.
-/
import Canon.Manifold.GenericMorsePath

/-!
# Morse functions of one variable

A function of one real variable is a Morse function when its second derivative is not zero at any
zero of the first.

## Main definitions

* `Published3.HasNondegenerateCriticalPoints f`: all critical points of `f : ℝ → ℝ` are
  non-degenerate.
-/

open scoped Manifold

namespace Published3

/-- All critical points of the real function `f` of one variable are **non-degenerate**.  A smooth
function with this property is a Morse function on the line; it has the property exactly when
`f'' x ≠ 0` at every zero `x` of `f'`.

Original citation: Milnor, Morse Theory.
See more: jtz-naturality-mapping-class p.26 ; Benedetti, Lectures on Differential Topology,
arXiv:1907.10297, Definition 5.33; Ranicki, Algebraic and Geometric Surgery, Definition 2.13; Freed,
Bordism: old and new, (23.1) -/
def HasNondegenerateCriticalPoints (f : ℝ → ℝ) : Prop :=
  Manifold.AllCriticalPointsNondegenerate 𝓘(ℝ, ℝ) f

end Published3
