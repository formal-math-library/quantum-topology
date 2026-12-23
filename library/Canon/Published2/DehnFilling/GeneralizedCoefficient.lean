/-
The primitive Dehn surgery coefficients as generalized ones.
-/
import Canon.Published2.DehnFilling.Coefficient
import Mathlib.Data.Real.Basic

/-!
# Primitive coefficients as generalized coefficients

A generalized Dehn surgery on an end of a hyperbolic 3-manifold has as its coefficient a pair of
real numbers or the symbol `∞`, a point of the sphere `ℝ² ∪ {∞}`. The ordinary Dehn fillings have
the coefficients whose entries are coprime integers.

## Main definition

* `Published2.DehnFilling.toGeneralized`: the inclusion of the primitive coefficients in the
  generalized ones.
-/

namespace Published2.DehnFilling

/-- The inclusion of the primitive Dehn surgery coefficients in the **generalized Dehn surgery
coefficients**, the points of the sphere `ℝ² ∪ {∞}`: a pair `(α, β)` of coprime integers is taken as
a pair of real numbers, and `∞` goes to `∞`.

See more: thurston-gt3m-notes p.114 ; thurston-gt3m-notes p.68 -/
def toGeneralized (d : primitiveCoefficients) : OnePoint (ℝ × ℝ) :=
  OnePoint.map (fun p : ℤ × ℤ => ((p.1 : ℝ), (p.2 : ℝ))) d

end Published2.DehnFilling
