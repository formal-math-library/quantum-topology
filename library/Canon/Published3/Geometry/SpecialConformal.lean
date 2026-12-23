/-
Special conformal transformations of a Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Special conformal transformations

The special conformal transformation of a Euclidean space with parameter the vector `b` is the
inversion in the unit sphere, followed by the translation by `-b` and by the inversion again.  Its
formula `x ↦ (x - |x|² b) / (1 - 2⟨b, x⟩ + |b|² |x|²)` makes sense at the origin as well, which it
fixes.

## Main definitions

* `Published3.specialConformalDenominator b`: the function `1 - 2⟨b, x⟩ + |b|² |x|²`.
* `Published3.specialConformal b`: the special conformal transformation.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The denominator `1 - 2⟨b, x⟩ + |b|² |x|²` of the special conformal transformation with parameter
`b`.  Near a point `x` the transformation divides lengths by this number.  It vanishes only at the
inverse point of `b`, which the transformation sends to infinity.

Original citation: Di Francesco, Mathieu, Sénéchal, Conformal Field Theory.
See more: Qualls, Lectures on Conformal Field Theory, arXiv:1511.04074, Section 2.3, (2.24) -/
def specialConformalDenominator (b x : E) : ℝ :=
  1 - 2 * inner ℝ b x + ‖b‖ ^ 2 * ‖x‖ ^ 2

/-- The **special conformal transformation** of a Euclidean space with parameter the vector `b`,
`x ↦ (x - |x|² b) / (1 - 2⟨b, x⟩ + |b|² |x|²)`.

Original citation: Di Francesco, Mathieu, Sénéchal, Conformal Field Theory.
See more: Qualls, Lectures on Conformal Field Theory, arXiv:1511.04074, Section 2.3, (2.24)
Convention: at the inverse point of `b`, which goes to infinity, the map has the default value `0`; the parameter enters with the sign of the formula, so `b` is subtracted between the two inversions. -/
noncomputable def specialConformal (b x : E) : E :=
  (specialConformalDenominator b x)⁻¹ • (x - ‖x‖ ^ 2 • b)

end Published3
