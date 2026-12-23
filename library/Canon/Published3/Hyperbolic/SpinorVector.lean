/-
The null vector of a two-component spinor.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The null vector of a spinor

A two-component spinor is a pair of complex numbers.  Its products with its own complex conjugate
form a Hermitian matrix of determinant zero, and so a null vector of Minkowski space.

## Main definition

* `Published3.HyperboloidModel.spinorVector u w`: the null vector of the spinor `(u, w)`.
-/

namespace Published3.HyperboloidModel

open Complex ComplexConjugate

/-- The **null vector of a spinor**: the spinor `(u, w)` has the vector
`(|u|² + |w|², 2 Re (u conj w), 2 Im (u conj w), |u|² - |w|²)` of Minkowski space `ℝ⁴`, whose first
coordinate is the time.  Spinors that differ by a phase have the same vector.

See more: D. V. Mathews, Spinors and horospheres (2023), Section 2
Original citation: Penrose, Rindler, Spinors and Space-Time, vol. 1.
See more: Mathews, Spinors and horospheres, arXiv:2308.09233, eq. (1.1); Definition 2.1
Convention: a standard treatment divides the vector by `√2`. -/
def spinorVector (u w : ℂ) : Fin 4 → ℝ :=
  ![normSq u + normSq w, 2 * (u * conj w).re, 2 * (u * conj w).im, normSq u - normSq w]

end Published3.HyperboloidModel
