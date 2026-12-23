import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The graded Euler characteristic and the Khovanov polynomial

Over a field the dimensions of the groups `H^{i,j}` are gathered in two generating functions: the
Khovanov polynomial in `t` and `q`, and its specialisation at `t = -1`, the graded Euler
characteristic.
-/

noncomputable section

namespace Canon.LinkHomology

open LaurentPolynomial

variable (k : Type*) [Field k] (D : LinkDiagram)

/-- The graded Euler characteristic of the Khovanov homology of a diagram over a field: the sum
over all bidegrees of `(-1)^i · dim H^{i,j} · q^j`, a Laurent polynomial in `q = T 1`.


-/
def khovanovEulerChar : ℤ[T;T⁻¹] :=
  ∑ᶠ ij : ℤ × ℤ,
    C ((ij.1.negOnePow : ℤ) * Module.finrank k (khovanovHomology k D ij.1 ij.2)) * T ij.2

/-- The Khovanov polynomial `Kh(t, q)` of a diagram over a field: the sum over all bidegrees of
`dim H^{i,j} · t^i q^j`.


-/
def khovanovPolynomial : LaurentPolynomial ℤ[T;T⁻¹] :=
  ∑ᶠ ij : ℤ × ℤ,
    C (C (Module.finrank k (khovanovHomology k D ij.1 ij.2) : ℤ) * T ij.2) * T ij.1

end Canon.LinkHomology
