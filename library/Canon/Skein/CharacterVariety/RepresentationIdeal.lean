import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The relations of the coordinate ring of the representation variety

The polynomial ring on the matrix entries `x (g, i, j)` of a group `G`, the ideal expressing that
`g ↦ (x (g, i, j))` is multiplicative with determinant one, and the quotient by it.
-/

open MvPolynomial Matrix

noncomputable section

universe u v

namespace Skein

variable (R : Type u) [CommRing R] (n : ℕ) (G : Type v) [Group G]

def slRepIdeal : Ideal (MvPolynomial (G × Fin n × Fin n) R) :=
  Ideal.span ({p | ∃ g h i j, p = X (g * h, i, j) - ∑ k, X (g, i, k) * X (h, k, j)} ∪
    {p | ∃ g, p =
      (Matrix.of fun i j => (X (g, i, j) : MvPolynomial (G × Fin n × Fin n) R)).det - 1})

abbrev SLRepRing : Type (max u v) := MvPolynomial (G × Fin n × Fin n) R ⧸ slRepIdeal R n G

end Skein
