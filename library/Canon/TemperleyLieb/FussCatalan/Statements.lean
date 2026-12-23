import Canon.TemperleyLieb.FussCatalan.Trace
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Statement: the generic dimension of the Fuss–Catalan box spaces
-/

open TemperleyLiebB

namespace TemperleyLiebB.FussCatalan

/-- **Generic dimension of the Fuss–Catalan box spaces.** With two colours the places of an edge
read `a b b a a b b a …`. Let `n` be a natural number and let `D` be the finite set of the
Fuss–Catalan diagrams on `n` blocks. Then:
* `D` has `(3 n).choose n / (2 n + 1)` elements;
* the determinant of the Gram matrix of the loop values, with the two loop values indeterminate,
  is a nonzero polynomial;
* at every pair `(a, b)` of complex numbers where that polynomial does not vanish, the quotient
  of the free space on `D` by the radical of the form has dimension
  `(3 n).choose n / (2 n + 1)`.

Convention: the box space is the quotient of the free space by the kernel of the Gram matrix, which is the radical of the symmetric form; the count is stated as a product, and the quotient is that of coordinate vectors indexed by the diagrams.

Catalogue: qt-thm-w-generic-dimension-of-the-fusscatalan-box-spaces
First proved or stated (we believe): Bisch–Jones (1997), Algebras associated to intermediate subfactors. -/
theorem natCard_and_det_gram_ne_zero (n : ℕ) :
    Nat.card (AdmissibleDiagram 2 n) * (2 * n + 1) = (3 * n).choose n ∧
      (gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n).det ≠ 0 ∧
      ∀ a b : ℂ,
        MvPolynomial.eval ![a, b]
            (gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n).det ≠ 0 →
          Module.finrank ℂ ((AdmissibleDiagram 2 n → ℂ) ⧸
              LinearMap.ker (gram ![a, b] n).toLin') * (2 * n + 1) = (3 * n).choose n := sorry

end TemperleyLiebB.FussCatalan
