import Canon.RingTheory.MvPolynomial.Elementary.Sanity

noncomputable section

namespace MvPolynomialElementarySanity

open MvPolynomial
open scoped Polynomial

/-- **What the bundled clause refuses.** The plain formula `Y² − φ(X)` on an unbundled
`φ ∈ ℚ[X]` gives `Y²` at `φ = 0` and `Y² − X²` at `φ = X²`, and no `φ` that is non-zero
without multiple roots gives either value through `hyperellipticPolynomial`.
Catalogue: nt-con-hyperelliptic-involution. -/
theorem hyperellipticPolynomial_plain_refused :
    (X 1 ^ 2 - Polynomial.aeval (X 0) (0 : ℚ[X]) : MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 ∧
      (X 1 ^ 2 - Polynomial.aeval (X 0) (Polynomial.X ^ 2 : ℚ[X]) : MvPolynomial (Fin 2) ℚ) =
        X 1 ^ 2 - X 0 ^ 2 ∧
      ∀ φ, hyperellipticPolynomial (F := ℚ) φ ≠ X 1 ^ 2 - Polynomial.aeval (X 0) (0 : ℚ[X]) ∧
        hyperellipticPolynomial (F := ℚ) φ ≠
          X 1 ^ 2 - Polynomial.aeval (X 0) (Polynomial.X ^ 2 : ℚ[X]) := by
  have h0 : (X 1 ^ 2 - Polynomial.aeval (X 0) (0 : ℚ[X]) : MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 := by
    rw [map_zero, sub_zero]
  have h2 : (X 1 ^ 2 - Polynomial.aeval (X 0) (Polynomial.X ^ 2 : ℚ[X]) :
      MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 - X 0 ^ 2 := by
    rw [map_pow, Polynomial.aeval_X]
  refine ⟨h0, h2, fun φ => ?_⟩
  rw [h0, h2]
  exact hyperellipticPolynomial_clause_rat φ

end MvPolynomialElementarySanity
