/-
Graded factorizations that are Koszul factorizations.
-/
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.MatrixFactorization.Basic

/-!
# Graded factorizations that are Koszul factorizations

## Main definitions

* `Published2.Koszul.IsKoszul M a b`: the graded factorization `M` is isomorphic to the Koszul
  factorization of the sequences `a` and `b`.
-/

namespace Published2.Koszul

open MatrixFactorization

/-- A graded factorization `M` *is the Koszul factorization `{a, b}`* of two sequences if it is
isomorphic to it, the degrees aside: some linear isomorphism takes `M⁰` and `M¹` onto the two
modules of `{a, b}` and the differential to the differential of `{a, b}`. For one pair the
differential is `(v₀, v₁) ↦ (b v₁, a v₀)` in suitable bases.

See more: khovanov-rozansky-matrix-factorizations-i p.14 -/
def IsKoszul {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (M : GradedFactorization ι n w wt) {m : ℕ} (a b : Fin m → MvPolynomial ι ℚ) : Prop :=
  ∃ e : M.carrier ≃ₗ[MvPolynomial ι ℚ]
      (Duplex.koszulFactorization m a b).X₀ × (Duplex.koszulFactorization m a b).X₁,
    (∀ g, (M.parity g = 0 → (e (M.basis g)).2 = 0) ∧ (M.parity g = 1 → (e (M.basis g)).1 = 0)) ∧
      ∀ x, e (M.d x) = ((Duplex.koszulFactorization m a b).d₁ (e x).2,
        (Duplex.koszulFactorization m a b).d₀ (e x).1)

end Published2.Koszul
