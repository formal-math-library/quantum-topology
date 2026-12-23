import Canon.TorusLinkHomology.Variables
import Canon.Soergel.Rouquier
import Canon.Soergel.Hochschild
import Canon.Braid.Positive
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The Hochschild degree zero homology of the full twist

Statement of Theorem 1.9 of Elias and Hogancamp, *On the computation of torus link homology*: the
part in Hochschild degree zero of the triply graded homology of the full twist on `n` strands,
whose closure is the `(n, n)` torus link, has the Poincaré series
`∑_σ t ^ (a σ + b σ) * q ^ (c σ)`.

The sum runs over all functions `σ : {1, …, n} → ℕ`, here `σ : Fin n → ℕ`. The exponent of `q` is
`c σ = ∑ i, σ i`, so the coefficient of `q ^ d` is a sum over the finite set
`Finset.Nat.antidiagonalTuple n d` of all `σ` with `c σ = d`.
-/

namespace EliasHogancamp

/-- **Elias–Hogancamp, Theorem 1.9.** Let `w` be a braid word on `n` strands that represents the
full twist `Δ_n²`, and take its Rouquier complex over `ℚ[x_1, …, x_n]` in the normalisation of
Elias and Hogancamp. In Hochschild degree zero, every trigraded part of its triply graded homology
is finite-dimensional over `ℚ`, and the dimension of the part of internal degree `i` and
homological degree `k` is the coefficient of `Q ^ i * T ^ k` in the series
`∑_σ t ^ (a σ + b σ) * q ^ (c σ)` over all functions `σ : {1, …, n} → ℕ`, written in the variables
`q = Q²` and `t = T²Q⁻²`. Here `a σ = ∑_{m ≥ 0} C(|σ⁻¹(m)|, 2)`, `b σ` counts the pairs `l < l'`
with `σ l' = σ l + 1`, and `c σ = ∑ l, σ l`; the series is the power series in `q` whose
coefficient of `q ^ d` is the sum of `t ^ (a σ + b σ)` over the `σ` with `c σ = d`, and `t` is the
variable `X 1`.

Catalogue: qt-thm-closed-formula-for-hochschild-degree-zero-homology-of-n-n-torus-links
Convention: the Poincaré series is compared coefficient by coefficient, `qatCoeff f i 0 k` being the coefficient of `Q ^ i * T ^ k` in `f(Q², T²Q⁻²)`; the complex of the full twist is that of any word representing it.
First proved or stated (we believe): Elias, Hogancamp (2016), On the computation of torus link homology. -/
theorem finrank_HHH_zero_fullTwist (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) (i k : ℤ) :
    Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ n w) i 0 k) ∧
      (Module.finrank ℚ (Soergel.HHH (Soergel.rouquierEH ℚ n w) i 0 k) : ℤ) =
        qatCoeff
          (PowerSeries.mk fun d => ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
            MvPolynomial.X 1 ^
              ((∑ᶠ m : ℕ, (Finset.univ.filter fun l => σ l = m).card.choose 2) +
                (Finset.univ.filter fun p : Fin n × Fin n =>
                  p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card))
          i 0 k :=
  sorry

end EliasHogancamp
