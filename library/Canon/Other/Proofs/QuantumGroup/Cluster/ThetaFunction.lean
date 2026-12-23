import Canon.Other.Proofs.QuantumGroup.Cluster.Scattering
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Quantum theta functions

The theta function of an exponent `m` is a series `z^m P` at the positive chamber. Transported to
a general point close to an exponent `r = m + B n`, it has the coefficient one at `z^r` if `n = 0`
and zero otherwise, as the only broken line with final exponent `r` ending there is straight.

## Main definitions

* `Canon.QuantumSeed.IsThetaSeries`;
* `Canon.QuantumSeed.IsThetaFunction`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

section Series

variable (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The series `a'` with `a z^m = z^m a'`. -/
def seriesTwist (m : ι → ℤ) (a : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  ((qUnit ^ (-2 * seriesPairing B Λ n m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * a n

/-- The series `P` is that of the quantum theta function of `m` on the completed quantum torus: in
every degree `n`, transported by the path ordered product from the positive chamber to a point
close to `r = m + B n`, which is conjugation by the inverse of the factor `a` of negative pairing
at `r`, the series `z^m P` becomes `z^m u` with `u n = 1` for `n = 0` and `u n = 0` otherwise.


-/
def IsThetaSeries (m : ι → ℤ) (P : (ex →₀ ℕ) → RatFunc ℚ) : Prop :=
  ∃ g, IsScatteringSeries B Λ g ∧ ∀ n, ∃ a b c u,
    IsFactorizationAt B Λ (m + seriesExponent B n) g a b c ∧
      seriesMul B Λ (seriesTwist B Λ m a) u = seriesMul B Λ P a ∧ u n = seriesOne n

end Series

variable [DecidableEq ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
  [Algebra k F]

/-- The element `θ` is the quantum theta function of the exponent `m` for the seed `S`, one that
is a polynomial at the chamber of the seed: it is the Laurent polynomial `∑ P n z^m z^(B n)` whose
coefficients form the theta series of `m`. The exponents `m` are the integral tropical points of
the seed.


-/
def IsThetaFunction (S : QuantumSeed v F ex) (m : ι → ℤ) (θ : F) : Prop :=
  ∃ (s : Finset (ex →₀ ℕ)) (P : (ex →₀ ℕ) → ℤ[T;T⁻¹]), (∀ n, n ∉ s → P n = 0) ∧
    IsThetaSeries S.B S.Λ m (fun n => LaurentPolynomial.eval₂ (Int.castRingHom _) qUnit (P n)) ∧
    θ = ∑ n ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) •
      (S.M m * S.M (seriesExponent S.B n))

end Canon.QuantumSeed
