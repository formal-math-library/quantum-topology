/-
The couplings of the fermionic formula and the Q-system of a generalised Cartan matrix.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The fermionic formula and the Q-system

The characters of tensor products of Kirillov–Reshetikhin modules are given by fermionic formulas.
The vacancy numbers in them contain a quadratic form on the levels `(i, k)`, where `i` is a node and
`k ≥ 1`.  The formulas follow from the Q-system, a recursion for the characters of the
Kirillov–Reshetikhin modules themselves.

## Main definitions

* `Published2.Fermionic.coupling A`: the matrix of the quadratic form on the levels.
* `Published2.Fermionic.neighborTerm A Q i k`: the last term of the Q-system.
* `Published2.Fermionic.IsConvergentSolution A Q`: `Q` solves the normalised Q-system and converges.
-/

namespace Published2.Fermionic

variable {I : Type*} [DecidableEq I]

/-- The **coupling of two levels** `(i, k)` and `(j, l)` in the fermionic formula of a generalised
Cartan matrix `A`: the coefficient of `N_l^(j)` in the vacancy number `P_k^(i)`. It is
`-2 min (k, l)` for `i = j` and `min (-A_ji k, -A_ij l)` for `i ≠ j`.

See more: hernandez-kirillov-reshetikhin-conjecture p.10
Convention: with symmetrizers `r_i` this is `-r_i A_ij min (k / r_j, l / r_i)`, the form of the source; the formula here does not need them. -/
def coupling (A : Matrix I I ℤ) : Matrix (I × ℕ) (I × ℕ) ℤ :=
  Matrix.of fun p q => if p.1 = q.1 then -2 * min (p.2 : ℤ) q.2 else
    min (-A q.1 p.1 * p.2) (-A p.1 q.1 * q.2)

variable [Fintype I]

/-- The **last term of the Q-system** at the level `(i, k)`, for a family `Q` with the members
`Q_l^(j)`: the product over the neighbours `j` of `i` of `-A_ij` factors `Q_l^(j)`, whose indices
`l` have the sum `-A_ji k` and differ by at most one. For the characters of Kirillov–Reshetikhin
modules it is the character of the module `R_k^(i)`.

See more: hernandez-kirillov-reshetikhin-conjecture p.10
Convention: one formula for all the cases of the source: the indices are `⌊(-A_ji k + s) / -A_ij⌋` for `0 ≤ s < -A_ij`. -/
def neighborTerm {M : Type*} [CommMonoid M] (A : Matrix I I ℤ) (Q : I → ℕ → M) (i : I) (k : ℕ) :
    M :=
  ∏ j ∈ Finset.univ.erase i, ∏ s ∈ Finset.range (-A i j).toNat,
    Q j (((-A j i).toNat * k + s) / (-A i j).toNat)

/-- The family `Q` of polynomials in the variables `y_i` is a **convergent solution of the
normalised Q-system** of the generalised Cartan matrix `A`: `Q_0^(i) = 1`, all constant terms are
`1`, `(Q_k^(i))² = Q_{k+1}^(i) Q_{k-1}^(i) + y_i^k R_k^(i)` for `k ≥ 1`, where `R_k^(i)` is the
product `neighborTerm A Q i k`, and for `k → ∞` the polynomials `Q_k^(i)` converge as formal power
series.

With `y_i = exp (-α_i)` this holds for the normalised characters of the Kirillov–Reshetikhin
modules.

See more: hernandez-kirillov-reshetikhin-conjecture p.11 ; nakajima-t-analogs-q p.4
Convention: the Q-system of the source, divided by the highest term `exp (2 k Λ_i)`; the coefficients are in any commutative ring; a sequence of series converges when each coefficient is eventually constant. -/
structure IsConvergentSolution {R : Type*} [CommRing R] (A : Matrix I I ℤ)
    (Q : I → ℕ → MvPolynomial I R) : Prop where
  /-- The first member is one. -/
  zero (i : I) : Q i 0 = 1
  /-- The polynomials are normalised. -/
  constantCoeff (i : I) (k : ℕ) : (Q i k).constantCoeff = 1
  /-- The recursion. -/
  sq (i : I) (k : ℕ) : Q i (k + 1) ^ 2 =
    Q i (k + 2) * Q i k + MvPolynomial.X i ^ (k + 1) * neighborTerm A Q i (k + 1)
  /-- The polynomials have a limit as power series. -/
  limit (i : I) (m : I →₀ ℕ) : ∃ c, ∀ᶠ k in Filter.atTop, (Q i k).coeff m = c

end Published2.Fermionic
