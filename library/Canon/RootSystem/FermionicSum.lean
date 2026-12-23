/-
Fermionic sums of Kirillov and Reshetikhin.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.PNat.Basic

/-!
# Fermionic sums

For a Cartan datum `C`, a family `ν = (ν^{(i)}_k)` of natural numbers and a weight `y`,
`CartanDatum.fermionicSum C ν y` is the sum of Kirillov and Reshetikhin over the families
`N = (N^{(i)}_k)` with `∑ k N^{(i)}_k α_i = ∑ k ν^{(i)}_k ϖ_i - y`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The total degree `∑_k k N^{(i)}_k` at `i` of a family `N` indexed by `i` and `k ≥ 1`. -/
def totalDegree (N : (I × ℕ+) →₀ ℕ) (i : I) : ℤ :=
  N.sum fun p n => if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0

/-- The vacancy number
`P^{(i)}_k = ∑_l ν^{(i)}_l min(k, l) - ∑_{j,l} N^{(j)}_l d_i a_ij min(k / d_j, l / d_i)`, a
rational number (an integer for the data of simple Lie algebras). -/
def vacancy (ν N : (I × ℕ+) →₀ ℕ) (i : I) (k : ℕ+) : ℚ :=
  (ν.sum fun p n => if p.1 = i then (n : ℚ) * min ((k : ℕ) : ℚ) ((p.2 : ℕ) : ℚ) else 0) -
    N.sum fun p n => (n : ℚ) * ((C.d i : ℚ) * (C.cartan i p.1 : ℚ)) *
      min (((k : ℕ) : ℚ) / (C.d p.1 : ℚ)) (((p.2 : ℕ) : ℚ) / (C.d i : ℚ))

/-- The polynomial binomial `(p + 1) (p + 2) ⋯ (p + n) / n!`, which is `1` for `n = 0`. -/
def polyBinomial (p : ℚ) (n : ℕ) : ℚ :=
  (∏ t ∈ Finset.range n, (p + t + 1)) / n.factorial

/-- The fermionic sum `N(ν, y)` of Kirillov and Reshetikhin: the sum over the families
`N = (N^{(i)}_k)` of natural numbers, `i : I`, `k ≥ 1`, almost all zero, with
`∑ k N^{(i)}_k α_i = ∑ k ν^{(i)}_k ϖ_i - y`, of the products
`∏ binom (P^{(i)}_k + N^{(i)}_k, N^{(i)}_k)`, where
`P^{(i)}_k = ∑_l ν^{(i)}_l min(k,l) - ∑_{j,l} N^{(j)}_l d_i a_ij min(k/d_j, l/d_i)` and
`binom (p + n, n) = (p + 1) ⋯ (p + n) / n!`.  It is the coefficient of `e^(y - ∑ k ν^{(i)}_k ϖ_i)`
in the fermionic series `F(ν)`.  No sign condition is put on the vacancy numbers.

See more: hernandez-kirillov-reshetikhin-conjecture p.10
Convention: weights are un-normalised: at y this is the coefficient of e^(y−|ν|) in the source's F(ν), |ν| = ∑ k ν ϖ, as for Q_ν = e^|ν| times the normalised character; binomials are polynomial in p; coordinates are ϖ; off the source's simple types the sum may be fractional, or 0 if infinite. -/
noncomputable def fermionicSum (ν : (I × ℕ+) →₀ ℕ) (y : I → ℤ) : ℚ :=
  ∑ᶠ N ∈ {N : (I × ℕ+) →₀ ℕ | C.toWeight (totalDegree N) = totalDegree ν - y},
    ∏ p ∈ N.support, polyBinomial (C.vacancy ν N p.1 p.2) (N p)

end CartanDatum

end QuantumGroup
