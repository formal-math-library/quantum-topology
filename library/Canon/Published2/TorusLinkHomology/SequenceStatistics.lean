/-
The exponents in the Poincaré series of the torus link with n strands and one full twist.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
# Statistics of sequences of natural numbers

In the formula of Elias and Hogancamp for the part of Hochschild degree zero of the homology of the
`(n, n)` torus link, a function `σ : {1, …, n} → ℕ` contributes the monomial
`t ^ (a(σ) + b(σ)) q ^ c(σ)`, where `c(σ)` is the sum of the values.  Read backwards, `a + b` is the
statistic `dinv` of Haglund.

## Main definitions

* `Published2.TorusLinkHomology.equalPairs σ`: the number `a(σ)` of pairs of places with equal
  values.
* `Published2.TorusLinkHomology.successorPairs σ`: the number `b(σ)` of pairs of places at the later
  of which the value is greater by one.
-/

open Finset

namespace Published2.TorusLinkHomology

/-- The number `a(σ)` of a function `σ : {1, …, n} → ℕ`: the sum of the binomial coefficients
`|σ⁻¹(k)|` over `2`, where `k` runs through the values of `σ`.  It is the number of two-element sets
of places at which `σ` takes equal values.

See more: elias-hogancamp-torus-link-homology p.10 -/
def equalPairs {n : ℕ} (σ : Fin n → ℕ) : ℕ :=
  ∑ k ∈ univ.image σ, (#{i | σ i = k}).choose 2

/-- The number `b(σ)` of a function `σ : {1, …, n} → ℕ`: the number of pairs `i < j` with
`σ(j) = σ(i) + 1`.

See more: elias-hogancamp-torus-link-homology p.10 -/
def successorPairs {n : ℕ} (σ : Fin n → ℕ) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ σ p.2 = σ p.1 + 1}

end Published2.TorusLinkHomology
