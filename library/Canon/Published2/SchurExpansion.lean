import Canon.SymmetricFunction.Character

/-!
# Schur functions in power sums

The Schur function of a Young diagram is a combination, with rational coefficients, of the products
of power sums. The coefficients are the values of the irreducible characters of the symmetric
groups, divided by the orders of the centralisers.

## Main definitions

* `Published2.SchurExpansion.powerSumCoeff A μ`: the coefficient of `p_μ` in `s_A`.
-/

noncomputable section

namespace Published2.SchurExpansion

/-- The coefficient `χ_A(C_μ) / z_μ` of the product `p_μ` of power sums in the Schur function `s_A`
of the Young diagram `A`, where `χ_A(C_μ)` is the value of the character of `A` on the permutations
of cycle type `μ` and `z_μ` the order of the centraliser of such a permutation.

See more: liu-peng-proof-labastida-marino p.6
Convention: `μ m` is the number of parts equal to `m + 1`; the coefficient is `0` unless `μ` is a partition of the number of boxes of `A`. -/
def powerSumCoeff (A : YoungDiagram) (μ : ℕ →₀ ℕ) : ℚ :=
  SymmetricFunction.symmetricCharacter A μ / SymmetricFunction.cycleTypeCentralizer μ

end Published2.SchurExpansion
