/-
Characters of symmetric groups from the expansion of Schur functions in power sums.
-/
import Canon.SymmetricFunction.PowerSumSpecialization
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Characters of symmetric groups

A cycle type is a finitely supported function `μ : ℕ →₀ ℕ`, `μ m` being the number of parts equal
to `m + 1`.  The value at `μ` of the irreducible character of a Young diagram `A` is `z_μ` times
the coefficient of `p_μ` in the Schur function `s_A`.

## Main definitions

* `SymmetricFunction.cycleTypeCentralizer μ`: the number `z_μ`.
* `SymmetricFunction.symmetricCharacter A μ`: the value `χ_A(C_μ)`.
-/

noncomputable section

namespace SymmetricFunction

open Nat

/-- The number `z_μ = ∏ j ^ m_j m_j !` of a partition with `m_j` parts equal to `j`, the order of
the centraliser of a permutation of cycle type `μ`.

See more: liu-peng-proof-labastida-marino p.6
See more: standard textbooks
Convention: a partition is given by the multiplicities of its parts, `μ m` parts equal to `m + 1`. -/
def cycleTypeCentralizer (μ : ℕ →₀ ℕ) : ℕ :=
  μ.prod fun m e => (m + 1) ^ e * e !

/-- The expansion of the Schur function of `A` in power sums, the variable with index `m` standing
for `p_(m+1)`. -/
def powerSumExpansion (A : YoungDiagram) : MvPolynomial ℕ ℚ :=
  specializePowerSum (fun j => MvPolynomial.X (j - 1)) (schur ℚ A)

/-- The value `χ_A(C_μ)` of the irreducible character of the symmetric group labelled by the Young
diagram `A` on the class of cycle type `μ`, by the formula of Frobenius
`s_A = ∑ χ_A(C_μ) / z_μ p_μ`: it is `z_μ` times the coefficient of `p_μ` in `s_A`.

See more: liu-peng-proof-labastida-marino p.6
See more: standard textbooks
Convention: given by the formula of Frobenius; `μ m` is the number of parts equal to `m + 1`; the value is `0` unless `μ` is a partition of the size of `A`, and the trivial character belongs to one row. -/
def symmetricCharacter (A : YoungDiagram) (μ : ℕ →₀ ℕ) : ℚ :=
  cycleTypeCentralizer μ * (powerSumExpansion A).coeff μ

end SymmetricFunction
