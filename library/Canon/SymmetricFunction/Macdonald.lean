/-
Macdonald's symmetric functions and their principal specialisation.
-/
import Canon.SymmetricFunction.Character
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Macdonald functions

The symmetric functions over a field `K` of characteristic zero are the polynomials in
`h₁, h₂, …`.  The scalar product with parameters `q`, `t`, where `t` is not a root of unity, makes
the products of power sums orthogonal, and the Macdonald function of a partition is the one
unitriangular combination of Schur functions that is orthogonal to the Schur functions below it in
the dominance order.

## Main definitions

* `SymmetricFunction.schurPairing q t A B`: the scalar product of two Schur functions.
* `SymmetricFunction.IsMacdonaldFunction q t μ P`: `P` is `P_μ(q, t)`.
* `SymmetricFunction.principalSpecialization t a`: the specialisation at `1, t, …, t^(N-1)` with
  `a` in place of `t^N`.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial

variable {K : Type*} [Field K]

/-- The diagram `ν` is at most `μ` in the dominance order: they have the same size and the sums
of the first rows of `ν` are at most those of `μ`. -/
def DominanceLE (ν μ : YoungDiagram) : Prop :=
  ν.cells.card = μ.cells.card ∧
    ∀ k, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i

/-- The scalar product `⟨s_A, s_B⟩_(q,t)` of two Schur functions, in the product for which
`⟨p_α, p_β⟩ = δ_(α,β) z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`
(`FurtherNotions.schurPairing_eq_of_orthogonal_powerSum`): with `s_A = ∑ a_α p_α` and
`s_B = ∑ b_α p_α` it is `∑ a_α b_α z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`.

See more: standard textbooks
Convention: Macdonald's scalar product, given on Schur functions through their expansions in power sums, in characteristic zero; t is not to be a root of unity, and if it is, the weights with a zero denominator are read as 0, outside the standard domain. -/
def schurPairing [CharZero K] (q t : K) (A B : YoungDiagram) : K :=
  ∑ α ∈ (powerSumExpansion A).support,
    (((powerSumExpansion A).coeff α * (powerSumExpansion B).coeff α * cycleTypeCentralizer α :
        ℚ) : K) *
      α.prod fun m e => ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e

/-- The coefficients `c` of a combination of Schur functions are unitriangular at `μ` and
orthogonal below it: `c_μ = 1`, they live on the diagrams at most `μ` in the dominance order, and
the combination is orthogonal to `s_ν` for every `ν` strictly below `μ`. -/
def IsOrthogonalTriangular [CharZero K] (q t : K) (μ : YoungDiagram) (c : YoungDiagram →₀ K) :
    Prop :=
  c μ = 1 ∧ (∀ ν ∈ c.support, DominanceLE ν μ) ∧
    ∀ ν, DominanceLE ν μ → ν ≠ μ → c.sum (fun A a => a * schurPairing q t A ν) = 0

/-- The symmetric function `P` is the Macdonald function `P_μ(q, t)`: the field has characteristic
zero, `t` is not a root of unity, and `P` is the combination `∑ c_ν s_ν` of Schur functions given
by the one system of coefficients with `c_μ = 1`, all `ν` at most `μ` in the dominance order and
orthogonality to `s_ν` for every `ν` strictly below `μ` in the product
`⟨p_α, p_β⟩ = δ_(α,β) z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`.  For independent `q` and `t` these are
the functions of Macdonald's definition: they are orthogonal to each other and unitriangular in the
monomial functions (`SymmetricFunction.forall_isMacdonaldFunction_iff`).

See more: morton-samuelson-homflypt-skein-algebra p.32
See more: standard textbooks
Convention: triangularity against Schur functions, which is the same as against monomial functions; the functions are polynomials in h₁, h₂, …; where the conditions fail to have one solution, as at q = 1, or outside characteristic zero, no P is a Macdonald function. -/
def IsMacdonaldFunction (q t : K) (μ : YoungDiagram) (P : MvPolynomial ℕ K) : Prop :=
  ∃ _ : CharZero K, (∀ k : ℕ, t ^ (k + 1) ≠ 1) ∧
    ∃ c, IsOrthogonalTriangular q t μ c ∧ P = c.sum (fun ν a => a • schur K ν) ∧
      ∀ c', IsOrthogonalTriangular q t μ c' → c' = c

/-- The principal specialisation of the symmetric functions at `1, t, …, t^(N-1)`, with `a` in
place of `t^N`, for `t` not a root of unity: the homomorphism with
`h_k ↦ ∏_(i < k) (1 - a t^i) / (1 - t^(i+1))`, so that `p_k ↦ (1 - a^k) / (1 - t^k)`.  For
independent parameters `q` and `t` it is the source's evaluation map: the one linear map with the
source's values at the Macdonald functions (`SymmetricFunction.eq_principalSpecialization_iff`).

See more: morton-samuelson-homflypt-skein-algebra p.33
Convention: a lies in any commutative algebra over K, so that it may be a variable; for a root of unity t, outside the source's generic parameters, a factor with a zero denominator is read as 0. -/
def principalSpecialization {R : Type*} [CommRing R] [Algebra K R] (t : K) (a : R) :
    MvPolynomial ℕ K →ₐ[K] R :=
  aeval fun m => ∏ i ∈ Finset.range (m + 1),
    (1 - a * algebraMap K R (t ^ i)) * algebraMap K R (1 - t ^ (i + 1))⁻¹

end SymmetricFunction

end
