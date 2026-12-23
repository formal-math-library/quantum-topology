/-
Torres symmetry of the multivariable Alexander polynomial, with the sign and the parity of the
exponents: statement.
-/
import Canon.Alexander.FoxPolynomial
import Canon.Knot.LinkingNumber
import Mathlib.Data.Int.ModEq

/-!
# Torres symmetry with sign and parity

Inverting the variables of the Alexander polynomial of a link with `μ ≥ 2` components multiplies
it by `(-1) ^ μ` and a monomial, whose exponents are tied modulo `2` to the linking numbers.
-/

open scoped Manifold
open Metric AddMonoidAlgebra

namespace StandardForms.Torres

/-- Torres symmetry of the multivariable Alexander polynomial.  Let `L` be a link with `μ ≥ 2`
numbered, directed components in the 3-sphere.  Its group, at every base point, has a
presentation with one relator fewer than generators; `L` has an Alexander polynomial, defined by
Fox calculus, and any two differ by a unit `± t₁^{a₁} ⋯ t_μ^{a_μ}`.  For every Alexander
polynomial `Δ` there are integers `ν₁, …, ν_μ` such that inverting all the variables gives
`(-1)^μ t₁^{ν₁ - 1} ⋯ t_μ^{ν_μ - 1} Δ`, and such that, if `Δ` is not zero, each `ν i` is
congruent modulo `2` to the sum of the linking numbers of the `i`-th component with the others.
Here `ℤ[t₁^{±1}, …, t_μ^{±1}]` is `AddMonoidAlgebra ℤ (Fin μ → ℤ)`, the monomial with exponents
`s` being `single s 1`.

Catalogue: qt-thm-w-std-torres-symmetry-of-the-multivariable-alexander-p

See more: cimasoni-studying-multivariable-alexander p.8

Convention: links are smooth, with right-handed meridians; Alexander polynomials are greatest common divisors of the first elementary ideal of any finite presentation of the group, those with one relator fewer than generators included. -/
theorem torres_symmetry_sign_parity {μ : ℕ} (hμ : 2 ≤ μ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) :
    (∀ x : L.complement, ∃ (n : ℕ) (r : Fin n → FreeGroup (Fin (n + 1))),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)) ∧
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
      (∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → L.IsFoxAlexanderPolynomial Δ' →
        ∃ a : Fin μ → ℤ, Δ' = single a 1 * Δ ∨ Δ' = -(single a 1 * Δ)) ∧
      ∀ Δ, L.IsFoxAlexanderPolynomial Δ → ∃ ν : Fin μ → ℤ,
        mapDomain (fun s : Fin μ → ℤ => -s) Δ =
            (-1) ^ μ * single (fun i => ν i - 1) 1 * Δ ∧
          (Δ ≠ 0 → ∀ i,
            ν i ≡ ∑ j ∈ Finset.univ.erase i, L.sphereLinkingNumber i j [ZMOD 2]) :=
  sorry

end StandardForms.Torres
