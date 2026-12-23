import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Canon.LinearAlgebra.RootSystem.Parabolic
import Canon.RepresentationTheory.Modular.Weyl.Basic

noncomputable section

open LaurentPolynomial

namespace RootPairing.Base

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The shifted Weyl alternant `Σ_{w ∈ W} ε(w) e^{w·λ} = e^{-ρ} a_{λ+ρ}` in `ℤ[q^{±1/2}][M]`,
`ε(w) = (-1)^{ℓ(w)}`: the Weyl character `χ_λ` (the image of `C'_λ`) times `e^{-ρ} a_ρ`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.10), p. 215.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
def weylAlternant (l : M) : AddMonoidAlgebra ℤ[T;T⁻¹] M :=
  ∑ᶠ w : P.weylGroup,
    AddMonoidAlgebra.single (b.weylDot w l) ((-1) ^ (b.inversionSet w).ncard)

open scoped Classical in
/-- The Hall–Littlewood alternant `e^{-ρ} a_ρ P_μ(t) = Σ_{w ∈ W^μ} ε(w) e^{w·μ} Π_{α > 0}
(1 − c_α e^{-wα})`, `c_α = t` if `⟨μ, α^∨⟩ ≠ 0`, `c_α = 1` otherwise, where
`W^μ = {w | wα > 0 for all α > 0 with ⟨μ, α^∨⟩ = 0}`; for `t = q⁻¹` and `μ` dominant it is the
Satake image of `q^{-ℓ(p_μ)/2} K_μ` times `e^{-ρ} a_ρ`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.10), p. 215.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
def hallLittlewoodAlternant (t : ℤ[T;T⁻¹]) (μ : M) : AddMonoidAlgebra ℤ[T;T⁻¹] M :=
  ∑ᶠ w : P.weylGroup,
    if ∀ i, b.IsPos i → P.coroot' i μ = 0 → b.IsPos (P.weylGroupToPerm w i) then
      AddMonoidAlgebra.single (b.weylDot w μ) ((-1) ^ (b.inversionSet w).ncard) *
        ∏ i ∈ Finset.univ.filter b.IsPos,
          (1 - AddMonoidAlgebra.single (-P.root (P.weylGroupToPerm w i))
            (if P.coroot' i μ = 0 then 1 else t))
    else 0

open scoped Classical in
/-- The pairing `⟨x, 2ρ^∨⟩ = Σ_{α > 0} ⟨x, α^∨⟩`; `ℓ(p_λ) = ⟨λ, 2ρ^∨⟩` for `λ` dominant, and
`⟨κ, 2ρ^∨⟩ = 2 ht(κ)` on the root lattice.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.10), p. 215.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
def twoRhoCheckPairing (x : M) : ℤ :=
  ∑ i ∈ Finset.univ.filter b.IsPos, P.coroot' i x

/-- `d` is the family of Lusztig's q-analogues for `λ`: it is supported on dominant `μ ≤ λ`, and
(6.10) holds in the Satake image,
`Σ_w ε(w) e^{w·λ} = Σ_μ q^{-⟨λ − μ, ρ^∨⟩} d(μ) · e^{-ρ} a_ρ P_μ(q⁻¹)` (`q^{1/2} = T 1`).
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.10), p. 215.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
def IsQAnalogExpansion (l : M) (d : M →₀ ℤ[T;T⁻¹]) : Prop :=
  (∀ μ ∈ d.support, (∀ i ∈ b.support, 0 ≤ P.coroot' i μ) ∧
      l - μ ∈ AddSubmonoid.closure (P.root '' b.support)) ∧
    b.weylAlternant l = d.sum fun μ c =>
      (T (-b.twoRhoCheckPairing (l - μ)) * c) • b.hallLittlewoodAlternant (T (-2)) μ

open scoped Classical in
/-- Lusztig's q-analogue of weight multiplicity `d_μ(L_λ; q) ∈ ℤ[q, q⁻¹]` (`q = T 2`): the
coefficient of `μ` in the expansion (6.10) of `C'_λ`, for `λ` dominant; `0` if `λ` is not dominant
or there is no expansion.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§6, (6.10), p. 215.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
def qAnalogWeightMultiplicity (l μ : M) : ℤ[T;T⁻¹] :=
  if h : (∀ i ∈ b.support, 0 ≤ P.coroot' i l) ∧ ∃ d, b.IsQAnalogExpansion l d then
    h.2.choose μ
  else 0

open scoped Classical in
/-- Lusztig's stable function `P(κ) = q^{-⟨κ, ρ^∨⟩} d_{μ+τ}(L_{λ+τ}; q)` for `λ − μ = κ` and
`⟨τ, α_s^∨⟩ ≫ 0` for every simple root `α_s`: the value of `q^{-⟨κ, ρ^∨⟩} d_τ(L_{κ+τ}; q)` for all
`τ` with `⟨τ, α_s^∨⟩ ≥ n` for some `n`; `0` if there is no such eventual value.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§9, (9.1), p. 225.
Catalogue: rt-def-stable-function-p-nonnegative-elements-root-lattice. -/
def stableQAnalogWeightMultiplicity (κ : M) : ℤ[T;T⁻¹] :=
  if h : ∃ p : ℤ[T;T⁻¹], ∃ n : ℤ, ∀ τ : M, (∀ i ∈ b.support, n ≤ P.coroot' i τ) →
      T (-b.twoRhoCheckPairing κ) * b.qAnalogWeightMultiplicity (κ + τ) τ = p then
    h.choose
  else 0

end RootPairing.Base
