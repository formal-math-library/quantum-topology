import Canon.RingTheory.Almost.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

universe u v w

open CategoryTheory DirectSum ZeroAtInfty
open scoped NNReal

namespace IsLocalRing

variable (O : Type u) [CommRing O] [IsLocalRing O]

/-- The category of almost `O`-modules (`Oᵃ`-modules): `O`-modules with the maps whose kernel and
cokernel are killed by the maximal ideal `𝔪` inverted, i.e. the category of `O`-modules
localized at the almost zero modules (those with `𝔪M = 0`).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.1.
See more: Scholze, *Perfectoid spaces*, Definition 4.3.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 13, prose.
Catalogue: nt-def-category-of-almost-o-k-modules-faltings-almost-mathematics. -/
abbrev AlmostModuleCat : Type _ :=
  Ideal.AlmostModuleCat.{u, v} (maximalIdeal O)

/-- The localization functor `M ↦ Mᵃ` from `O`-modules to almost `O`-modules.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.1.
See more: Scholze, *Perfectoid spaces*, Definition 4.3.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 13, prose.
Catalogue: nt-def-category-of-almost-o-k-modules-faltings-almost-mathematics. -/
def almostification : ModuleCat.{v} O ⥤ AlmostModuleCat.{u, v} O :=
  Ideal.almostificationModule.{u, v} _

end IsLocalRing

namespace Module

variable {O : Type u} [CommRing O]

/-- `M ≈_ε N` with `a = π^ε`: there are maps `f : M → N` and `g : N → M` with `f ∘ g` and `g ∘ f`
both multiplication by `a`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.2.
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
def IsAlmostIsoBy (a : O) (M : Type v) [AddCommGroup M] [Module O M]
    (N : Type w) [AddCommGroup N] [Module O N] : Prop :=
  ∃ (f : M →ₗ[O] N) (g : N →ₗ[O] M), f ∘ₗ g = a • LinearMap.id ∧ g ∘ₗ f = a • LinearMap.id

variable [IsLocalRing O]

/-- `M ≈ N`: `M ≈_ε N` for every `ε > 0`, i.e. `M` and `N` are `a`-isomorphic for every `a ∈ 𝔪`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.2.
Catalogue: nt-def-almost-isomorphism-relation-m-n-and-m-n. -/
def IsAlmostIso (M : Type v) [AddCommGroup M] [Module O M]
    (N : Type w) [AddCommGroup N] [Module O N] : Prop :=
  ∀ a ∈ IsLocalRing.maximalIdeal O, IsAlmostIsoBy a M N

variable (O) (M : Type v) [AddCommGroup M] [Module O M]

/-- `M` is almost finitely generated: for every `ε > 0` there is a finitely generated `O`-module
`N_ε` with `M ≈_ε N_ε`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.3.
Catalogue: nt-def-almost-finitely-generated-module. -/
def IsAlmostFG : Prop :=
  ∀ a ∈ IsLocalRing.maximalIdeal O, ∃ N : ModuleCat.{u} O, Module.Finite O N ∧ IsAlmostIsoBy a M N

/-- `M` is almost finitely presented: for every `ε > 0` there is a finitely presented `O`-module
`N_ε` with `M ≈_ε N_ε`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.3.
Catalogue: nt-def-almost-finitely-generated-module. -/
def IsAlmostFinitePresentation : Prop :=
  ∀ a ∈ IsLocalRing.maximalIdeal O,
    ∃ N : ModuleCat.{u} O, Module.FinitePresentation O N ∧ IsAlmostIsoBy a M N

end Module

/-- `ℓ^∞_≥(ℕ)_0`: the null sequences `γ ∈ ℓ^∞(ℕ)_0 = C₀(ℕ, ℝ)` with `γ₁ ≥ γ₂ ≥ ⋯ ≥ 0`, with the
`ℓ^∞`-norm of `C₀(ℕ, ℝ)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.9.
Catalogue: nt-def-majorization-order. -/
def DecreasingNullSeq : Type :=
  {γ : C₀(ℕ, ℝ) // Antitone ⇑γ ∧ ∀ i, 0 ≤ γ i}

namespace DecreasingNullSeq

/-- The inclusion `ℓ^∞_≥(ℕ)_0 ⊂ ℓ^∞(ℕ)_0 = C₀(ℕ, ℝ)`, so that `‖(γ : C₀(ℕ, ℝ))‖` is the
`ℓ^∞`-norm of `γ` and `‖(γ : C₀(ℕ, ℝ)) - γ'‖` the distance of `γ` and `γ'`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.9.
Catalogue: nt-def-majorization-order. -/
instance : Coe DecreasingNullSeq C₀(ℕ, ℝ) :=
  ⟨Subtype.val⟩

/-- The entries of `γ ∈ ℓ^∞_≥(ℕ)_0` as a function `ℕ → ℝ`: `γ i` (the source's `γ_{i+1}`).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.9.
Catalogue: nt-def-majorization-order. -/
instance : CoeFun DecreasingNullSeq fun _ => ℕ → ℝ :=
  ⟨fun γ => ⇑γ.1⟩

/-- The zero sequence `(0, 0, …)` in `ℓ^∞_≥(ℕ)_0`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.9.
Catalogue: nt-def-majorization-order. -/
instance : Zero DecreasingNullSeq :=
  ⟨⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩

/-- The majorization order: `γ ≥ γ'` iff `γ₁ + ⋯ + γᵢ ≥ γ'₁ + ⋯ + γ'ᵢ` for all `i ≥ 1`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Definition 2.9.
Catalogue: nt-def-majorization-order. -/
def Majorizes (γ γ' : DecreasingNullSeq) : Prop :=
  ∀ i, ∑ j ∈ Finset.range (i + 1), γ'.1 j ≤ ∑ j ∈ Finset.range (i + 1), γ.1 j

end DecreasingNullSeq

/-- The ideal `I_r = ⋃_{ε > r} π^ε O` of `O`, spanned by the `a` with `|a| < |π|^r`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 11, prose.
Catalogue: nt-def-elementary-divisors. -/
def Valuation.ltRpowIdeal {O : Type u} [CommRing O] (v : Valuation O ℝ≥0) (π : O) (r : ℝ) :
    Ideal O :=
  Ideal.span {a | v a < v π ^ r}

open Classical in
/-- The elementary divisors `γ_M` of `M`:
a sequence `γ` with `M ≈ ⨁ᵢ O/I_{γᵢ}`, unique for `O` as in the source (the classification); `0`
when no such `γ` exists.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 11.
Catalogue: nt-def-elementary-divisors. -/
noncomputable def Module.elementaryDivisors {O : Type u} [CommRing O] [IsLocalRing O]
    (v : Valuation O ℝ≥0) (π : O) (M : Type v) [AddCommGroup M] [Module O M] :
    DecreasingNullSeq :=
  if h : ∃ γ : DecreasingNullSeq, IsAlmostIso (O := O) M (⨁ i, O ⧸ v.ltRpowIdeal π (γ.1 i)) then
    h.choose
  else 0
