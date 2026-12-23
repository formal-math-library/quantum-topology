import Canon.RepresentationTheory.Modular.SingularRoots
import Mathlib.LinearAlgebra.RootSystem.WeylGroup


namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

def auxSignRoots (σ μ : M) (ε : ℤˣ) : Set ι :=
  {α | 0 < (ε : ℤ) * P.coroot' α (σ - μ)}

open scoped Classical in
noncomputable def rootSignProd [Fintype ι] (S : Set ι) (ω : M) : ℤˣ :=
  ∏ α ∈ Finset.univ.filter (· ∈ S), (-1 : ℤˣ) ^ P.coroot' α ω

namespace Base

variable {P} [Fintype ι] (b : P.Base)

/-- `⟨μ + ρ, α^∨⟩`, the pairing with the coroot of `α` after the shift by `ρ` of the dot action;
`⟨ρ, α^∨⟩` is `b.rhoPairing α`. -/
noncomputable def shiftedPairing (μ : M) (α : ι) : ℤ :=
  P.coroot' α μ + b.rhoPairing α

open scoped Classical in
/-- A set `Γ` of weights is good for `p`: each `μ ∈ Γ` has `R_μ = w(ℤΣ' ∩ R)` for some `w` in the
Weyl group and some set `Σ'` of simple roots of the base `b`, where `R_μ` is the set of roots `α`
with `p ∣ ⟨μ + ρ, α^∨⟩` and `ρ` is half the sum of the positive roots. The source takes for `Γ`
an orbit of `W_p` under the dot action, where one `μ` decides.

Convention: `⟨μ + ρ, α^∨⟩` is `⟨μ, α^∨⟩` plus half the sum of the `⟨β, α^∨⟩` over the positive roots `β`, an integer when the root pairing is reduced, as in the source; otherwise the half is rounded down. `Γ` is any set of weights and `p` any natural number. -/
def IsGoodOrbit (p : ℕ) (Γ : Set M) : Prop :=
  ∀ μ ∈ Γ, ∃ w : P.weylGroup, ∃ S ⊆ b.support,
    {α | (p : ℤ) ∣ P.coroot' α μ + (∑ β ∈ Finset.univ.filter b.IsPos, P.pairing β α) / 2} =
      {α | P.root (P.weylGroupToPerm w⁻¹ α) ∈ Submodule.span ℤ (P.root '' (S : Set ι))}

def reflectionInversions (β : ι) : Set ι :=
  {α | α ≠ β ∧ b.IsPos α ∧ ¬ b.IsPos (P.reflectionPerm β α)}

noncomputable def auxSignProdA (p : ℕ) (μ : M) (w : P.weylGroup) (β : ι) (ω : M) : ℤˣ :=
  P.rootSignProd {α | b.IsPos α ∧ ¬ b.IsPos (P.reflectionPerm β α) ∧
    (p : ℤ) ∣ b.shiftedPairing μ (P.weylGroupToPerm w⁻¹ α)} ω

noncomputable def auxSignProdB (p : ℕ) (μ : M) (w : P.weylGroup) (β : ι) (ω : M) : ℤˣ :=
  P.rootSignProd {α | b.IsPos α ∧ ¬ b.IsPos (P.reflectionPerm β α) ∧
    b.shiftedPairing μ (P.weylGroupToPerm w⁻¹ α) = p} ω

noncomputable def auxSignProdC (w : P.weylGroup) (β : ι) (ω : M) : ℤˣ :=
  P.rootSignProd {α | α ∈ b.reflectionInversions β ∧ b.IsPos (P.weylGroupToPerm w⁻¹ α)} ω

noncomputable def auxSignProdCSingular (p : ℕ) (μ : M) (w : P.weylGroup) (β : ι) (ω : M) : ℤˣ :=
  P.rootSignProd {α | α ∈ b.reflectionInversions β ∧ b.IsPos (P.weylGroupToPerm w⁻¹ α) ∧
    (p : ℤ) ∣ b.shiftedPairing μ (P.weylGroupToPerm w⁻¹ α)} ω

noncomputable def auxSignProdCRegular (p : ℕ) (μ : M) (w : P.weylGroup) (β : ι) (ω : M) : ℤˣ :=
  P.rootSignProd {α | α ∈ b.reflectionInversions β ∧ b.IsPos (P.weylGroupToPerm w⁻¹ α) ∧
    ¬ (p : ℤ) ∣ b.shiftedPairing μ (P.weylGroupToPerm w⁻¹ α)} ω

open scoped Classical in
noncomputable def unitH {K : Type*} [Field K] (h : ι → K) (β : ι) (ω : M) : K :=
  ∏ α ∈ Finset.univ.filter (· ∈ b.reflectionInversions β), h α ^ P.coroot' α ω

open scoped Classical in
noncomputable def unitY {K : Type*} [Field K] (z d : P.weylGroup → K) (h : ι → K) (μ : M)
    (w : P.weylGroup) : K :=
  z w * d w * ∏ α ∈ Finset.univ.filter (fun α => b.IsPos α ∧
    ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α) ∧ b.shiftedPairing μ (P.weylGroupToPerm w⁻¹ α) = 0),
      (h α)⁻¹

end Base

end RootPairing
