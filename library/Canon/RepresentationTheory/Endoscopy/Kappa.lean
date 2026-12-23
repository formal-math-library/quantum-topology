import Canon.AlgebraicGeometry.Group.Reductive.Unramified
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Coinvariants

universe u

open CategoryTheory

noncomputable section

namespace GaloisCohomology

variable {Γ 𝒢 : Type*} [Group Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)

/-- The cocycle `τ ↦ a_τ = τ(g) g⁻¹` attached to stably conjugate `γ₀, γ'` and a transporter
`g ∈ G(F̄)`, `g⁻¹ γ₀ g = γ'`; for `Γ`-fixed `γ₀, γ'` it is valued in `T = Z_G(γ₀)`, satisfies
`a_{τ₁τ₂} = τ₁(a_{τ₂}) a_{τ₁}`, and is trivial on the stabiliser of `g`.
See more: clay-harmonic-analysis-trace-formula, §5.1, unnumbered.
Catalogue: nt-def-cocycle-attached-to-a-stable-conjugacy-class. -/
def stableConjugacyCocycle {γ₀ γ' : 𝒢} (g : {g : 𝒢 // g⁻¹ * γ₀ * g = γ'}) (τ : Γ) : 𝒢 :=
  ρ τ g.1 * g.1⁻¹

end GaloisCohomology

namespace Representation

variable {Γ X : Type*} [Group Γ] [Fintype Γ] [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- `Ĥ⁻¹(Γ, X) = ker N / I_Γ X`: the `u ∈ X` with `Σ_τ τ u = 0`, modulo the span of the `τ v - v`;
for `X = X_*(T)` and `Γ = Gal(F₁/F)` it is `H¹(F, T)` by Tate–Nakayama.
See more: clay-harmonic-analysis-trace-formula, §5.1, unnumbered.
Catalogue: nt-def-endoscopic-character. -/
abbrev tateNegOne : Type _ :=
  LinearMap.ker ρ.norm ⧸ (Coinvariants.ker ρ).comap (LinearMap.ker ρ.norm).subtype

end Representation

namespace Endoscopy

variable {Γ X : Type*} [Group Γ] [Fintype Γ] [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- The endoscopic character `κ` of `Ĥ⁻¹(Γ, X_*) ≅ H¹(F, T)` attached to a `Γ`-invariant
`s ∈ Hom(X_*, ℂˣ)` (written additively): `s` restricted to `ker N`, which is trivial on `I_Γ X_*`.
See more: clay-harmonic-analysis-trace-formula, §5.1, unnumbered.
Catalogue: nt-def-endoscopic-character. -/
def endoscopicCharacter (s : X →+ Additive ℂˣ) (hs : ∀ (τ : Γ) (u : X), s (ρ τ u) = s u) :
    ρ.tateNegOne →ₗ[ℤ] Additive ℂˣ :=
  ((Representation.Coinvariants.ker ρ).comap (LinearMap.ker ρ.norm).subtype).liftQ
    (s.toIntLinearMap ∘ₗ (LinearMap.ker ρ.norm).subtype) fun u hu =>
      have key : Representation.Coinvariants.ker ρ ≤ LinearMap.ker s.toIntLinearMap :=
        Submodule.span_le.2 (by
          rintro _ ⟨⟨τ, v⟩, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
            map_sub, hs, sub_self])
      key hu

end Endoscopy
