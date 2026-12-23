import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace AlgHom

variable {k A V V' : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']

/-- An isomorphism between the representations `ρ : A → End_k V` and `ρ' : A → End_k V'` of a
`k`-algebra `A`: a `k`-linear isomorphism `L : V ≃ V'` with `L ∘ ρ X = ρ' X ∘ L`, that is
`ρ' X = L · ρ X · L⁻¹`, for every `X ∈ A`. It is Mathlib's equivalence of representations of the
multiplicative monoid of `A`. The source's algebra is the Chekhov–Fock algebra `T^q_λ` and its
spaces are finite-dimensional; neither restriction enters the notion.
See more: bonahon-liu-quantum-teichmuller-representations, §4, unnumbered.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
abbrev RepresentationEquiv (ρ : A →ₐ[k] Module.End k V) (ρ' : A →ₐ[k] Module.End k V') :
    Type _ :=
  Representation.Equiv (ρ : A →* Module.End k V) (ρ' : A →* Module.End k V')

/-- Two representations `ρ : A → End_k V`, `ρ' : A → End_k V'` of a `k`-algebra are isomorphic
when there is a linear isomorphism `L : V ≃ V'` with `ρ' X = L · ρ X · L⁻¹` for every `X ∈ A`.
See more: bonahon-liu-quantum-teichmuller-representations, §4, unnumbered.
Catalogue: qt-def-isomorphism-of-algebra-representations. -/
def RepresentationIsomorphic (ρ : A →ₐ[k] Module.End k V) (ρ' : A →ₐ[k] Module.End k V') :
    Prop :=
  Nonempty (RepresentationEquiv ρ ρ')

end AlgHom
