import Canon.Subfactor.Factor

/-!
# Conjugate inclusions of von Neumann algebras

Two subfactors are classified up to conjugacy: a star-isomorphism of the larger algebras that
carries one smaller algebra onto the other. The algebras may act on different Hilbert spaces.

## Main definition

* `Subfactor.AreConjugate N M P Q`: the inclusions `N ⊆ M` and `P ⊆ Q` are conjugate.
-/

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The inclusions `N ⊆ M` and `P ⊆ Q` are conjugate: some star-isomorphism `θ` of `M` onto `Q`
maps `N` onto `P`.

See more: standard textbooks
Convention: `N ⊆ M` and `P ⊆ Q` are intended and not imposed; without them only `N ∩ M` and `P ∩ Q` are compared. -/
def AreConjugate (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) : Prop :=
  ∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra,
    ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N

end Subfactor
