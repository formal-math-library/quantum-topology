import Canon.TensorCat.UniversalGrading.Statements
import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.Lemmas.TensorCat.UniversalGrading.AdjointSubcategory
import Canon.Lemmas.TensorCat.UniversalGrading.IdentityAut

/-!
# Proofs: the universal grading and its trivial component
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w₁ w₂ v u

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k

/-- Proof of the existence and uniqueness of the universal grading.

Route: the book deduces existence from common refinements of faithful gradings and from the
bijection with gradings of the Grothendieck ring. The bijection is
`Grading.exists_simpleClassDegree` with `Grading.ofSimpleClassDegree`. Instead of refinements,
the group is built from the classes of the fusion rules modulo the adjoint ones
(`FusionClosure.exists_universalGrading`, `exists_universalGrading`); universality in every
universe, surjectivity and uniqueness are `existsUnique_component_le_and_surjective` and
`existsUnique_mulEquiv_component_iff`. Proposition 4.14.3 is
`exists_mulEquiv_autIdentity_characters`. -/
theorem exists_isUniversal_grading_proved :
    (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∀ (G : Type w₂) [Group G] (δ : Grading G C), δ.IsFaithful →
        (∃! π : U →* G, ∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ∧
        ∀ π : U →* G, (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) →
          Function.Surjective π) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C) (U' : Type w₂) [Group U'] (γ' : Grading U' C),
      γ.IsUniversal → γ'.IsUniversal →
        ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X) ∧
    ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ),
        ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : U) (X : C), γ.component u X →
          ψ.hom.hom.app X = ((e ψ u : kˣ) : k) • 𝟙 X := by
  refine ⟨?_, fun U _ γ hγ G _ δ hδ => ?_, fun U _ γ U' _ γ' hγ hγ' => ?_, fun U _ γ hγ => ?_⟩
  · obtain ⟨U, hU, γ, hγ, hγ1, -⟩ := exists_universalGrading.{w, u} k (C := C)
    exact ⟨U, hU, γ, hγ, fun G _ δ hδ =>
      (existsUnique_component_le_and_surjective k γ hγ hγ1.le δ hδ).1⟩
  · exact (existsUnique_component_le_and_surjective k γ hγ.1
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists) δ hδ).2
  · exact existsUnique_mulEquiv_component_iff k γ hγ.1
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists) γ' hγ'.1
      (component_one_le_adjointPart_of_factors k γ' fun G _ δ hδ => (hγ'.2 G δ hδ).exists)
  · exact exists_mulEquiv_autIdentity_characters k γ hγ.1
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists)

/-- Proof that the trivial component of a universal grading is the adjoint subcategory.

Route: the book reads this off Section 3.6 for based rings. The corresponding lemmas are
`FusionClosure.exists_universalGrading`, whose fibre over the identity is the set of adjoint
labels, `component_one_le_adjointPart_of_factors` and `adjointPart_le_component_one`;
`adjointSubcategory_eq_adjointPart` passes to the adjoint subcategory of the category. -/
theorem trivialComponent_eq_adjointSubcategory_of_isUniversal_proved [RightRigidCategory C]
    [HasBinaryBiproducts C] (U : Type w₁) [Group U] (γ : Grading U C) (hγ : γ.IsUniversal) :
    γ.trivialComponent = adjointSubcategory C :=
  (le_antisymm
    (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists)
    (adjointPart_le_component_one k γ)).trans (adjointSubcategory_eq_adjointPart k).symm

end TensorCat
