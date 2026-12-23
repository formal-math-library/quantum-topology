/-
Proof that the universal grading group of a non-degenerate braided fusion category is the
character group of its group of invertible objects.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual
import Canon.TensorCat.UniversalGrading.Statements

/-!
# The universal grading group of a non-degenerate braided fusion category

The pairing of the universal grading group with the group of invertible objects by the scalars
of their double braidings is perfect.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w₁ w₂ v u

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- The universal grading group of a non-degenerate braided fusion category is isomorphic to the
character group of its group of invertible objects.

Route: for Proposition 2.3 (ii) of the source, that the trivial component of the universal grading
is the adjoint subcategory, `TensorCat.component_one_le_adjointPart_of_factors` and
`TensorCat.adjointPart_le_component_one`; for Lemma 3.27, that the centralizer of the pointed
part is the adjoint part, `TensorCat.centralizer_maximalPointedSubcategory`, which rests on the
double centralizer theorem. Departure: the group of tensor automorphisms of the identity
functor, Proposition 2.3 (iii) and the gradings by quotients of the universal grading group
(section 2.3) are not used. The double braiding scalar of an invertible
object with a simple one (`TensorCat.monodromyScalar`) is constant on each degree, as classes of
degree `1` centralize the invertible objects, and gives directly the pairing of the grading
group with the invertible objects; it has no kernel on either side
(`TensorCat.exists_mulEquiv_monoidHom_of_degree`), so it is perfect by counting characters
(`TensorCat.bijective_of_bilinear`). Existence and uniqueness of the universal grading
are `TensorCat.exists_universalGrading` and `TensorCat.existsUnique_mulEquiv_component_iff`. -/
theorem universalGradingGroup_mulEquiv_characters_invertible_proved [CharZero k] :
    (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C) (U' : Type w₂) [Group U'] (γ' : Grading U' C),
      γ.IsUniversal → γ'.IsUniversal →
        ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X) ∧
    ∀ [BraidedCategory C], Finite (Skeleton C)ˣ ∧ (∀ a b : (Skeleton C)ˣ, a * b = b * a) ∧
      (HasTrivialMugerCenter C → ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
        ∃ e : U ≃* ((Skeleton C)ˣ →* kˣ),
          ∀ (g : (Skeleton C)ˣ) (u : U) (X : C), γ.component u X →
            (β_ ((fromSkeleton C).obj g.1) X).hom ≫ (β_ X ((fromSkeleton C).obj g.1)).hom =
              ((e u g : kˣ) : k) • 𝟙 ((fromSkeleton C).obj g.1 ⊗ X)) := by
  refine ⟨?_, fun U _ γ U' _ γ' hγ hγ' => ?_, fun {_} => ?_⟩
  · obtain ⟨U, hU, γ, hγ, hγ1, -⟩ := exists_universalGrading.{w, u} k (C := C)
    exact ⟨U, hU, γ, hγ, fun G _ δ hδ =>
      (existsUnique_component_le_and_surjective k γ hγ hγ1.le δ hδ).1⟩
  · exact existsUnique_mulEquiv_component_iff k γ hγ.1
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists) γ' hγ'.1
      (component_one_le_adjointPart_of_factors k γ' fun G _ δ hδ => (hγ'.2 G δ hδ).exists)
  · refine ⟨finite_units_skeleton k, fun a b => mul_comm a b, fun hC U _ γ hγ => ?_⟩
    exact exists_mulEquiv_monoidHom_of_universalGrading k hC γ hγ.1 (le_antisymm
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists)
      (adjointPart_le_component_one k γ))

end TensorCat
