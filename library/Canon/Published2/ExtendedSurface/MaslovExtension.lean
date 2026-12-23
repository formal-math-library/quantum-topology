/-
The category of extended surfaces as a central extension of the bordism category.
-/
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Published2.Bordism.CentralExtension
import Canon.Published2.ExtendedSurface.Monoidal

/-!
# The Maslov extension of the bordism category

The category of extended surfaces is a central extension by the integers of the bordism category
of dimension three: a surface has a Lagrangian subspace, and the weights on one class of bordisms
are a torsor over the integers.

## Main definitions

* `Published2.ExtendedSurface.maslovExtension`: the central extension.
-/

open BordismB CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.ExtendedSurface

attribute [local instance] category monoidalCategory symmetricCategory

/-- The forgetful functor respects disjoint unions. -/
private def coreMonoidalForget : forget.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity S T U := by
    have h (A B C : ClosedOrientedManifold 2) :
        𝟙 (A ⊗ B) ▷ C ≫ 𝟙 _ ≫ (α_ A B C).hom = (α_ A B C).hom ≫ A ◁ 𝟙 (B ⊗ C) ≫ 𝟙 _ := by
      simp
    refine Eq.trans ?_ (h S.surface T.surface U.surface)
    exact congrArg (fun x => _ ≫ _ ≫ x) (bordism_assocHom S T U)
  left_unitality S := by
    have h (A : ClosedOrientedManifold 2) :
        (λ_ A).hom = 𝟙 (𝟙_ _) ▷ A ≫ 𝟙 _ ≫ (λ_ A).hom := by simp
    refine (h S.surface).trans ?_
    exact congrArg (fun x => _ ≫ _ ≫ x) (bordism_emptySumHom S).symm
  right_unitality S := by
    have h (A : ClosedOrientedManifold 2) :
        (ρ_ A).hom = A ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ A).hom := by simp
    refine (h S.surface).trans ?_
    exact congrArg (fun x => _ ≫ _ ≫ x) (bordism_sumEmptyHom S).symm

/-- The **Maslov extension** of the bordism category of dimension three: the category of extended
surfaces, with the functor that forgets the Lagrangian subspaces and the weights, as a central
extension by the integers.

See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.62 -/
def maslovExtension : Published2.Bordism.CentralExtension 2 ℤ where
  Obj := ExtendedSurface
  category := category
  monoidalCategory := monoidalCategory
  symmetricCategory := symmetricCategory
  forget := forget
  braided :=
    { coreMonoidalForget.toMonoidal with
      braided S T := by
        have h (A B : ClosedOrientedManifold 2) :
            𝟙 (A ⊗ B) ≫ (β_ A B).hom = (β_ A B).hom ≫ 𝟙 (B ⊗ A) := by simp
        refine Eq.trans ?_ (h S.surface T.surface)
        exact congrArg (_ ≫ ·) (bordism_commHom S T) }
  scalar := weightEnd
  surjective_obj M := (exists_isLagrangianB M).elim fun L hL => ⟨⟨M, L, hL⟩, rfl⟩
  surjective_map S T f := ⟨⟨f, 0⟩, rfl⟩
  map_scalar _ := rfl
  existsUnique_scalar {S T} f g h := by
    have key (n : ℤ) : (weightEnd (.ofAdd n) ⊗ₘ f) ≫ (λ_ T).hom = (λ_ S).hom ≫ g ↔
        n + f.weight = g.weight := by
      refine (iff_of_eq (congrArg (· = (λ_ S).hom ≫ g) (weighted_tensor_comp n f))).trans ?_
      refine (cancel_epi (λ_ S).hom).trans ?_
      exact ⟨fun e => congrArg Hom.weight e, fun e => Hom.ext h e⟩
    simp only [key]
    exact ⟨g.weight - f.weight, sub_add_cancel _ _, fun n hn => eq_sub_of_add_eq hn⟩

end Published2.ExtendedSurface

end
