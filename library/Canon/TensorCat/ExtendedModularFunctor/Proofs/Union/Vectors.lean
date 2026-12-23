/-
The vectors of disjoint unions of fillings.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Substitution
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Fields

/-!
# Vectors of disjoint unions

The tensor product of the vectors of two fillings is the vector of their disjoint union.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.μIso_hom_vector`.
* `BordismPresentation.ModularFunctor.GraphTheory.unionIso_symm_vector`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB BordismB.ParametrizedSurface TensorCat
open scoped TensorProduct

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor.GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Th : GraphTheory C)

/-- The product of the vectors of two fillings is the vector of their product. -/
theorem μIso_hom_vector {X Y : Cob (cobordismLaws C)} (a : 𝟙_ (Cob (cobordismLaws C)) ⟶ X)
    (b : 𝟙_ (Cob (cobordismLaws C)) ⟶ Y) :
    (Th.monoidal.μIso X Y).hom (Th.vector a ⊗ₜ[ℂ] Th.vector b) =
      Th.vector ((λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫ (a ⊗ₘ b)) := by
  let := Th.monoidal.toMonoidal
  let ε := Functor.LaxMonoidal.ε Th.functor
  have key : ((ε ≫ Th.functor.map a) ⊗ₘ (ε ≫ Th.functor.map b)) ≫
        Functor.LaxMonoidal.μ Th.functor X Y =
      (λ_ (𝟙_ (FGModuleCat.{0} ℂ))).hom ≫ ε ≫
        Th.functor.map ((λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫ (a ⊗ₘ b)) := by
    rw [Functor.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
      Functor.LaxMonoidal.μ_natural, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv,
      ← leftUnitor_inv_naturality_assoc, Functor.LaxMonoidal.left_unitality_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg (fun φ => φ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) key).trans ?_
  show (ε ≫ Th.functor.map _) ((λ_ (𝟙_ (FGModuleCat.{0} ℂ))).hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = _
  exact congrArg (ε ≫ Th.functor.map _) (mul_one (M := ℂ) 1)

variable [Preadditive C] {S T X : ParametrizedSurface}

/-- **The vector of a disjoint union** of two fillings of simply labelled surfaces. -/
theorem unionIso_symm_vector (P : Union S T X) (l : S.index → SimpleClass C)
    (m : T.index → SimpleClass C) (a : 𝟙_ (Cob (cobordismLaws C)) ⟶ labelObj S l)
    (b : 𝟙_ (Cob (cobordismLaws C)) ⟶ labelObj T m) :
    (Th.unionIso P l m).symm (Th.vector a ⊗ₜ[ℂ] Th.vector b) =
      Th.vector ((λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫ (a ⊗ₘ b) ≫
        (unionObjIso P l m).inv) := by
  show Th.functor.map (unionObjIso P l m).inv
    ((Th.monoidal.μIso _ _).hom (Th.vector a ⊗ₜ[ℂ] Th.vector b)) = _
  rw [μIso_hom_vector, map_vector, Category.assoc]

end BordismPresentation.ModularFunctor.GraphTheory

end
