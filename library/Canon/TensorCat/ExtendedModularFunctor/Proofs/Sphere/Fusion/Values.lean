/-
The values of the expressions of a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Rows
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Value

/-!
# The values of the expressions in a fusion

With the coupon of the right ball bent from a morphism into its word, the right ball has the value
of that morphism and the fused ball that of the contraction of the two morphisms by the pairing.

## Main definitions

* `BordismPresentation.ModularFunctor.bentCoupon`: a morphism out of the dual, bent from one out
  of the unit.

## Main results

* `BordismPresentation.ModularFunctor.eval_rightExpr`, `eval_fusedExpr`.
-/

open RibbonGraphB CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism out of the dual of `p` bent from one into `p ⊗ Z`. -/
def bentCoupon {p Z : C} (v : 𝟙_ C ⟶ p ⊗ Z) : pᘁ ⟶ Z :=
  (ρ_ pᘁ).inv ≫ (tensorLeftHomEquiv (𝟙_ C) p pᘁ Z).symm v

/-- Bent back it is the morphism. -/
theorem coevaluation_bentCoupon {p Z : C} (v : 𝟙_ C ⟶ p ⊗ Z) :
    η_ p pᘁ ≫ p ◁ bentCoupon v = v := by
  conv_rhs => rw [← (tensorLeftHomEquiv (𝟙_ C) p pᘁ Z).apply_symm_apply v]
  simp only [bentCoupon, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- After the mate of a pairing it is the contraction by the pairing. -/
theorem mate_bentCoupon {p q Z : C} (c : q ⊗ p ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ p ⊗ Z) :
    mate c ≫ bentCoupon v =
      (ρ_ q).inv ≫ q ◁ v ≫ (α_ q p Z).inv ≫ c ▷ Z ≫ (λ_ Z).hom := by
  conv_rhs => rw [← mate_whiskerRight_evaluation c]
  simp only [bentCoupon, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A B : List C} {p q : C}

/-- The value of the expression of the left ball. -/
theorem eval_leftExpr (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    RibbonDiagramB.eval θ (leftExpr u) = u :=
  Category.comp_id u

/-- The value of the expression of the right ball. -/
theorem eval_rightExpr (v : 𝟙_ C ⟶ tensorWord (p :: B)) :
    RibbonDiagramB.eval θ (rightExpr (bentCoupon v ≫ eqToHom (obj_wordRow B).symm)) =
      v ≫ eqToHom (obj_wordRow (p :: B)).symm := by
  have key : ∀ {Z : C} (e : tensorWord B = Z) (e' : tensorWord (p :: B) = p ⊗ Z),
      η_ p pᘁ ≫ (𝟙 p ⊗ₘ 𝟙 pᘁ ≫ bentCoupon v ≫ eqToHom e) = v ≫ eqToHom e' := by
    intro Z e e'
    subst e
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom]
    exact (coevaluation_bentCoupon v).trans (Category.comp_id v).symm
  exact key (obj_wordRow B).symm (obj_wordRow (p :: B)).symm

/-- **The value of the expression of the fused ball.** -/
theorem eval_fusedExpr (c : q ⊗ p ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ tensorWord (A ++ [q]))
    (v : 𝟙_ C ⟶ tensorWord (p :: B)) :
    RibbonDiagramB.eval θ (fusedExpr (u ≫ (lastIso A q).hom ≫ eqToHom (obj_leftRow A q).symm)
        (mate c) (bentCoupon v ≫ eqToHom (obj_wordRow B).symm)) ≫
      RibbonDiagramB.rowMap (ofFusedRow A B) ≫ eqToHom (obj_wordRow (A ++ B)) =
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair A c B := by
  have key : ∀ {X Z : C} (e : tensorWord A = X) (e' : tensorWord B = Z)
      (e'' : tensorWord A ⊗ q = X ⊗ q) (g : X ⊗ Z ⟶ tensorWord (A ++ B))
      (g' : tensorWord A ⊗ tensorWord B ⟶ tensorWord (A ++ B)),
      eqToHom (congrArg₂ (· ⊗ ·) e e') ≫ g = g' →
      ((u ≫ (lastIso A q).hom ≫ eqToHom e'') ≫
        (𝟙 X ⊗ₘ mate c ≫ bentCoupon v ≫ eqToHom e')) ≫ g =
      (u ≫ (lastIso A q).hom) ≫ tensorWord A ◁ (mate c ≫ bentCoupon v) ≫ g' := by
    rintro X Z rfl rfl e'' g g' rfl
    simp
  have key' : ∀ {W X Z R : C} (u : 𝟙_ C ⟶ W) (l : W ⟶ X ⊗ q) (k : X ⊗ Z ⟶ R)
      (v : 𝟙_ C ⟶ p ⊗ Z),
      (u ≫ l) ≫ X ◁ (mate c ≫ bentCoupon v) ≫ k =
        (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ l ▷ (p ⊗ Z) ≫ (α_ X q (p ⊗ Z)).hom ≫
          X ◁ ((α_ q p Z).inv ≫ c ▷ Z ≫ (λ_ Z).hom) ≫ k := by
    intro W X Z R u l k v
    rw [mate_bentCoupon, MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc]
    monoidal
  refine (key (obj_wordRow A).symm (obj_wordRow B).symm _ _ _
    (rowMap_ofFusedRow A B)).trans ?_
  rw [contractPair_eq]
  exact key' _ _ _ v

end BordismPresentation.ModularFunctor

end
