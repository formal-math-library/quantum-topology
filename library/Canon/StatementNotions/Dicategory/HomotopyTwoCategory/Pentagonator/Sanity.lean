/-
Tests for the pentagonator of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionArrows
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLabels
import Canon.Lemmas.StatementNotions.Dicategory.Comparisons
import Canon.Lemmas.StatementNotions.Dicategory.GradedWeights
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Pentagonator

/-!
# Tests for the pentagonator of the homotopy 2-category

The two sides of the pentagonator are isomorphic to composites of identities, and it is the one
2-morphism that becomes a unitor of identities there. So the isomorphisms, on which the associator
depends too, determine it. It is a pentagonator in the sense of monoidal bicategories and satisfies
the axiom for fivefold tensor products. It leads from the composite of three associators to that of
two, as the weights of elements with a degree show. For labelled 2-cells it has the label `1`.
-/

noncomputable section

namespace StatementNotions.PentagonatorSanity

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  HomotopyTwoCategory
open scoped CategoryTheory.Prod

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Dicategory objects -/

section General

universe u v

variable {C : Dicategory smc.{u, v}} (A B X D : HomotopyTwoCategory C)

/-- The isomorphism of 1-cells from a composite of three identities to the first side: the
associator of `A`, `B` and `X`, that of `A`, the tensor product of `B` and `X`, and `D`, and that of
`B`, `X` and `D`. -/
abbrev sourceArrow :=
  ((Arrow.companion (α_ A.cell B.cell X.cell).hom).tensor (.id D)).three
    (.companion (α_ A.cell (B.cell ⊗ X.cell) D.cell).hom)
      ((Arrow.id A).tensor (.companion (α_ B.cell X.cell D.cell).hom))

/-- The isomorphism of 1-cells from a composite of two identities to the second side. -/
abbrev targetArrow :=
  (Arrow.companion (α_ (A.cell ⊗ B.cell) X.cell D.cell).hom).two
    (.companion (α_ A.cell B.cell (X.cell ⊗ D.cell)).hom)

/-- **The pentagonator is the one 2-morphism that a unitor of identities gives**, moved along the
isomorphisms of its two sides with composites of identities. -/
theorem eq_pentagonator_iff (x) : x = ((pentagonator C).1 A B X D).hom ↔
    Corresponds (sourceArrow A B X D) (targetArrow A B X D)
      (𝟙 _ ◁ (Bicategory.leftUnitor (𝟙 _)).hom) x := by
  have h := corresponds_comparison (pentagon_tensorHom A.cell B.cell X.cell D.cell)
    (s := (Bicategory.leftUnitor _).symm ≪≫ whiskerLeftIso _ (Bicategory.leftUnitor _).symm)
    (((Arrow.gives_companion (α_ A.cell B.cell X.cell).hom).tensor (Arrow.gives_id D)).three
      (Arrow.gives_companion (α_ A.cell (B.cell ⊗ X.cell) D.cell).hom)
        ((Arrow.gives_id A).tensor (Arrow.gives_companion (α_ B.cell X.cell D.cell).hom)))
    ((Arrow.gives_companion (α_ (A.cell ⊗ B.cell) X.cell D.cell).hom).two
      (Arrow.gives_companion (α_ A.cell B.cell (X.cell ⊗ D.cell)).hom))
  have k := h.congr rfl rfl
    (x' := 𝟙 _ ◁ (Bicategory.leftUnitor (𝟙 _)).hom) (by simp)
  exact ⟨fun e => e ▸ k, fun l => l.unique k⟩

set_option synthInstance.maxSize 1000 in
/-- **It is a pentagonator in the sense of monoidal bicategories and satisfies their axiom**: the
two composites of pentagonators for fivefold tensor products are equal. -/
theorem associahedron (C : Dicategory smc.{u, v}) :
    (⟨(pentagonator C).1, (pentagonator C).2⟩ : Pentagonator (tensorAssociator C)).Associahedron :=
  have (X Y Z W : HomotopyTwoCategory C) : IsComparison ((pentagonator C).1 X Y Z W).hom :=
    ⟨isCoherent_eqToIso (pentagon_tensorHom X.cell Y.cell Z.cell W.cell) _ _⟩
  fun _ _ _ _ _ => IsComparison.eq inferInstance inferInstance

end General

/-! ### Elements with a degree and weights -/

section Graded

open Graded

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)
  (e : Q →* M) (he : ∀ q, r (e q) 1) (A B X D : HomotopyTwoCategory (withIdentities d r e he))

/-- **The pentagonator moves brackets from the left to the right** and keeps the order. -/
theorem corners_pentagonator : corners ((pentagonator (withIdentities d r e he)).1 A B X D).hom =
    (A.cell.val * B.cell.val * X.cell.val * D.cell.val,
      A.cell.val * (B.cell.val * (X.cell.val * D.cell.val))) :=
  rfl

/-- **It leads from the composite of three associators to that of two.** -/
theorem weights_pentagonator : weights ((pentagonator (withIdentities d r e he)).1 A B X D).hom =
    (e (d (A.cell.val * B.cell.val * X.cell.val * D.cell.val)) ^ 3,
      e (d (A.cell.val * B.cell.val * X.cell.val * D.cell.val)) ^ 2) := by
  refine Prod.ext ((congrArg₂ (· * ·) (weight_tensor_id _ _) (congrArg₂ (· * ·)
    (weight_companionHom _) (weight_id_tensor _ _))).trans ?_) ((congrArg₂ (· * ·)
      (weight_companionHom _) (weight_companionHom _)).trans ?_)
  · change e (d (A.cell.val * B.cell.val * X.cell.val * D.cell.val)) *
      (e (d (A.cell.val * (B.cell.val * X.cell.val) * D.cell.val)) *
        e (d (A.cell.val * (B.cell.val * X.cell.val * D.cell.val)))) = _
    simp [mul_assoc, pow_succ]
  · change e (d (A.cell.val * B.cell.val * X.cell.val * D.cell.val)) *
      e (d (A.cell.val * B.cell.val * (X.cell.val * D.cell.val))) = _
    simp [mul_assoc, pow_succ]

end Graded

/-! ### Labelled 2-cells -/

/-- **For labelled 2-cells the pentagonator has the label `1`.** -/
theorem label_pentagonator {N A : Type} [CommMonoid N] [CommMonoid A]
    (X Y Z W : HomotopyTwoCategory (LabelledCells.dicategory N A)) :
    label ((pentagonator (LabelledCells.dicategory N A)).1 X Y Z W).hom = 1 :=
  have h : HasLabelOne ((pentagonator (LabelledCells.dicategory N A)).1 X Y Z W) :=
    .trans (.symm (.liftComp (.liftTensor (.refl _) (.companionId W)) (.liftComp (.refl _)
      (.liftTensor (.companionId X) (.refl _))))) (.trans (.eqToIso _) (.liftComp (.refl _)
        (.refl _)))
  h

end StatementNotions.PentagonatorSanity

end
