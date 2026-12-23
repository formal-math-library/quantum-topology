/-
Tests for the 2-unitors of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionArrows
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLabels
import Canon.Lemmas.StatementNotions.Dicategory.GradedWeights
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.TwoUnitors

/-!
# Tests for the 2-unitors of the homotopy 2-category

The two sides of a 2-unitor are isomorphic to composites of identities, and it is the one 2-morphism
that becomes a unitor of identities there. So the isomorphisms, on which the unitors and the
associator depend too, determine it. The 2-unitors satisfy the axioms of a monoidal bicategory. They
remove a unit in the first, in the second and in the third place of a tensor product, and lead from
one unitor to a composite of two 1-morphisms. For labelled 2-cells they have the label `1`.
-/

noncomputable section

namespace StatementNotions.TwoUnitorsSanity

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Dicategory objects -/

section General

universe u v

variable {C : Dicategory smc.{u, v}} (A B : HomotopyTwoCategory C)

/-- **The left 2-unitor is the one 2-morphism that a unitor of identities gives**, moved along the
isomorphisms of its two sides with identities. -/
theorem eq_leftTwoUnitor_iff (x) : x = ((leftTwoUnitor C).1 A B).hom ↔
    Corresponds ((Arrow.companion (λ_ A.cell).hom).tensor (.id B)).hom
      ((Arrow.companion (α_ (𝟙_ C.C₀.carrier) A.cell B.cell).hom).two
        (.companion (λ_ (A.cell ⊗ B.cell)).hom)) (Bicategory.leftUnitor (𝟙 _)).inv x :=
  have h := (corresponds_comparison (leftUnitor_tensorHom A.cell B.cell) (s := Iso.refl _)
    ((Arrow.gives_companion (λ_ A.cell).hom).tensor (Arrow.gives_id B))
    ((Arrow.gives_companion (α_ (𝟙_ C.C₀.carrier) A.cell B.cell).hom).two
      (Arrow.gives_companion (λ_ (A.cell ⊗ B.cell)).hom))).congr rfl rfl (Category.id_comp _)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **The middle 2-unitor is the one 2-morphism that a unitor of identities gives.** -/
theorem eq_middleTwoUnitor_iff (x) : x = ((middleTwoUnitor C).1 A B).hom ↔
    Corresponds ((Arrow.companion (ρ_ A.cell).hom).tensor (.id B)).hom
      ((Arrow.companion (α_ A.cell (𝟙_ C.C₀.carrier) B.cell).hom).two
        ((Arrow.id A).tensor (.companion (λ_ B.cell).hom))) (Bicategory.leftUnitor (𝟙 _)).inv x :=
  have h := (corresponds_comparison (triangle_tensorHom A.cell B.cell) (s := Iso.refl _)
    ((Arrow.gives_companion (ρ_ A.cell).hom).tensor (Arrow.gives_id B))
    ((Arrow.gives_companion (α_ A.cell (𝟙_ C.C₀.carrier) B.cell).hom).two
      ((Arrow.gives_id A).tensor (Arrow.gives_companion (λ_ B.cell).hom)))).congr rfl rfl
        (Category.id_comp _)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **The right 2-unitor is the one 2-morphism that a unitor of identities gives.** -/
theorem eq_rightTwoUnitor_iff (x) : x = ((rightTwoUnitor C).1 A B).hom ↔
    Corresponds (Arrow.companion (ρ_ (A.cell ⊗ B.cell)).hom).hom
      ((Arrow.companion (α_ A.cell B.cell (𝟙_ C.C₀.carrier)).hom).two
        ((Arrow.id A).tensor (.companion (ρ_ B.cell).hom))) (Bicategory.leftUnitor (𝟙 _)).inv x :=
  have h := (corresponds_comparison (rightUnitor_tensorHom A.cell B.cell) (s := Iso.refl _)
    (Arrow.gives_companion (ρ_ (A.cell ⊗ B.cell)).hom)
    ((Arrow.gives_companion (α_ A.cell B.cell (𝟙_ C.C₀.carrier)).hom).two
      ((Arrow.gives_id A).tensor (Arrow.gives_companion (ρ_ B.cell).hom)))).of_eq
        (Category.id_comp _) (Category.id_comp _)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **The 2-unitors satisfy the four axioms for the unit of a monoidal bicategory.** -/
theorem exists_twoUnitors (C : Dicategory smc.{u, v}) :
    ∃ ν : TwoUnitors (S := tensorAssociator C) ⟨tensorUnit C, leftUnitor C, rightUnitor C⟩,
      (ν.lambda = (leftTwoUnitor C).1 ∧ ν.mu = (middleTwoUnitor C).1 ∧
        ν.rho = (rightTwoUnitor C).1) ∧
      ν.UnitPrism₁ (bundledPentagonator C) ∧ ν.UnitPrism₂ (bundledPentagonator C) ∧
        ν.UnitPrism₃ (bundledPentagonator C) ∧ ν.UnitPrism₄ (bundledPentagonator C) :=
  let U := comparisonUnit (l := (leftTwoUnitor C).1) (m := (middleTwoUnitor C).1)
    (r := (rightTwoUnitor C).1)
    (fun _ _ => ⟨isCoherent_eqToIso (leftUnitor_tensorHom _ _) _ _⟩)
    (fun _ _ => ⟨isCoherent_eqToIso (triangle_tensorHom _ _) _ _⟩)
    fun _ _ => ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom _ _) _⟩
  ⟨U.twoUnitors, ⟨rfl, rfl, rfl⟩, U.unitPrism₁, U.unitPrism₂, U.unitPrism₃, U.unitPrism₄⟩

end General

/-! ### Elements with a degree and weights -/

section Graded

open Graded

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)
  (e : Q →* M) (he : ∀ q, r (e q) 1) (A B : HomotopyTwoCategory (withIdentities d r e he))

/-- **The left 2-unitor removes a unit in the first place.** -/
theorem corners_left : corners ((leftTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (1 * A.cell.val * B.cell.val, A.cell.val * B.cell.val) :=
  rfl

/-- **The middle 2-unitor removes a unit in the second place.** -/
theorem corners_middle : corners ((middleTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (A.cell.val * 1 * B.cell.val, A.cell.val * B.cell.val) :=
  rfl

/-- **The right 2-unitor removes a unit in the third place.** -/
theorem corners_right : corners ((rightTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (A.cell.val * B.cell.val * 1, A.cell.val * B.cell.val) :=
  rfl

/-- **The left 2-unitor leads from one 1-morphism to a composite of two.** -/
theorem weights_left : weights ((leftTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (e (d (A.cell.val * B.cell.val)), e (d (A.cell.val * B.cell.val)) ^ 2) := by
  refine Prod.ext ((weight_tensor_id _ _).trans ?_) ((congrArg₂ (· * ·) (weight_companionHom _)
    (weight_companionHom _)).trans ?_)
  · change e (d (1 * A.cell.val * B.cell.val)) = _
    simp
  · change e (d (1 * A.cell.val * B.cell.val)) * e (d (1 * (A.cell.val * B.cell.val))) = _
    simp [sq]

/-- **The middle 2-unitor leads from one 1-morphism to a composite of two.** -/
theorem weights_middle : weights ((middleTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (e (d (A.cell.val * B.cell.val)), e (d (A.cell.val * B.cell.val)) ^ 2) := by
  refine Prod.ext ((weight_tensor_id _ _).trans ?_) ((congrArg₂ (· * ·) (weight_companionHom _)
    (weight_id_tensor _ _)).trans ?_)
  · change e (d (A.cell.val * 1 * B.cell.val)) = _
    simp
  · change e (d (A.cell.val * 1 * B.cell.val)) * e (d (A.cell.val * (1 * B.cell.val))) = _
    simp [sq]

/-- **The right 2-unitor leads from one 1-morphism to a composite of two.** -/
theorem weights_right : weights ((rightTwoUnitor (withIdentities d r e he)).1 A B).hom =
    (e (d (A.cell.val * B.cell.val)), e (d (A.cell.val * B.cell.val)) ^ 2) := by
  refine Prod.ext ((weight_companionHom _).trans ?_) ((congrArg₂ (· * ·) (weight_companionHom _)
    (weight_id_tensor _ _)).trans ?_)
  · change e (d (A.cell.val * B.cell.val * 1)) = _
    simp
  · change e (d (A.cell.val * B.cell.val * 1)) * e (d (A.cell.val * (B.cell.val * 1))) = _
    simp [sq]

end Graded

/-! ### Labelled 2-cells -/

section Labelled

variable {N A : Type} [CommMonoid N] [CommMonoid A]
  (X Y : HomotopyTwoCategory (LabelledCells.dicategory N A))

/-- **For labelled 2-cells the left 2-unitor has the label `1`.** -/
theorem label_leftTwoUnitor : label ((leftTwoUnitor _).1 X Y).hom = 1 :=
  have h : HasLabelOne ((leftTwoUnitor _).1 X Y) :=
    .trans (.symm (.liftTensor (.refl _) (.companionId Y))) (.trans (.eqToIso _)
      (.liftComp (.refl _) (.refl _)))
  h

/-- **For labelled 2-cells the middle 2-unitor has the label `1`.** -/
theorem label_middleTwoUnitor : label ((middleTwoUnitor _).1 X Y).hom = 1 :=
  have h : HasLabelOne ((middleTwoUnitor _).1 X Y) :=
    .trans (.symm (.liftTensor (.refl _) (.companionId Y))) (.trans (.eqToIso _)
      (.liftComp (.refl _) (.liftTensor (.companionId X) (.refl _))))
  h

/-- **For labelled 2-cells the right 2-unitor has the label `1`.** -/
theorem label_rightTwoUnitor : label ((rightTwoUnitor _).1 X Y).hom = 1 :=
  have h : HasLabelOne ((rightTwoUnitor _).1 X Y) :=
    .trans (.eqToIso _) (.liftComp (.refl _) (.liftTensor (.companionId X) (.refl _)))
  h

end Labelled

end StatementNotions.TwoUnitorsSanity

end
