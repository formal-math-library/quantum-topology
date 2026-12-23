/-
The monoidal homotopy category of a dicategory object in symmetric monoidal categories.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorTwo

/-!
# The monoidal homotopy category of a dicategory object

The homotopy category of a dicategory object in symmetric monoidal categories is monoidal under the
tensor products of 0-cells and of 1-cells.

## Main definitions

* `StatementNotions.HoCat.companionFunctor`: isomorphisms of 0-cells as morphisms of the homotopy
  category.
* `StatementNotions.HoCat.monoidal`: the monoidal structure.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HoCat

open HomBicategory

/-- An isomorphism of 0-cells as a morphism of the homotopy category: the class of the 1-morphism
that it gives. -/
def companionFunctor {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    C.C₀.carrier ⥤ HoCat C where
  obj a := ⟨a⟩
  map φ := oneClass (companionOne φ)
  map_id := oneClass_companionOne_id
  map_comp := oneClass_companionOne_comp

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}}

/-- Tensor products of 0-cells and of 1-cells, on the homotopy category. The associator and the
unitors are the 1-morphisms that those of the 0-cells give. -/
instance monoidalStruct : MonoidalCategoryStruct (HoCat C) where
  tensorObj X Y := ⟨X.cell ⊗ Y.cell⟩
  tensorHom := Quot.map₂ tensorOne equivalent_tensorOne_left equivalent_tensorOne_right
  whiskerLeft X _ _ := Quot.map (tensorOne (idOne C X.cell)) (equivalent_tensorOne_left _)
  whiskerRight f Y := Quot.map (tensorOne · (idOne C Y.cell))
    (fun _ _ => equivalent_tensorOne_right _ _ _) f
  tensorUnit := ⟨𝟙_ C.C₀.carrier⟩
  associator X Y Z := (companionFunctor C).mapIso (α_ X.cell Y.cell Z.cell)
  leftUnitor X := (companionFunctor C).mapIso (λ_ X.cell)
  rightUnitor X := (companionFunctor C).mapIso (ρ_ X.cell)

/-- An isomorphism of 0-cells on the left of a 0-cell. -/
theorem map_companionFunctor_whiskerRight {a a' : C.C₀.carrier} (φ : a ⟶ a') (b : C.C₀.carrier) :
    (companionFunctor C).map (φ ▷ b) = (companionFunctor C).map φ ▷ (⟨b⟩ : HoCat C) := by
  rw [← tensorHom_id]
  refine (oneClass_tensorOne_companionOne φ (𝟙 b)).symm.trans ?_
  exact congrArg (fun g : (⟨b⟩ : HoCat C) ⟶ ⟨b⟩ => (companionFunctor C).map φ ⊗ₘ g)
    (oneClass_companionOne_id b)

/-- An isomorphism of 0-cells on the right of a 0-cell. -/
theorem map_companionFunctor_whiskerLeft (b : C.C₀.carrier) {a a' : C.C₀.carrier} (φ : a ⟶ a') :
    (companionFunctor C).map (b ◁ φ) = (⟨b⟩ : HoCat C) ◁ (companionFunctor C).map φ := by
  rw [← id_tensorHom]
  refine (oneClass_tensorOne_companionOne (𝟙 b) φ).symm.trans ?_
  exact congrArg (fun g : (⟨b⟩ : HoCat C) ⟶ ⟨b⟩ => g ⊗ₘ (companionFunctor C).map φ)
    (oneClass_companionOne_id b)

/-- The homotopy category of a dicategory object in symmetric monoidal categories is monoidal under
the tensor products of 0-cells and of 1-cells.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: bdh-conformal-nets-iv p.5 -/
instance monoidal : MonoidalCategory (HoCat C) := .ofTensorHom
  (id_tensorHom_id := fun X Y => oneClass_tensorOne_idOne X.cell Y.cell)
  (id_tensorHom := fun _ _ _ => Quot.ind fun _ => rfl)
  (tensorHom_id := Quot.ind fun _ _ => rfl)
  (tensorHom_comp_tensorHom := Quot.ind fun f => Quot.ind fun g => Quot.ind fun f' =>
    Quot.ind fun g' => (oneClass_tensorOne_hcomp f f' g g').symm)
  (associator_naturality := Quot.ind fun f => Quot.ind fun g => Quot.ind fun h =>
    (hasSquare_associator f g h).commutes)
  (leftUnitor_naturality := Quot.ind fun f => (hasSquare_leftUnitor f).commutes)
  (rightUnitor_naturality := Quot.ind fun f => (hasSquare_rightUnitor f).commutes)
  (pentagon := fun W X Y Z => by
    have := congrArg (companionFunctor C).map
      (MonoidalCategory.pentagon W.cell X.cell Y.cell Z.cell)
    rwa [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      map_companionFunctor_whiskerRight, map_companionFunctor_whiskerLeft] at this)
  (triangle := fun X Y => by
    have := congrArg (companionFunctor C).map (MonoidalCategory.triangle X.cell Y.cell)
    rwa [Functor.map_comp, map_companionFunctor_whiskerRight,
      map_companionFunctor_whiskerLeft] at this)

end StatementNotions.HoCat
