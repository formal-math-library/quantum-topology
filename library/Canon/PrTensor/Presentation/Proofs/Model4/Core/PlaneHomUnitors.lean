import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon

/-!
# Associativity and unit icons of morphisms of planes

Composition of morphisms of planes is strict; the icons with identity components that witness this
are natural in the morphisms.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.assocIso`: associativity.
* `BraidedDualizability.BrTensModel.PlaneHom.idCompIso`,
  `BraidedDualizability.BrTensModel.PlaneHom.compIdIso`: the units.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C D : Plane k P Q}

namespace PlaneHom

/-- Composition of morphisms is associative, by an icon with identity components. -/
def assocIso (F : PlaneHom A B) (G : PlaneHom B C) (H : PlaneHom C D) :
    (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).hom
          μ_comm := by simp [PlaneHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, CollageHom.comp] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, box, CollageHom.comp]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, box, CollageHom.comp] }
  inv :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).inv
          μ_comm := by simp [PlaneHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, CollageHom.comp] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, box, CollageHom.comp]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, box, CollageHom.comp] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

/-- The identity is a unit on the left, by an icon with identity components. -/
def idCompIso (F : PlaneHom A B) : (PlaneHom.id A).comp F ≅ F where
  hom :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.leftUnitor _).hom
          μ_comm := by
            simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id] }
  inv :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.leftUnitor _).inv
          μ_comm := by
            simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

/-- The identity is a unit on the right, by an icon with identity components. -/
def compIdIso (F : PlaneHom A B) : F.comp (PlaneHom.id B) ≅ F where
  hom :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.rightUnitor _).hom
          μ_comm := by
            simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id] }
  inv :=
    { app := fun p q g ↦
        { app := fun i j h ↦ (Functor.rightUnitor _).inv
          μ_comm := by
            simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id, Collage.mulLeft,
              Collage.mulRight]
          ε_comm := by simp [PlaneHom.comp, PlaneHom.id, CollageHom.comp, CollageHom.id] }
      vμ_comm := by
        intro p q r g g' i j h X Y
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id]
      vε_comm := by
        intro p i j h
        simp [PlaneHom.comp, PlaneHom.id, box, CollageHom.comp, CollageHom.id] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

/-- The associativity icon is natural. -/
theorem assocIso_naturality {F F' : PlaneHom A B} {G G' : PlaneHom B C} {H H' : PlaneHom C D}
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') :
    hcomp (hcomp a b) c ≫ (assocIso F' G' H').hom =
      (assocIso F G H).hom ≫ hcomp a (hcomp b c) :=
  hom_ext_cell fun g i j h X ↦ by
    change (_ ≫ (H'.box g h).map (_ ≫ (G'.box g h).map _)) ≫ 𝟙 _ =
      𝟙 _ ≫ (_ ≫ (H'.box g h).map _) ≫ (H'.box g h).map ((G'.box g h).map _)
    erw [Category.comp_id, Category.id_comp, Functor.map_comp, Category.assoc]
    rfl

/-- The left unit icon is natural. -/
theorem idCompIso_naturality {F F' : PlaneHom A B} (a : F ⟶ F') :
    hcomp (𝟙 (PlaneHom.id A)) a ≫ (idCompIso F').hom = (idCompIso F).hom ≫ a :=
  hom_ext_cell fun g i j h X ↦ by
    change (_ ≫ (F'.box g h).map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp]
    rfl

/-- The right unit icon is natural. -/
theorem compIdIso_naturality {F F' : PlaneHom A B} (a : F ⟶ F') :
    hcomp a (𝟙 (PlaneHom.id B)) ≫ (compIdIso F').hom = (compIdIso F).hom ≫ a :=
  hom_ext_cell fun g i j h X ↦ by
    change (𝟙 _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]

end PlaneHom

end BraidedDualizability.BrTensModel

end
