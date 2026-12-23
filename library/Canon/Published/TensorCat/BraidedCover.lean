/-
The braiding of the pivotal cover of a braided fusion category.
-/
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.TensorCat.PivotalCover

/-!
# The braided pivotal cover

The pivotal cover (spherical extension) of a fusion category `C` has as objects the pairs `(V, ψ)`
of an object `V` of `C` and an isomorphism `ψ : V ≅ Vᘁᘁ` whose square is the canonical isomorphism
with the fourth dual. If `C` is braided, the double dual respects the braiding, so the braiding
`V ⊗ W ≅ W ⊗ V` of `C` is a morphism of the cover from `(V, ψ) ⊗ (W, φ)` to `(W, φ) ⊗ (V, ψ)`: the
cover is a braided category, and the forgetful functor to `C` is braided.

* `Published.TensorCat.braidedPivotalCover k C` is this braided structure.
-/

universe w v u

namespace Published.TensorCat

open CategoryTheory MonoidalCategory _root_.TensorCat

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The double dual respects the braiding: the double dual of the braiding of `X` and `Y`, read
through the comparisons `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ`, is the braiding of `Xᘁᘁ` and `Yᘁᘁ`. -/
theorem doubleDual_braiding (X Y : C) :
    (((β_ X Y).hom)ᘁ)ᘁ ≫ doubleDualTensorHom Y X =
      doubleDualTensorHom X Y ≫ (β_ ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)).hom := by
  have h : doubleMate (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) (Y ⊗ X)
      ((Xᘁ : C) ⊗ (Yᘁ : C)) (((Yᘁ : C)ᘁ : C) ⊗ ((Xᘁ : C)ᘁ : C)) (β_ X Y).hom =
      (β_ ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)).hom := by
    unfold doubleMate
    rw [Pivotal.rightMate_braiding, Pivotal.rightMate_braiding]
  rw [doubleDualTensorHom_eq_doubleMate, doubleDualTensorHom_eq_doubleMate, ← h,
    ← doubleMate_chosen (β_ X Y).hom, ← doubleMate_comp, ← doubleMate_comp, Category.comp_id,
    Category.id_comp]

/-- The braiding intertwines the morphisms `X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` and `Y ⊗ X ⟶ (Y ⊗ X)ᘁᘁ` made of
`a ⊗ b` and `b ⊗ a`. -/
theorem braiding_comp_tensorHom_comp_inv_doubleDualTensorHom {X Y : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C))
    (b : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    (β_ X Y).hom ≫ (b ⊗ₘ a) ≫ inv (doubleDualTensorHom Y X) =
      ((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ≫ (((β_ X Y).hom)ᘁ)ᘁ := by
  rw [← cancel_mono (doubleDualTensorHom Y X)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [doubleDual_braiding, IsIso.inv_hom_id_assoc, BraidedCategory.braiding_naturality]

variable [Preadditive C] {g : canonicalFourthDual.Family C}

/-- The braiding of the underlying objects is a morphism of the pivotal cover. -/
theorem braiding_comp_iso (X Y : PivotalCover.Obj g) :
    (β_ X.obj Y.obj).hom ≫ (PivotalCover.Obj.tensorObj Y X).iso.hom =
      (PivotalCover.Obj.tensorObj X Y).iso.hom ≫ (((β_ X.obj Y.obj).hom)ᘁ)ᘁ :=
  braiding_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso.hom Y.iso.hom

/-- The braiding of two objects of the pivotal cover formed with a family `g` of isomorphisms with
the fourth dual: the braiding of the underlying objects. -/
noncomputable def coverBraiding (X Y : PivotalCover.Obj g) : X ⊗ Y ≅ Y ⊗ X where
  hom := ⟨(β_ X.obj Y.obj).hom, braiding_comp_iso X Y⟩
  inv := ⟨(β_ X.obj Y.obj).inv,
    inv_comp_eq_comp_doubleDual_inv (β_ X.obj Y.obj) (braiding_comp_iso X Y)⟩
  hom_inv_id := Subtype.ext (β_ X.obj Y.obj).hom_inv_id
  inv_hom_id := Subtype.ext (β_ X.obj Y.obj).inv_hom_id

end

/-- The *braided structure of the pivotal cover* (spherical extension) of a braided fusion category
`C` over an algebraically closed field: the braiding of `(V, ψ)` and `(W, φ)` is the braiding of `V`
and `W` in `C`, which is a morphism of the cover from `(V, ψ) ⊗ (W, φ)` to `(W, φ) ⊗ (V, ψ)`.

See more: dgno-braided-fusion-i p.39
See more: dgno-braided-fusion-i p.10 -/
@[reducible]
noncomputable def braidedPivotalCover (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] [BraidedCategory C] : BraidedCategory (PivotalCover k C).1 where
  braiding := coverBraiding (g := canonicalFourthDual.family k C)
  braiding_naturality_right X _ _ f :=
    Subtype.ext (BraidedCategory.braiding_naturality_right X.obj f.1)
  braiding_naturality_left f Z := Subtype.ext (BraidedCategory.braiding_naturality_left f.1 Z.obj)
  hexagon_forward X Y Z := Subtype.ext (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := Subtype.ext (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

end Published.TensorCat
