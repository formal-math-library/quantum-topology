import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Transpose

/-!
# Transposition of morphisms, products and points of planes

A morphism of planes gives one of the transposes, whose rows are the columns of the given one,
with the two comparisons exchanged; so do a product of planes and a point of a plane. The rows
of each transpose are the columns of what is transposed, and conversely.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.transpose`: the transposed morphism.
* `BraidedDualizability.BrTensModel.PlaneProduct.transpose`: the transposed product.
* `BraidedDualizability.BrTensModel.PlanePoint.transpose`: the transposed point.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Transpose

variable {C D : Type*} [Category C] [Category D]

/-- A square whose left side is invertible and whose right side is the image of an isomorphism,
read backwards. -/
theorem inv_map_square (G : D ⥤ C) {a b : C} {x y : D} (α : a ≅ b) (β : x ≅ y)
    {M : b ⟶ G.obj y} {N : a ⟶ G.obj x} (w : α.hom ≫ M = N ≫ G.map β.hom) :
    α.inv ≫ N = M ≫ G.map β.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% w, ← G.map_comp, β.hom_inv_id, G.map_id, Category.comp_id]

/-- A square with two invertible opposite sides, read backwards. -/
theorem inv_iso_square {a b x y : C} (α : a ≅ b) (β : x ≅ y) {M : b ⟶ y} {N : a ⟶ x}
    (w : α.hom ≫ M = N ≫ β.hom) : α.inv ≫ N = M ≫ β.inv :=
  inv_map_square (𝟭 C) α β w

end Transpose

open Transpose (inv_map_square inv_iso_square)

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}

namespace PlaneHom

/-- The morphism of the transposed planes. -/
def transpose (F : PlaneHom A B) : PlaneHom A.transpose B.transpose where
  row := F.col
  vμ h h' p q g X Y := (F.row p q g).μ h h' X Y
  vε i p q g := (F.row p q g).ε i
  vequiv i p q g := (F.row p q g).isEquivalence i
  vμ_naturality_left h h' p q g := (F.row p q g).μ_naturality_left h h'
  vμ_naturality_right h h' p q g := (F.row p q g).μ_naturality_right h h'
  vμ_assoc h h' h'' p q g := (F.row p q g).μ_assoc h h' h''
  vμ_lu h p q g := (F.row p q g).μ_lu h
  vμ_ru h p q g := (F.row p q g).μ_ru h
  vμ_comp h h' _ _ _ g g' X Y X' Y' := by
    have := inv_map_square (F.box (g.trans g') (h.trans h'))
      ((B.vprod g g').interchange h h' _ _ _ _) ((A.vprod g g').interchange h h' X X' Y Y')
      ((F.vμ_comp g g' h h' X X' Y Y').trans (Category.assoc _ _ _).symm)
    exact this.trans (Category.assoc _ _ _)
  vμ_unit h h' p := by
    exact inv_map_square (F.box le_rfl (h.trans h')) ((B.vpoint p).compIso h h')
      ((A.vpoint p).compIso h h') ((F.vε_comp p h h').trans (Category.assoc _ _ _).symm)
  vε_comp i _ _ _ g g' := by
    have := inv_map_square (F.box (g.trans g') le_rfl) ((B.vprod g g').unitIso i)
      ((A.vprod g g').unitIso i) (F.vμ_unit g g' i)
    exact this.trans (Category.assoc _ _ _)
  vε_unit i p :=
    inv_map_square (F.box le_rfl le_rfl) ((B.vpoint p).unitIso i) ((A.vpoint p).unitIso i)
      (F.vε_unit p i)

/-- Transposition keeps identities. -/
theorem transpose_id (A : Plane k P Q) : (id A).transpose = id A.transpose := rfl

end PlaneHom

namespace PlaneProduct

/-- The product of the transposed planes. -/
def transpose (Φ : PlaneProduct A B C) :
    PlaneProduct A.transpose B.transpose C.transpose where
  row := Φ.col
  vinterchange h h' p q g := (Φ.row p q g).interchange h h'
  vunitIso i p q g := (Φ.row p q g).unitIso i
  vinterchange_naturality h h' p q g := (Φ.row p q g).interchange_naturality h h'
  vinterchange_assoc h h' h'' p q g := (Φ.row p q g).interchange_assoc h h' h''
  vinterchange_lu h p q g := (Φ.row p q g).interchange_lu h
  vinterchange_ru h p q g := (Φ.row p q g).interchange_ru h
  vinterchange_comp h h' p q r g g' X Y X' Y' Z W Z' W' := by
    have := inv_iso_square ((C.vprod g g').interchange h h' _ _ _ _)
      ((Φ.row p r (g.trans g')).mapIso (h.trans h') ((A.vprod g g').interchange h h' X Z X' Z')
        ((B.vprod g g').interchange h h' Y W Y' W'))
      ((Φ.vinterchange_comp g g' h h' X Y Z W X' Y' Z' W').trans (Category.assoc _ _ _).symm)
    exact this.trans (Category.assoc _ _ _)
  vinterchange_unit h h' p :=
    inv_iso_square ((C.vpoint p).compIso h h')
      ((Φ.row p p le_rfl).mapIso _ ((A.vpoint p).compIso h h') ((B.vpoint p).compIso h h'))
      ((Φ.vunitIso_comp p h h').trans (Category.assoc _ _ _).symm)
  vunitIso_comp i _ _ _ g g' := by
    have := inv_iso_square ((C.vprod g g').unitIso i)
      ((Φ.row _ _ (g.trans g')).mapIso _ ((A.vprod g g').unitIso i) ((B.vprod g g').unitIso i))
      (Φ.vinterchange_unit g g' i)
    exact this.trans (Category.assoc _ _ _)
  vunitIso_unit i p :=
    inv_iso_square ((C.vpoint p).unitIso i)
      ((Φ.row p p le_rfl).mapIso _ ((A.vpoint p).unitIso i) ((B.vpoint p).unitIso i))
      (Φ.vunitIso_unit p i)

/-- Transposing twice gives the product back. -/
theorem heq_transpose_transpose (Φ : PlaneProduct A B C) : HEq Φ.transpose.transpose Φ :=
  heq_of_planes A.transpose_transpose B.transpose_transpose C.transpose_transpose
    (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Transposition commutes with restriction. -/
theorem heq_transpose_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (Φ : PlaneProduct A B C)
    (f : P' →o P) (e : Q' →o Q) : HEq (Φ.restrict f e).transpose (Φ.transpose.restrict e f) :=
  heq_of_planes (A.transpose_restrict f e) (B.transpose_restrict f e) (C.transpose_restrict f e)
    (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

end PlaneProduct

namespace PlanePoint

/-- The point of the transposed plane. -/
def transpose (e : PlanePoint A) : PlanePoint A.transpose where
  row := e.col
  vcompIso h h' p q g := (e.row p q g).compIso h h'
  vunitIso i p q g := (e.row p q g).unitIso i
  vcompIso_assoc h h' h'' p q g := (e.row p q g).compIso_assoc h h' h''
  vcompIso_lu h p q g := (e.row p q g).compIso_lu h
  vcompIso_ru h p q g := (e.row p q g).compIso_ru h
  vcompIso_comp h h' _ _ _ g g' :=
    (Iso.inv_comp_eq _).2 (e.vcompIso_comp g g' h h').symm
  vcompIso_unit h h' p := (Iso.inv_comp_eq _).2 (e.vunitIso_comp p h h').symm
  vunitIso_comp i _ _ _ g g' := (Iso.inv_comp_eq _).2 (e.vcompIso_unit g g' i).symm
  vunitIso_unit i p := (Iso.inv_comp_eq _).2 (e.vunitIso_unit p i).symm

/-- Transposing twice gives the point back. -/
theorem heq_transpose_transpose (e : PlanePoint A) : HEq e.transpose.transpose e :=
  heq_of_plane A.transpose_transpose (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ ↦ HEq.rfl)
    fun _ _ _ _ ↦ HEq.rfl

/-- Transposition commutes with restriction. -/
theorem heq_transpose_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (e : PlanePoint A)
    (f : P' →o P) (f' : Q' →o Q) : HEq (e.restrict f f').transpose (e.transpose.restrict f' f) :=
  heq_of_plane (A.transpose_restrict f f') (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ ↦ HEq.rfl)
    fun _ _ _ _ ↦ HEq.rfl

end PlanePoint

end BraidedDualizability.BrTensModel

end
