import Canon.PrTensor.Presentation.Proofs.Model.CopowerProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Products of planes with the factors exchanged

A product of planes with its two factors exchanged is a product, on every row and on every column
the exchanged product of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneProduct.flip`: the exchanged product.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] {A B C : Plane k P Q}

/-- An exchanged product of collages multiplies morphisms in the exchanged order. -/
theorem collageProduct_flip_map {A B C : Collage k P} (Φ : CollageProduct A B C) {i j : P}
    (h : i ≤ j) {Y Y' : B.Cell i j h} (f : Y ⟶ Y') {X X' : A.Cell i j h} (g : X ⟶ X') :
    Φ.flip.map h f g = Φ.map h g f :=
  bimap_flip _ _ _

namespace PlaneProduct

variable (Φ : PlaneProduct A B C)

/-- A product of planes with its two factors exchanged. -/
def flip : PlaneProduct B A C where
  row p q g := (Φ.row p q g).flip
  vinterchange g g' _ _ h Y X Y' X' := Φ.vinterchange g g' h X Y X' Y'
  vunitIso p _ _ h := Φ.vunitIso p h
  vinterchange_naturality g g' _ _ h _ _ f _ _ e _ _ f' _ _ e' := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_naturality g g' h e f e' f'
  vinterchange_assoc g g' g'' _ _ h X Y X' Y' X'' Y'' := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_assoc g g' g'' h Y X Y' X' Y'' X''
  vinterchange_lu g _ _ h X Y := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_lu g h Y X
  vinterchange_ru g _ _ h X Y := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_ru g h Y X
  vinterchange_comp g g' _ _ _ h h' X Y X' Y' Z W Z' W' := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_comp g g' h h' Y X Y' X' W Z W' Z'
  vinterchange_unit g g' i := by
    simp only [collageProduct_flip_map]
    exact Φ.vinterchange_unit g g' i
  vunitIso_comp p _ _ _ h h' := by
    simp only [collageProduct_flip_map]
    exact Φ.vunitIso_comp p h h'
  vunitIso_unit p i := by
    simp only [collageProduct_flip_map]
    exact Φ.vunitIso_unit p i

end PlaneProduct

end BraidedDualizability.BrTensModel

end
