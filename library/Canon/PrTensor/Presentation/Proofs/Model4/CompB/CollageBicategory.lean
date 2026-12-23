import Canon.PrTensor.Presentation.Proofs.Model.Collage
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of a collage

The points of a collage are the objects of a bicategory whose 1-morphisms from `i` to `j` are the
cells over `i ≤ j`, with the composition of the collage. It lets the coherence tactics of
bicategories work on cells of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.CollagePoints`: the points of a collage, as objects.
* `BraidedDualizability.BrTensModel.CollageArrow`: a cell as a 1-morphism.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- The points of a collage, as the objects of its bicategory. -/
structure CollagePoints (B : Collage k Q) where
  /-- The underlying point. -/
  point : Q

/-- A 1-morphism of the bicategory of a collage: two comparable points and a cell over them. -/
structure CollageArrow (B : Collage k Q) (i j : CollagePoints B) where
  /-- The points are in order. -/
  le : i.point ≤ j.point
  /-- The cell. -/
  cell : B.Cell i.point j.point le

namespace CollageArrow

variable {B : Collage k Q}

instance category (i j : CollagePoints B) : Category (CollageArrow B i j) where
  Hom f g := f.cell ⟶ g.cell
  id f := 𝟙 f.cell
  comp α β := α ≫ β

end CollageArrow

instance CollagePoints.bicategory (B : Collage k Q) : Bicategory (CollagePoints B) where
  Hom := CollageArrow B
  homCategory := CollageArrow.category
  id i := ⟨le_rfl, B.unit i.point⟩
  comp f g := ⟨f.le.trans g.le, B.mul f.le g.le f.cell g.cell⟩
  whiskerLeft {_ _ _} f {g h} α := B.mulLeft f.le g.le f.cell α
  whiskerRight {_ _ _ f g} α h := B.mulRight f.le h.le α h.cell
  associator f g h :=
    { hom := (B.assoc f.le g.le h.le f.cell g.cell h.cell).hom
      inv := (B.assoc f.le g.le h.le f.cell g.cell h.cell).inv
      hom_inv_id := (B.assoc f.le g.le h.le f.cell g.cell h.cell).hom_inv_id
      inv_hom_id := (B.assoc f.le g.le h.le f.cell g.cell h.cell).inv_hom_id }
  leftUnitor f :=
    { hom := (B.lu f.le f.cell).hom
      inv := (B.lu f.le f.cell).inv
      hom_inv_id := (B.lu f.le f.cell).hom_inv_id
      inv_hom_id := (B.lu f.le f.cell).inv_hom_id }
  rightUnitor f :=
    { hom := (B.ru f.le f.cell).hom
      inv := (B.ru f.le f.cell).inv
      hom_inv_id := (B.ru f.le f.cell).hom_inv_id
      inv_hom_id := (B.ru f.le f.cell).inv_hom_id }
  whiskerLeft_id f g := ((B.comp f.le g.le).obj f.cell).map_id g.cell
  whiskerLeft_comp {_ _ _} f {g _ _} α β := ((B.comp f.le g.le).obj f.cell).map_comp α β
  id_whiskerLeft {_ _ f g} α := by
    change B.mulLeft le_rfl f.le (B.unit _) α = (B.lu f.le f.cell).hom ≫ α ≫ (B.lu g.le g.cell).inv
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact B.lu_naturality f.le α
  comp_whiskerLeft {_ _ _ _} f g {h h'} α := by
    change B.mulLeft (f.le.trans g.le) h.le (B.mul f.le g.le f.cell g.cell) α =
      (B.assoc f.le g.le h.le f.cell g.cell h.cell).hom ≫
        B.mulLeft f.le (g.le.trans h.le) f.cell (B.mulLeft g.le h.le g.cell α) ≫
          (B.assoc f.le g.le h'.le f.cell g.cell h'.cell).inv
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact B.assoc_naturality_right f.le g.le h.le f.cell g.cell α
  id_whiskerRight f g :=
    (NatTrans.congr_app ((B.comp f.le g.le).map_id f.cell) g.cell).trans rfl
  comp_whiskerRight {_ _ _ f f' f''} α β g :=
    (NatTrans.congr_app ((B.comp f.le g.le).map_comp α β) g.cell).trans rfl
  whiskerRight_id {_ _ f g} α := by
    change B.mulRight f.le le_rfl α (B.unit _) = (B.ru f.le f.cell).hom ≫ α ≫ (B.ru g.le g.cell).inv
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact B.ru_naturality f.le α
  whiskerRight_comp {_ _ _ _ f f'} α g h := by
    change B.mulRight f.le (g.le.trans h.le) α (B.mul g.le h.le g.cell h.cell) =
      (B.assoc f.le g.le h.le f.cell g.cell h.cell).inv ≫
        B.mulRight (f.le.trans g.le) h.le (B.mulRight f.le g.le α g.cell) h.cell ≫
          (B.assoc f'.le g.le h.le f'.cell g.cell h.cell).hom
    rw [Iso.eq_inv_comp]
    exact (B.assoc_naturality_left f.le g.le h.le α g.cell h.cell).symm
  whisker_assoc {_ _ _ _} f {g g'} α h := by
    change B.mulRight (f.le.trans g.le) h.le (B.mulLeft f.le g.le f.cell α) h.cell =
      (B.assoc f.le g.le h.le f.cell g.cell h.cell).hom ≫
        B.mulLeft f.le (g.le.trans h.le) f.cell (B.mulRight g.le h.le α h.cell) ≫
          (B.assoc f.le g'.le h.le f.cell g'.cell h.cell).inv
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact B.assoc_naturality_middle f.le g.le h.le f.cell α h.cell
  whisker_exchange {_ _ _ f g h i} η θ := B.exchange f.le h.le η θ
  pentagon f g h i := B.pentagon f.le g.le h.le i.le f.cell g.cell h.cell i.cell
  triangle f g := B.triangle f.le g.le f.cell g.cell

end BraidedDualizability.BrTensModel

end
