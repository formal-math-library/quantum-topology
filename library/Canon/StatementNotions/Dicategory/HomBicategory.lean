/-
The bicategory of morphisms between two 0-cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TwoCells
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategories of morphisms of a dicategory object

A dicategory object has an associated tricategory. Its morphisms from a 0-cell to another form a
bicategory: 1-cells, 2-cells between them, composed vertically, and morphisms of 2-cells over
identities.

## Main definitions

* `StatementNotions.HomBicategory C a b`: the 1-morphisms from `a` to `b`, the objects of the
  bicategory `StatementNotions.HomBicategory.bicategory`.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults

namespace StatementNotions

variable {K : ConcreteTwoCategory.{u, v}}

/-- The 0-cells of a dicategory object. -/
abbrev ZeroCell (C : Dicategory K) : Type u := C.C₀.carrier

/-- The 1-morphisms from `a` to `b` in the tricategory of a dicategory object `C`, as the objects of
the bicategory `StatementNotions.HomBicategory.bicategory`: its 1-morphisms are the 2-morphisms of
`C` between them and its 2-morphisms are the 3-morphisms of `C`.

See more: bdh-conformal-nets-iv p.5 -/
def HomBicategory (C : Dicategory K) (a b : ZeroCell C) : Type u := C.OneCell a b

namespace HomBicategory

variable {C : Dicategory K} {a b : ZeroCell C}

/-- The 2-morphisms of `C` from `D` to `E`. -/
abbrev Hom (D E : HomBicategory C a b) : Type u := C.TwoCell D.1 E.1

attribute [local instance] TwoCell.category

open TwoCell

/-- The bicategory of morphisms between two 0-cells of a dicategory object. Composition of its
1-morphisms is vertical composition, first argument on top; the associator and the unitors are the
vertical ones of the dicategory object.

See more: bdh-conformal-nets-iv p.5 -/
instance bicategory : Bicategory.{v, u} (HomBicategory C a b) where
  Hom := Hom
  id D := idCell D.1
  comp h k := vcomp h k
  whiskerLeft h _ _ g := vcompMap (𝟙 h) g
  whiskerRight f k := vcompMap f (𝟙 k)
  associator h k l := vassoc h k l
  leftUnitor h := topId h
  rightUnitor h := bottomId h
  whiskerLeft_id h k := vcompMap_id h k
  whiskerLeft_comp h _ _ _ f g := by rw [← vcompMap_comp, Category.id_comp]
  id_whiskerLeft f := by
    rw [← Category.assoc, ← topId_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  comp_whiskerLeft f g _ _ η := by
    rw [← Category.assoc, ← vassoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      vcompMap_id]
  id_whiskerRight h k := vcompMap_id h k
  comp_whiskerRight f g k := by rw [← vcompMap_comp, Category.id_comp]
  whiskerRight_id f := by
    rw [← Category.assoc, ← bottomId_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  whiskerRight_comp f k l := by rw [← vcompMap_id, vassoc_naturality, Iso.inv_hom_id_assoc]
  whisker_assoc h _ _ f k := by
    rw [← Category.assoc, ← vassoc_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  whisker_exchange f g := by
    rw [← vcompMap_comp, ← vcompMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  pentagon h k l m := vassoc_pentagon h k l m
  triangle h k := vassoc_triangle h k

end HomBicategory

end StatementNotions
