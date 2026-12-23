/-
The homotopy category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Equivalent

/-!
# The homotopy category of a dicategory object

The 1-morphisms of a dicategory object, up to equivalence, compose to a category.

## Main definitions

* `StatementNotions.HoCat C`: the homotopy category of a dicategory object `C`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults

namespace StatementNotions

variable {K : ConcreteTwoCategory.{u, v}}

/-- The homotopy category of a dicategory object `C`: its objects are the 0-cells of `C`, and the
morphisms from `a` to `b` are the equivalence classes of objects of the bicategory of 1-, 2- and
3-cells from `a` to `b`.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: bdh-conformal-nets-iv p.5 -/
structure HoCat (C : Dicategory K) where
  /-- The 0-cell. -/
  cell : C.C₀.carrier

namespace HoCat

open HomBicategory

variable {C : Dicategory K}

/-- The morphisms of the homotopy category compose as the 1-cells do.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: bdh-conformal-nets-iv p.5 -/
instance category : Category.{u} (HoCat C) where
  Hom a b := Pi0 (HomBicategory C a.cell b.cell)
  id a := .mk (idOne C a.cell)
  comp := Quot.map₂ hcomp equivalent_hcomp_left equivalent_hcomp_right
  id_comp := Quot.ind fun D => Quot.sound (equivalent_idOne_hcomp D)
  comp_id := Quot.ind fun D => Quot.sound (equivalent_hcomp_idOne D)
  assoc := Quot.ind fun D => Quot.ind fun E => Quot.ind fun F =>
    Quot.sound (equivalent_hcomp_assoc D E F)

/-- The class of a 1-morphism. -/
def oneClass {a b : C.C₀.carrier} (D : HomBicategory C a b) : (⟨a⟩ : HoCat C) ⟶ ⟨b⟩ :=
  Quot.mk _ D

end HoCat

end StatementNotions
