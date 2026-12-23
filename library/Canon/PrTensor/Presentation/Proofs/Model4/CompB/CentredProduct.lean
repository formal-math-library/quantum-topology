import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralUnit
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredExchange
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneData

/-!
# Composition and units along the preorder of a centred collage

Composition along the preorder in a centred collage is a product of its rows and the units along
the preorder are points of the rows.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.product`: composition along the preorder.
* `BraidedDualizability.BrTensModel.CentredCollage.point`: the units along the preorder.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

section Units

open Bicategory

variable {W : Type*} [Bicategory W] {a b : W} (U : a ⟶ b)

/-- The composites of a 1-morphism with the units at its ends are associative. -/
theorem unitCompIso_assoc :
    (Bicategory.leftUnitor (𝟙 a)).hom ▷ U ≫ (Bicategory.leftUnitor U).hom =
        (Bicategory.associator (𝟙 a) (𝟙 a) U).hom ≫ 𝟙 a ◁ (Bicategory.leftUnitor U).hom ≫
          (Bicategory.leftUnitor U).hom ∧
      (Bicategory.leftUnitor U).hom ▷ 𝟙 b ≫ (Bicategory.rightUnitor U).hom =
        (Bicategory.associator (𝟙 a) U (𝟙 b)).hom ≫ 𝟙 a ◁ (Bicategory.rightUnitor U).hom ≫
          (Bicategory.leftUnitor U).hom ∧
      (Bicategory.rightUnitor U).hom ▷ 𝟙 b ≫ (Bicategory.rightUnitor U).hom =
        (Bicategory.associator U (𝟙 b) (𝟙 b)).hom ≫ U ◁ (Bicategory.leftUnitor (𝟙 b)).hom ≫
          (Bicategory.rightUnitor U).hom :=
  ⟨by bicategory, by bicategory, by bicategory⟩

/-- The composites of a 1-morphism with the units at its ends are unital. -/
theorem unitCompIso_unit :
    𝟙 (𝟙 a) ▷ U ≫ (Bicategory.leftUnitor U).hom = (Bicategory.leftUnitor U).hom ∧
      U ◁ 𝟙 (𝟙 b) ≫ (Bicategory.rightUnitor U).hom = (Bicategory.rightUnitor U).hom :=
  ⟨by simp, by simp⟩

end Units

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- Composition along the preorder in a centred collage, as a product of rows. -/
def product {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    CollageProduct (M.row p q g) (M.row q r g') (M.row p r (g.trans g')) where
  functor := M.prodFunctor g g'
  cocontinuous_left i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [(tensorProduct A).cocontinuous_left 0 0 le_rfl, M.collage.cocontinuous_left g g',
      (tensorProduct A').cocontinuous_left 0 0 le_rfl]
  cocontinuous_right i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [(tensorProduct A).cocontinuous_right 0 0 le_rfl, M.collage.cocontinuous_right g g',
      (tensorProduct A').cocontinuous_right 0 0 le_rfl]
  interchange h h' := M.prodInterchange g g' h h'
  unitIso := M.prodUnitIso g g'
  interchange_naturality {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (tensorProduct A).interchange_naturality (i := 0) (j := 0) (l := 0) le_rfl le_rfl
    · intro X₁ X₂ f Y₁ Y₂ e X₁' X₂' f' Y₁' Y₂' e'
      exact M.left.leftExchange_naturality g g' f e f' e'
    · intro X₁ X₂ f Y₁ Y₂ e X₁' X₂' f' Y₁' Y₂' e'
      exact M.right.rightExchange_naturality g g' f e f' e'
    · exact (tensorProduct A').interchange_naturality (i := 0) (j := 0) (l := 0) le_rfl le_rfl
  interchange_assoc {i j l o} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases o <;> (try exact absurd h'' (by decide))
    · exact (tensorProduct A).interchange_assoc (i := 0) (j := 0) (l := 0) (p := 0) le_rfl le_rfl
        le_rfl
    · intro (x : A.Obj) (y : A.Obj) (x' : A.Obj) (y' : A.Obj) X Y
      have e := M.left.leftExchange_assoc g g' x y x' y' X Y
      rw [midSwap_braiding] at e
      exact e
    · intro a b X Y c d
      exact M.exchange_assoc g g' a b c d X Y
    · intro X Y (x : A'.Obj) (y : A'.Obj) (x' : A'.Obj) (y' : A'.Obj)
      have e := M.right.rightExchange_assoc g g' X Y x y x' y'
      rw [show (β_ y x').symm.inv = (β_ y x').hom from rfl, midSwap_braiding] at e
      exact e
    · exact (tensorProduct A').interchange_assoc (i := 0) (j := 0) (l := 0) (p := 0) le_rfl le_rfl
        le_rfl
  interchange_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (tensorProduct A).interchange_lu (i := 0) (j := 0) le_rfl
    · exact M.left.leftExchange_unit g g'
    · exact (tensorProduct A').interchange_lu (i := 0) (j := 0) le_rfl
  interchange_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (tensorProduct A).interchange_ru (i := 0) (j := 0) le_rfl
    · exact M.right.rightExchange_unit g g'
    · exact (tensorProduct A').interchange_ru (i := 0) (j := 0) le_rfl

/-- The units along the preorder in a centred collage, as a point of a row. -/
def point (p : Q) : CollagePoint (M.row p p le_rfl) where
  cell := M.pointCell p
  compIso h h' := M.pointCompIso p h h'
  unitIso := M.pointUnitIso p
  compIso_assoc {i j l o} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases o <;> (try exact absurd h'' (by decide))
    · exact (tensorPoint A).compIso_assoc (i := 0) (j := 0) (l := 0) (p := 0) le_rfl le_rfl le_rfl
    · exact (unitCompIso_assoc (cellArrow (B := M.row p p le_rfl) (p := 0) (q := 1)
        (g := Fin.zero_le _) (M.collage.unit p))).1
    · exact (unitCompIso_assoc (cellArrow (B := M.row p p le_rfl) (p := 0) (q := 1)
        (g := Fin.zero_le _) (M.collage.unit p))).2.1
    · exact (unitCompIso_assoc (cellArrow (B := M.row p p le_rfl) (p := 0) (q := 1)
        (g := Fin.zero_le _) (M.collage.unit p))).2.2
    · exact (tensorPoint A').compIso_assoc (i := 0) (j := 0) (l := 0) (p := 0) le_rfl le_rfl le_rfl
  compIso_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (tensorPoint A).compIso_lu (i := 0) (j := 0) le_rfl
    · exact (unitCompIso_unit (cellArrow (B := M.row p p le_rfl) (p := 0) (q := 1)
        (g := Fin.zero_le _) (M.collage.unit p))).1
    · exact (tensorPoint A').compIso_lu (i := 0) (j := 0) le_rfl
  compIso_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (tensorPoint A).compIso_ru (i := 0) (j := 0) le_rfl
    · exact (unitCompIso_unit (cellArrow (B := M.row p p le_rfl) (p := 0) (q := 1)
        (g := Fin.zero_le _) (M.collage.unit p))).2
    · exact (tensorPoint A').compIso_ru (i := 0) (j := 0) le_rfl

end CentredCollage

end BraidedDualizability.BrTensModel

end
