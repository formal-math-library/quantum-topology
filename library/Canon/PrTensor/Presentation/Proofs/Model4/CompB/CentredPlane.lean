import Canon.PrTensor.Presentation.Proofs.Model.UnitData
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas

/-!
# The plane of a centred collage

A centred collage on `Q` of two braided categories is a plane on an edge and `Q`: its rows are
bimodule categories of the two categories, and its columns are the constant collages of the two
categories and the collage itself. It is Morita when the collage is, and it commutes with
restriction along `Q`.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.toPlane`: the plane of a centred collage.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.isMorita_toPlane`: it is Morita when the
  collage is.
* `BraidedDualizability.BrTensModel.CentredCollage.toPlane_restrict`: it commutes with
  restriction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- Restriction of a collage along the identity changes nothing. -/
theorem collage_restrict_id {P : Type} [Preorder P] (B : Collage k P) :
    B.restrict OrderHom.id = B :=
  rfl

/-- Restriction of a product of collages along the identity changes nothing. -/
theorem product_restrict_id {P : Type} [Preorder P] {B B' C : Collage k P}
    (Φ : CollageProduct B B' C) : HEq (Φ.restrict OrderHom.id) Φ :=
  HEq.rfl

/-- Restriction of a point of a collage along the identity changes nothing. -/
theorem point_restrict_id {P : Type} [Preorder P] {B : Collage k P}
    (e : CollagePoint B) : HEq (e.restrict OrderHom.id) e :=
  HEq.rfl

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- The plane of a centred collage: on the two vertices of the edge the constant planes of the
acting categories, on the edge the collage, with the exchanges of the central systems. -/
def toPlane : Plane k (Fin 2) Q where
  row := M.row
  vprod := M.product
  vpoint := M.point
  vassoc g g' g'' := M.planeAssoc g g' g''
  vassoc_naturality_left g g' g'' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun {X X'} f Y Z ↦ associator_naturality_left (C := A.Obj) f Y Z
    · exact M.collage.assoc_naturality_left g g' g''
    · exact fun {X X'} f Y Z ↦ associator_naturality_left (C := A'.Obj) f Y Z
  vassoc_naturality_middle g g' g'' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun X {Y Y'} f Z ↦ associator_naturality_middle (C := A.Obj) X f Z
    · exact M.collage.assoc_naturality_middle g g' g''
    · exact fun X {Y Y'} f Z ↦ associator_naturality_middle (C := A'.Obj) X f Z
  vassoc_naturality_right g g' g'' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun X Y {Z Z'} f ↦ associator_naturality_right (C := A.Obj) X Y f
    · exact M.collage.assoc_naturality_right g g' g''
    · exact fun X Y {Z Z'} f ↦ associator_naturality_right (C := A'.Obj) X Y f
  vleftUnitor g := M.planeLeftUnitor g
  vrightUnitor g := M.planeRightUnitor g
  vpentagon g g' g'' e i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun W X Y Z ↦ MonoidalCategory.pentagon (C := A.Obj) W X Y Z
    · exact M.collage.pentagon g g' g'' e
    · exact fun W X Y Z ↦ MonoidalCategory.pentagon (C := A'.Obj) W X Y Z
  vtriangle g g' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact fun X Y ↦ MonoidalCategory.triangle (C := A.Obj) X Y
    · exact M.collage.triangle g g'
    · exact fun X Y ↦ MonoidalCategory.triangle (C := A'.Obj) X Y
  vassoc_comp g g' g'' i j l h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (braidedPlane A (Fin 1)).vassoc_comp (p := 0) (q := 0) (r := 0) (s := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl le_rfl le_rfl
    · intro x y z X Y Z
      have e := M.left.leftExchange_regroup g g' g'' x y z X Y Z
      rw [← M.collage.mulHom_id_right, ← M.collage.mulHom_id_left g] at e
      exact e
    · intro X Y Z x y z
      have e := M.right.rightExchange_regroup g g' g'' X Y Z x y z
      rw [← M.collage.mulHom_id_right (g.trans g'), ← M.collage.mulHom_id_left g] at e
      exact e
    · exact (braidedPlane A' (Fin 1)).vassoc_comp (p := 0) (q := 0) (r := 0) (s := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl le_rfl le_rfl
  vassoc_unit g g' g'' i := by
    fin_cases i
    · exact (braidedPlane A (Fin 1)).vassoc_unit (p := 0) (q := 0) (r := 0) (s := 0) le_rfl le_rfl
        le_rfl 0
    · exact (braidedPlane A' (Fin 1)).vassoc_unit (p := 0) (q := 0) (r := 0) (s := 0) le_rfl le_rfl
        le_rfl 0
  vleftUnitor_comp g i j l h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (braidedPlane A (Fin 1)).vleftUnitor_comp (p := 0) (q := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl
    · intro a X
      have e := M.left.leftExchange_leftUnitor g a X
      rw [← M.collage.mulHom_id_right le_rfl g] at e
      exact e
    · intro X b
      have e := M.right.rightExchange_leftUnitor g X b
      rw [← M.collage.mulHom_id_right le_rfl g] at e
      exact e
    · exact (braidedPlane A' (Fin 1)).vleftUnitor_comp (p := 0) (q := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl
  vrightUnitor_comp g i j l h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (braidedPlane A (Fin 1)).vrightUnitor_comp (p := 0) (q := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl
    · intro a X
      have e := M.left.leftExchange_rightUnitor g a X
      rw [← M.collage.mulHom_id_left g le_rfl] at e
      exact e
    · intro X b
      have e := M.right.rightExchange_rightUnitor g X b
      rw [← M.collage.mulHom_id_left g le_rfl] at e
      exact e
    · exact (braidedPlane A' (Fin 1)).vrightUnitor_comp (p := 0) (q := 0) (i := 0)
        (j := 0) (l := 0) le_rfl le_rfl le_rfl
  vleftUnitor_unit g i := by
    fin_cases i
    · exact (braidedPlane A (Fin 1)).vleftUnitor_unit (p := 0) (q := 0) le_rfl 0
    · exact (braidedPlane A' (Fin 1)).vleftUnitor_unit (p := 0) (q := 0) le_rfl 0
  vrightUnitor_unit g i := by
    fin_cases i
    · exact (braidedPlane A (Fin 1)).vrightUnitor_unit (p := 0) (q := 0) le_rfl 0
    · exact (braidedPlane A' (Fin 1)).vrightUnitor_unit (p := 0) (q := 0) le_rfl 0

/-- The plane of a Morita centred collage is Morita. -/
theorem isMorita_toPlane (hM : M.collage.IsMoritaDiagram) : M.toPlane.IsMorita where
  row p q g := Collage.isMoritaDiagram_of_ne _ fun {i j l} h h' hij hjl ↦ by
    exfalso
    have := Fin.lt_def.mp (lt_of_le_of_ne h hij)
    have := Fin.lt_def.mp (lt_of_le_of_ne h' hjl)
    omega
  col i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact ⟨fun {_ _ _} _ _ ↦
        (Collage.point A).isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩
    · exact ⟨fun {_ _ _} h h' ↦ hM.universal h h'⟩
    · exact ⟨fun {_ _ _} _ _ ↦
        (Collage.point A').isBalancedDeligneKellyProduct_balanced_left (i := 0) (j := 0) le_rfl⟩

/-- The products of a restriction are those at the images of the points. -/
theorem product_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) {p q r : Q'} (g : p ≤ q)
    (g' : q ≤ r) :
    (M.restrict f).product g g' = M.product (f.monotone g) (f.monotone g') :=
  CollageProduct.ext_of_heq rfl (fun {_ _ _} _ _ _ _ _ _ ↦ HEq.rfl) fun _ ↦ HEq.rfl

/-- The units of a restriction are those at the images of the points. -/
theorem point_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (p : Q') :
    (M.restrict f).point p = M.point (f p) :=
  rfl

/-- The plane of a restriction is the restriction of the plane. -/
theorem toPlane_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) :
    (M.restrict f).toPlane = M.toPlane.restrict OrderHom.id f :=
  Plane.ext_of_heq (fun p q g ↦ (M.row_restrict f p q g).trans (collage_restrict_id _).symm)
    (fun g g' ↦ (heq_of_eq (M.product_restrict f g g')).trans (product_restrict_id _).symm)
    (fun p ↦ (heq_of_eq (M.point_restrict f p)).trans (point_restrict_id _).symm)
    (by intros; exact HEq.rfl) (by intros; exact HEq.rfl) (by intros; exact HEq.rfl)

end CentredCollage

end BraidedDualizability.BrTensModel

end
