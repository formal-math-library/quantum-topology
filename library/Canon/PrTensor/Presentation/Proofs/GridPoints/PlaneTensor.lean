import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints

/-!
# Products of points of planes

A product of planes sends a point of each of the two factors to a point of the product.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneProduct.point`: the product of two points.
* `BraidedDualizability.BrTensModel.PlaneProduct.pointMap`: the product of two morphisms of points.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel.PlaneProduct

open TensModel
open PlanePoint (Hom)

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}
  (Φ : PlaneProduct A B C)

attribute [reassoc] vinterchange_naturality vinterchange_comp vinterchange_unit vunitIso_comp
  vunitIso_unit PlanePoint.vcompIso_comp PlanePoint.vcompIso_unit PlanePoint.vunitIso_comp
  PlanePoint.vunitIso_unit

/-- The product of two identities is an identity. -/
theorem map_id {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : B.Cell i j h p q g) : Φ.map g h (𝟙 X) (𝟙 Y) = 𝟙 (Φ.obj g h X Y) :=
  (Φ.row p q g).map_id h X Y

/-- The product respects composition. -/
@[reassoc]
theorem map_comp {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' X'' : A.Cell i j h p q g}
    (f : X ⟶ X') (f' : X' ⟶ X'') {Y Y' Y'' : B.Cell i j h p q g} (e : Y ⟶ Y') (e' : Y' ⟶ Y'') :
    Φ.map g h f e ≫ Φ.map g h f' e' = Φ.map g h (f ≫ f') (e ≫ e') :=
  (Φ.row p q g).map_comp h f f' e e'

/-- A product with a composite on the left, the other factor in the first step. -/
@[reassoc]
theorem map_comp_left {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' X'' : A.Cell i j h p q g}
    {Y Y' : B.Cell i j h p q g} (f : X ⟶ X') (f' : X' ⟶ X'') (e : Y ⟶ Y') :
    Φ.map g h (f ≫ f') e = Φ.map g h f e ≫ Φ.map g h f' (𝟙 Y') := by
  rw [map_comp, Category.comp_id]

/-- A product with a composite on the right, the other factor in the first step. -/
@[reassoc]
theorem map_comp_right {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : A.Cell i j h p q g}
    {Y Y' Y'' : B.Cell i j h p q g} (f : X ⟶ X') (e : Y ⟶ Y') (e' : Y' ⟶ Y'') :
    Φ.map g h f (e ≫ e') = Φ.map g h f e ≫ Φ.map g h (𝟙 X') e' := by
  rw [map_comp, Category.comp_id]

/-- The product of two points of planes. -/
def point (x : PlanePoint A) (y : PlanePoint B) : PlanePoint C where
  row p q g := (Φ.row p q g).point (x.row p q g) (y.row p q g)
  vcompIso g g' i j h := ((Φ.col i j h).point (x.col i j h) (y.col i j h)).compIso g g'
  vunitIso p i j h := ((Φ.col i j h).point (x.col i j h) (y.col i j h)).unitIso p
  vcompIso_assoc g g' g'' i j h :=
    ((Φ.col i j h).point (x.col i j h) (y.col i j h)).compIso_assoc g g' g''
  vcompIso_lu g i j h := ((Φ.col i j h).point (x.col i j h) (y.col i j h)).compIso_lu g
  vcompIso_ru g i j h := ((Φ.col i j h).point (x.col i j h) (y.col i j h)).compIso_ru g
  vcompIso_comp {p q r} g g' {i j l} h h' := by
    change ((C.vprod g g').interchange h h' _ _ _ _).hom ≫
        (C.vprod g g').map (h.trans h')
          (((Φ.row p q g).interchange h h' _ _ _ _).hom ≫
            (Φ.row p q g).map _ ((x.row p q g).compIso h h').hom ((y.row p q g).compIso h h').hom)
          (((Φ.row q r g').interchange h h' _ _ _ _).hom ≫
            (Φ.row q r g').map _ ((x.row q r g').compIso h h').hom
              ((y.row q r g').compIso h h').hom) ≫
          (Φ.vinterchange g g' (h.trans h') _ _ _ _).hom ≫
            (Φ.row p r (g.trans g')).map _ (x.vcompIso g g' (h.trans h')).hom
              (y.vcompIso g g' (h.trans h')).hom =
      (C.row p r (g.trans g')).mulHom h h'
          ((Φ.vinterchange g g' h _ _ _ _).hom ≫
            (Φ.row p r (g.trans g')).map _ (x.vcompIso g g' h).hom (y.vcompIso g g' h).hom)
          ((Φ.vinterchange g g' h' _ _ _ _).hom ≫
            (Φ.row p r (g.trans g')).map _ (x.vcompIso g g' h').hom (y.vcompIso g g' h').hom) ≫
        ((Φ.row p r (g.trans g')).interchange h h' _ _ _ _).hom ≫
          (Φ.row p r (g.trans g')).map _ ((x.row p r (g.trans g')).compIso h h').hom
            ((y.row p r (g.trans g')).compIso h h').hom
    rw [← CollageProduct.map_comp, Category.assoc, vinterchange_naturality_assoc,
      vinterchange_comp_assoc, CollageProduct.map_comp, CollageProduct.map_comp,
      ← Collage.mulHom_comp, Category.assoc, CollageProduct.map_interchange_assoc,
      CollageProduct.map_comp, x.vcompIso_comp, y.vcompIso_comp]
  vcompIso_unit {p q r} g g' i := by
    change ((C.vprod g g').unitIso i).hom ≫
        (C.vprod g g').map le_rfl
          (((Φ.row p q g).unitIso i).hom ≫
            (Φ.row p q g).map _ ((x.row p q g).unitIso i).hom ((y.row p q g).unitIso i).hom)
          (((Φ.row q r g').unitIso i).hom ≫
            (Φ.row q r g').map _ ((x.row q r g').unitIso i).hom ((y.row q r g').unitIso i).hom) ≫
          (Φ.vinterchange g g' le_rfl _ _ _ _).hom ≫
            (Φ.row p r (g.trans g')).map _ (x.vcompIso g g' le_rfl).hom
              (y.vcompIso g g' le_rfl).hom =
      ((Φ.row p r (g.trans g')).unitIso i).hom ≫
        (Φ.row p r (g.trans g')).map _ ((x.row p r (g.trans g')).unitIso i).hom
          ((y.row p r (g.trans g')).unitIso i).hom
    rw [← CollageProduct.map_comp, Category.assoc, vinterchange_naturality_assoc,
      vinterchange_unit_assoc, CollageProduct.map_comp, CollageProduct.map_comp, x.vcompIso_unit,
      y.vcompIso_unit]
  vunitIso_comp p {i j l} h h' := by
    change ((C.vpoint p).compIso h h').hom ≫ (Φ.vunitIso p (h.trans h')).hom ≫
        (Φ.row p p le_rfl).map _ (x.vunitIso p (h.trans h')).hom (y.vunitIso p (h.trans h')).hom =
      (C.row p p le_rfl).mulHom h h'
          ((Φ.vunitIso p h).hom ≫
            (Φ.row p p le_rfl).map _ (x.vunitIso p h).hom (y.vunitIso p h).hom)
          ((Φ.vunitIso p h').hom ≫
            (Φ.row p p le_rfl).map _ (x.vunitIso p h').hom (y.vunitIso p h').hom) ≫
        ((Φ.row p p le_rfl).interchange h h' _ _ _ _).hom ≫
          (Φ.row p p le_rfl).map _ ((x.row p p le_rfl).compIso h h').hom
            ((y.row p p le_rfl).compIso h h').hom
    rw [vunitIso_comp_assoc, CollageProduct.map_comp, ← Collage.mulHom_comp, Category.assoc,
      CollageProduct.map_interchange_assoc, CollageProduct.map_comp, x.vunitIso_comp,
      y.vunitIso_comp]
  vunitIso_unit p i := by
    change ((C.vpoint p).unitIso i).hom ≫ (Φ.vunitIso p le_rfl).hom ≫
        (Φ.row p p le_rfl).map _ (x.vunitIso p le_rfl).hom (y.vunitIso p le_rfl).hom =
      ((Φ.row p p le_rfl).unitIso i).hom ≫
        (Φ.row p p le_rfl).map _ ((x.row p p le_rfl).unitIso i).hom
          ((y.row p p le_rfl).unitIso i).hom
    rw [vunitIso_unit_assoc, CollageProduct.map_comp, x.vunitIso_unit, y.vunitIso_unit]

/-- The product of two morphisms of points of planes. -/
def pointMap {x x' : PlanePoint A} {y y' : PlanePoint B} (f : x ⟶ x') (g : y ⟶ y') :
    Φ.point x y ⟶ Φ.point x' y' where
  app p q e := (Φ.row p q e).pointMap (f.app p q e) (g.app p q e)
  vcomp_comm {p q r} e e' {i j} h := by
    change ((Φ.vinterchange e e' h (x.cell i j h p q e) (y.cell i j h p q e) (x.cell i j h q r e')
          (y.cell i j h q r e')).hom ≫
        (Φ.row p r (e.trans e')).map h (x.vcompIso e e' h).hom (y.vcompIso e e' h).hom) ≫
        (Φ.row p r (e.trans e')).map h (Hom.box f h _) (Hom.box g h _) =
      (C.vprod e e').map h ((Φ.row p q e).map h (Hom.box f h e) (Hom.box g h e))
          ((Φ.row q r e').map h (Hom.box f h e') (Hom.box g h e')) ≫
        (Φ.vinterchange e e' h (x'.cell i j h p q e) (y'.cell i j h p q e) (x'.cell i j h q r e')
          (y'.cell i j h q r e')).hom ≫
          (Φ.row p r (e.trans e')).map h (x'.vcompIso e e' h).hom (y'.vcompIso e e' h).hom
    rw [vinterchange_naturality_assoc, CollageProduct.map_comp, Category.assoc,
      CollageProduct.map_comp, f.vcomp_comm, g.vcomp_comm]
  vunit_comm p {i j} h := by
    change ((Φ.vunitIso p h).hom ≫
        (Φ.row p p le_rfl).map h (x.vunitIso p h).hom (y.vunitIso p h).hom) ≫
          (Φ.row p p le_rfl).map h (Hom.box f h _) (Hom.box g h _) =
      (Φ.vunitIso p h).hom ≫ (Φ.row p p le_rfl).map h (x'.vunitIso p h).hom (y'.vunitIso p h).hom
    rw [Category.assoc, CollageProduct.map_comp, f.vunit_comm, g.vunit_comm]

end BraidedDualizability.BrTensModel.PlaneProduct
