import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# The bicategory of the points of the rows of a plane

Let `A` be a plane on the preorders `P` and `Q`.  For `p ≤ q` in `Q` the boxes form a collage on
`P`, and composition along `Q` sends a pair of points of these collages to a point.  So the elements
of `Q` are the objects of a bicategory whose 1-cells are the points of the rows.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.Rows A`: the bicategory.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace TensModel.CollageProduct

variable {A B C : Collage k P} (Φ : CollageProduct A B C)

/-- The product of an identity and a morphism. -/
theorem map_id_left {i j : P} (h : i ≤ j) (X : A.Cell i j h) {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ.map h (𝟙 X) g = ((Φ.functor i j h).obj X).map g := by
  simp [bimap]

/-- The product of a morphism and an identity. -/
theorem map_id_right {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') (Y : B.Cell i j h) :
    Φ.map h f (𝟙 Y) = ((Φ.functor i j h).map f).app Y := by
  simp [bimap]

/-- The product of a point with a morphism of points. -/
def pointLeft (x : CollagePoint A) {y y' : CollagePoint B} (g : y ⟶ y') :
    Φ.point x y ⟶ Φ.point x y' where
  app _ _ h := ((Φ.functor _ _ h).obj (x.cell _ _ h)).map (g.app _ _ h)
  comp_comm h h' := by
    simp only [← Φ.map_id_left]
    exact (Φ.pointMap (𝟙 x) g).comp_comm h h'
  unit_comm i := by
    simp only [← Φ.map_id_left]
    exact (Φ.pointMap (𝟙 x) g).unit_comm i

/-- The product of a morphism of points with a point. -/
def pointRight {x x' : CollagePoint A} (f : x ⟶ x') (y : CollagePoint B) :
    Φ.point x y ⟶ Φ.point x' y where
  app _ _ h := ((Φ.functor _ _ h).map (f.app _ _ h)).app (y.cell _ _ h)
  comp_comm h h' := by
    simp only [← Φ.map_id_right]
    exact (Φ.pointMap f (𝟙 y)).comp_comm h h'
  unit_comm i := by
    simp only [← Φ.map_id_right]
    exact (Φ.pointMap f (𝟙 y)).unit_comm i

end TensModel.CollageProduct

namespace BrTensModel

open TensModel

namespace Plane

/-- The elements of `Q`, as the objects of the bicategory of the points of the rows of a plane. -/
structure Rows (A : Plane k P Q) where
  /-- The element of `Q`. -/
  index : Q

variable {A : Plane k P Q}

/-- A 1-cell of the bicategory of rows: two comparable elements of `Q` and a point of the row. -/
structure RowArrow (p q : Rows A) where
  /-- The elements are in order. -/
  le : p.index ≤ q.index
  /-- The point. -/
  point : CollagePoint (A.row p.index q.index le)

namespace RowArrow

instance category (p q : Rows A) : Category (RowArrow p q) where
  Hom f g := f.point ⟶ g.point
  id f := 𝟙 f.point
  comp α β := α ≫ β

/-- An isomorphism of points as one of 1-cells. -/
def isoMk {p q : Rows A} {f g : RowArrow p q} (e : f.point ≅ g.point) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

end RowArrow

/-! ### Associators and unitors of points -/

section Constraints

variable {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s)

/-- The associator of three points of rows. -/
def pointAssoc (x : CollagePoint (A.row p q g)) (y : CollagePoint (A.row q r g'))
    (z : CollagePoint (A.row r s g'')) :
    (A.vprod (g.trans g') g'').point ((A.vprod g g').point x y) z ≅
      (A.vprod g (g'.trans g'')).point x ((A.vprod g' g'').point y z) :=
  CollagePoint.isoMk (fun i j h => A.vassoc g g' g'' h (x.cell i j h) (y.cell i j h) (z.cell i j h))
    (fun {i j l} h h' => by
      change (((A.vprod (g.trans g') g'').interchange h h' _ _ _ _).hom ≫
          (A.vprod (g.trans g') g'').map _ (((A.vprod g g').interchange h h' _ _ _ _).hom ≫
            (A.vprod g g').map _ (x.compIso h h').hom (y.compIso h h').hom)
              (z.compIso h h').hom) ≫ (A.vassoc g g' g'' (h.trans h') _ _ _).hom =
        (A.row p s _).mulHom h h' (A.vassoc g g' g'' h _ _ _).hom
            (A.vassoc g g' g'' h' _ _ _).hom ≫
          ((A.vprod g (g'.trans g'')).interchange h h' _ _ _ _).hom ≫
            (A.vprod g (g'.trans g'')).map _ (x.compIso h h').hom
              (((A.vprod g' g'').interchange h h' _ _ _ _).hom ≫
                (A.vprod g' g'').map _ (y.compIso h h').hom (z.compIso h h').hom)
      have e := A.vassoc_comp g g' g'' h h' (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)
        (x.cell _ _ h') (y.cell _ _ h') (z.cell _ _ h')
      rw [CollageProduct.map_comp_left, CollageProduct.map_comp_right, Category.assoc,
        Category.assoc, vassoc_naturality, reassoc_of% e])
    fun i => by
      change (((A.vprod (g.trans g') g'').unitIso i).hom ≫
          (A.vprod (g.trans g') g'').map _ (((A.vprod g g').unitIso i).hom ≫
            (A.vprod g g').map _ (x.unitIso i).hom (y.unitIso i).hom)
              (z.unitIso i).hom) ≫ (A.vassoc g g' g'' le_rfl _ _ _).hom =
        ((A.vprod g (g'.trans g'')).unitIso i).hom ≫
          (A.vprod g (g'.trans g'')).map _ (x.unitIso i).hom
            (((A.vprod g' g'').unitIso i).hom ≫
              (A.vprod g' g'').map _ (y.unitIso i).hom (z.unitIso i).hom)
      have e := A.vassoc_unit g g' g'' i
      rw [CollageProduct.map_comp_left, CollageProduct.map_comp_right, Category.assoc,
        Category.assoc, vassoc_naturality, reassoc_of% e]

/-- The left unitor of a point of a row. -/
def pointLeftUnitor (x : CollagePoint (A.row p q g)) :
    (A.vprod le_rfl g).point (A.vpoint p) x ≅ x :=
  CollagePoint.isoMk (fun _ _ h => (A.vleftUnitor g h).app (x.cell _ _ h))
    (fun {i j l} h h' => by
      change (((A.vprod le_rfl g).interchange h h' _ _ _ _).hom ≫
          (A.vprod le_rfl g).map _ ((A.vpoint p).compIso h h').hom (x.compIso h h').hom) ≫
            (A.vleftUnitor g (h.trans h')).hom.app _ =
        (A.row p q g).mulHom h h' ((A.vleftUnitor g h).hom.app _)
          ((A.vleftUnitor g h').hom.app _) ≫ (x.compIso h h').hom
      have e := A.vleftUnitor_comp g h h' (x.cell _ _ h) (x.cell _ _ h')
      have n := (A.vleftUnitor g (h.trans h')).hom.naturality (x.compIso h h').hom
      rw [← Category.comp_id ((A.vpoint p).compIso h h').hom, CollageProduct.map_comp_left,
        CollageProduct.map_id_left, Category.assoc, Category.assoc]
      refine (congrArg (fun f => _ ≫ _ ≫ f) n).trans ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((A.vleftUnitor g _).hom.app _)]
      exact congrArg (· ≫ _) e)
    fun i => by
      change (((A.vprod le_rfl g).unitIso i).hom ≫
          (A.vprod le_rfl g).map _ ((A.vpoint p).unitIso i).hom (x.unitIso i).hom) ≫
            (A.vleftUnitor g le_rfl).hom.app _ = (x.unitIso i).hom
      have e := A.vleftUnitor_unit g i
      have n := (A.vleftUnitor g (le_refl i)).hom.naturality (x.unitIso i).hom
      rw [← Category.comp_id ((A.vpoint p).unitIso i).hom, CollageProduct.map_comp_left,
        CollageProduct.map_id_left, Category.assoc, Category.assoc]
      refine (congrArg (fun f => _ ≫ _ ≫ f) n).trans ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((A.vleftUnitor g _).hom.app _)]
      exact (congrArg (· ≫ _) e).trans (Category.id_comp _)

/-- The right unitor of a point of a row. -/
def pointRightUnitor (x : CollagePoint (A.row p q g)) :
    (A.vprod g le_rfl).point x (A.vpoint q) ≅ x :=
  CollagePoint.isoMk (fun _ _ h => (A.vrightUnitor g h).app (x.cell _ _ h))
    (fun {i j l} h h' => by
      change (((A.vprod g le_rfl).interchange h h' _ _ _ _).hom ≫
          (A.vprod g le_rfl).map _ (x.compIso h h').hom ((A.vpoint q).compIso h h').hom) ≫
            (A.vrightUnitor g (h.trans h')).hom.app _ =
        (A.row p q g).mulHom h h' ((A.vrightUnitor g h).hom.app _)
          ((A.vrightUnitor g h').hom.app _) ≫ (x.compIso h h').hom
      have e := A.vrightUnitor_comp g h h' (x.cell _ _ h) (x.cell _ _ h')
      have n := (A.vrightUnitor g (h.trans h')).hom.naturality (x.compIso h h').hom
      rw [← Category.comp_id ((A.vpoint q).compIso h h').hom, CollageProduct.map_comp_right,
        CollageProduct.map_id_right, Category.assoc, Category.assoc]
      refine (congrArg (fun f => _ ≫ _ ≫ f) n).trans ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((A.vrightUnitor g _).hom.app _)]
      exact congrArg (· ≫ _) e)
    fun i => by
      change (((A.vprod g le_rfl).unitIso i).hom ≫
          (A.vprod g le_rfl).map _ (x.unitIso i).hom ((A.vpoint q).unitIso i).hom) ≫
            (A.vrightUnitor g le_rfl).hom.app _ = (x.unitIso i).hom
      have e := A.vrightUnitor_unit g i
      have n := (A.vrightUnitor g (le_refl i)).hom.naturality (x.unitIso i).hom
      rw [← Category.comp_id ((A.vpoint q).unitIso i).hom, CollageProduct.map_comp_right,
        CollageProduct.map_id_right, Category.assoc, Category.assoc]
      refine (congrArg (fun f => _ ≫ _ ≫ f) n).trans ?_
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((A.vrightUnitor g _).hom.app _)]
      exact (congrArg (· ≫ _) e).trans (Category.id_comp _)

end Constraints

/-! ### The bicategory -/

/-- The cell of a point of a row at a pair of elements of `P`, as a 1-cell of the bicategory of the
column. -/
abbrev RowArrow.cell {p q : Rows A} (f : RowArrow p q) (i j : P) (h : i ≤ j) :
    (⟨p.index⟩ : CollagePoints (A.col i j h)) ⟶ ⟨q.index⟩ :=
  (⟨f.le, f.point.cell i j h⟩ : CollageArrow (A.col i j h) ⟨p.index⟩ ⟨q.index⟩)

/-- The cell of a morphism of points, as a 2-cell of the bicategory of the column. -/
abbrev RowArrow.cellHom {p q : Rows A} {f g : RowArrow p q} (α : f ⟶ g) (i j : P) (h : i ≤ j) :
    f.cell i j h ⟶ g.cell i j h :=
  CollagePoint.Hom.app α i j h

open Bicategory in
/-- The points of the rows of a plane are the 1-cells of a bicategory. -/
instance : Bicategory (Rows A) where
  Hom := RowArrow
  homCategory := RowArrow.category
  id p := ⟨le_rfl, A.vpoint p.index⟩
  comp f g := ⟨f.le.trans g.le, (A.vprod f.le g.le).point f.point g.point⟩
  whiskerLeft f _ _ α := (A.vprod _ _).pointLeft f.point α
  whiskerRight α g := (A.vprod _ _).pointRight α g.point
  associator f g h := RowArrow.isoMk (pointAssoc f.le g.le h.le f.point g.point h.point)
  leftUnitor f := RowArrow.isoMk (pointLeftUnitor f.le f.point)
  rightUnitor f := RowArrow.isoMk (pointRightUnitor f.le f.point)
  whiskerLeft_id f g := CollagePoint.hom_ext fun i j h =>
    whiskerLeft_id (f.cell i j h) (g.cell i j h)
  whiskerLeft_comp f _ _ _ α β := CollagePoint.hom_ext fun i j h =>
    whiskerLeft_comp (f.cell i j h) (RowArrow.cellHom α i j h) (RowArrow.cellHom β i j h)
  id_whiskerLeft α := CollagePoint.hom_ext fun i j h => id_whiskerLeft (RowArrow.cellHom α i j h)
  comp_whiskerLeft f g _ _ α := CollagePoint.hom_ext fun i j h =>
    comp_whiskerLeft (f.cell i j h) (g.cell i j h) (RowArrow.cellHom α i j h)
  id_whiskerRight f g := CollagePoint.hom_ext fun i j h =>
    id_whiskerRight (f.cell i j h) (g.cell i j h)
  comp_whiskerRight α β g := CollagePoint.hom_ext fun i j h =>
    comp_whiskerRight (RowArrow.cellHom α i j h) (RowArrow.cellHom β i j h) (g.cell i j h)
  whiskerRight_id α := CollagePoint.hom_ext fun i j h => whiskerRight_id (RowArrow.cellHom α i j h)
  whiskerRight_comp α f g := CollagePoint.hom_ext fun i j h =>
    whiskerRight_comp (RowArrow.cellHom α i j h) (f.cell i j h) (g.cell i j h)
  whisker_assoc f _ _ α g := CollagePoint.hom_ext fun i j h =>
    whisker_assoc (f.cell i j h) (RowArrow.cellHom α i j h) (g.cell i j h)
  whisker_exchange α β := CollagePoint.hom_ext fun i j h =>
    whisker_exchange (RowArrow.cellHom α i j h) (RowArrow.cellHom β i j h)
  pentagon f g h l := CollagePoint.hom_ext fun i j e =>
    pentagon (f.cell i j e) (g.cell i j e) (h.cell i j e) (l.cell i j e)
  triangle f g := CollagePoint.hom_ext fun i j h => triangle (f.cell i j h) (g.cell i j h)

end Plane

end BrTensModel

end BraidedDualizability
