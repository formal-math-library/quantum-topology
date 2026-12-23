import Canon.PrTensor.Presentation.Proofs.GridPoints.PlaneRows

/-!
# The category of points of a plane

A point of a plane has a cell for every box, with coherent isomorphisms for composites and units in
both directions.  The points form a category and are restricted strictly along monotone maps.  On
`{0, …, a} × {0, …, b}` a point is determined by its cells at the unit boxes, and every family of
cells at the unit boxes occurs.

## Main definitions and results

* `BraidedDualizability.BrTensModel.PlanePoint.Hom`: the morphisms of points.
* `BraidedDualizability.BrTensModel.PlanePoint.restrictFunctor`: the restriction of points.
* `BraidedDualizability.BrTensModel.PlanePoint.familyFunctor`: points are families over `Q` in the
  bicategory of the points of rows.
* `BraidedDualizability.BrTensModel.PlanePoint.spine`: the cells at the unit boxes, an equivalence.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q']

namespace PlanePoint

variable {A : Plane k P Q}

/-- A morphism of points of a plane: morphisms of the points of all rows, compatible with composites
and units in the second direction. -/
@[ext]
structure Hom (x y : PlanePoint A) where
  /-- The morphism of points of a row. -/
  app (p q : Q) (g : p ≤ q) : x.row p q g ⟶ y.row p q g
  /-- It commutes with the comparisons for composites. -/
  vcomp_comm {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j) :
    (x.vcompIso g g' h).hom ≫ (app p r (g.trans g')).app i j h =
      (A.vprod g g').map h ((app p q g).app i j h) ((app q r g').app i j h) ≫
        (y.vcompIso g g' h).hom
  /-- It commutes with the comparisons for units. -/
  vunit_comm (p : Q) {i j : P} (h : i ≤ j) :
    (x.vunitIso p h).hom ≫ (app p p le_rfl).app i j h = (y.vunitIso p h).hom

attribute [reassoc] Hom.vcomp_comm Hom.vunit_comm

/-- The points of a plane form a category. -/
instance : Category (PlanePoint A) where
  Hom := Hom
  id x := ⟨fun p q g => 𝟙 (x.row p q g), fun g g' _ _ h => by
      simp only [CollagePoint.id_app, CollageProduct.map_id, Category.id_comp, Category.comp_id],
    fun _ _ _ _ => Category.comp_id _⟩
  comp u v := ⟨fun p q g => u.app p q g ≫ v.app p q g, fun g g' _ _ h => by
      simp only [CollagePoint.comp_app, ← CollageProduct.map_comp, Category.assoc]
      rw [u.vcomp_comm_assoc, v.vcomp_comm],
    fun p _ _ h => by rw [CollagePoint.comp_app, u.vunit_comm_assoc, v.vunit_comm]⟩
  id_comp _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- The morphism of cells at a box. -/
abbrev Hom.box {x y : PlanePoint A} (u : x ⟶ y) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    x.cell i j h p q g ⟶ y.cell i j h p q g :=
  (u.app p q g).app i j h

/-- Morphisms of points with the same cells are equal. -/
@[ext]
theorem hom_ext {x y : PlanePoint A} {u v : x ⟶ y}
    (h : ∀ (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j), Hom.box u h g = Hom.box v h g) : u = v :=
  Hom.ext (funext fun p => funext fun q => funext fun g => CollagePoint.hom_ext (h p q g))

/-- The identity of a point has the identities as its cells. -/
@[simp]
theorem id_box (x : PlanePoint A) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    Hom.box (𝟙 x) h g = 𝟙 (x.cell i j h p q g) :=
  rfl

/-- The cells of a composite of morphisms of points are the composites of the cells. -/
@[simp, reassoc]
theorem comp_box {x y z : PlanePoint A} (u : x ⟶ y) (v : y ⟶ z) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : Hom.box (u ≫ v) h g = Hom.box u h g ≫ Hom.box v h g :=
  rfl

/-- Isomorphisms of points of rows that form a morphism of points form an isomorphism. -/
def isoMk {x y : PlanePoint A} (u : ∀ (p q : Q) (g : p ≤ q), x.row p q g ≅ y.row p q g)
    (vcomp_comm : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      (x.vcompIso g g' h).hom ≫ (u p r (g.trans g')).hom.app i j h =
        (A.vprod g g').map h ((u p q g).hom.app i j h) ((u q r g').hom.app i j h) ≫
          (y.vcompIso g g' h).hom)
    (vunit_comm : ∀ (p : Q) {i j : P} (h : i ≤ j),
      (x.vunitIso p h).hom ≫ (u p p le_rfl).hom.app i j h = (y.vunitIso p h).hom) : x ≅ y where
  hom := ⟨fun p q g => (u p q g).hom, vcomp_comm, vunit_comm⟩
  inv := ⟨fun p q g => (u p q g).inv, fun {p q r} g g' {i j} h => by
      have e : ∀ {p q : Q} (g : p ≤ q), (u p q g).hom.app i j h ≫ (u p q g).inv.app i j h = 𝟙 _ :=
        fun g => congrArg (fun v => CollagePoint.Hom.app v i j h) (u _ _ g).hom_inv_id
      have e' : ∀ {p q : Q} (g : p ≤ q), (u p q g).inv.app i j h ≫ (u p q g).hom.app i j h = 𝟙 _ :=
        fun g => congrArg (fun v => CollagePoint.Hom.app v i j h) (u _ _ g).inv_hom_id
      have c := (A.vprod g g').map h ((u p q g).inv.app i j h) ((u q r g').inv.app i j h) ≫=
        vcomp_comm g g' h
      rw [CollageProduct.map_comp_assoc, e', e', CollageProduct.map_id, Category.id_comp] at c
      rw [← c, Category.assoc, Category.assoc, e, Category.comp_id],
    fun p i j h => by
      have e : (u p p le_rfl).hom.app i j h ≫ (u p p le_rfl).inv.app i j h = 𝟙 _ :=
        congrArg (fun v => CollagePoint.Hom.app v i j h) (u _ _ _).hom_inv_id
      rw [← vunit_comm, Category.assoc, e, Category.comp_id]⟩
  hom_inv_id := Hom.ext (funext fun p => funext fun q => funext fun g => (u p q g).hom_inv_id)
  inv_hom_id := Hom.ext (funext fun p => funext fun q => funext fun g => (u p q g).inv_hom_id)

variable (A) in
/-- The restriction of points along monotone maps. -/
@[simps]
def restrictFunctor (f : P' →o P) (e : Q' →o Q) : PlanePoint A ⥤ PlanePoint (A.restrict f e) where
  obj x := x.restrict f e
  map u :=
    { app := fun p q g =>
        (CollagePoint.restrictFunctor _ f).map (u.app (e p) (e q) (e.monotone g))
      vcomp_comm := fun g g' _ _ h => u.vcomp_comm (e.monotone g) (e.monotone g') (f.monotone h)
      vunit_comm := fun p _ _ h => u.vunit_comm (e p) (f.monotone h) }

/-! ### Points are families in the bicategory of rows -/

/-- The composites of the points of the rows of a point of a plane. -/
def rowComp (x : PlanePoint A) {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    (A.vprod g g').point (x.row p q g) (x.row q r g') ≅ x.row p r (g.trans g') :=
  CollagePoint.isoMk (fun _ _ h => x.vcompIso g g' h)
    (fun h h' => (Category.assoc _ _ _).trans (x.vcompIso_comp g g' h h'))
    fun i => (Category.assoc _ _ _).trans (x.vcompIso_unit g g' i)

/-- The rows over an element of `Q` are units. -/
def rowUnit (x : PlanePoint A) (p : Q) : A.vpoint p ≅ x.row p p le_rfl :=
  CollagePoint.isoMk (fun _ _ h => x.vunitIso p h) (fun h h' => x.vunitIso_comp p h h')
    fun i => x.vunitIso_unit p i

variable (A) in
/-- The points of a plane as families over `Q` in the bicategory of the points of rows. -/
def familyFunctor : PlanePoint A ⥤ OrderFamily fun q : Q => (⟨q⟩ : Plane.Rows A) where
  obj x :=
    { cell := fun p q g => ⟨g, x.row p q g⟩
      compIso := fun g g' => Plane.RowArrow.isoMk (x.rowComp g g')
      unitIso := fun p => Plane.RowArrow.isoMk (x.rowUnit p)
      compIso_assoc := fun g g' g'' => CollagePoint.hom_ext fun _ _ h => x.vcompIso_assoc g g' g'' h
      compIso_lu := fun g => CollagePoint.hom_ext fun _ _ h => x.vcompIso_lu g h
      compIso_ru := fun g => CollagePoint.hom_ext fun _ _ h => x.vcompIso_ru g h }
  map u :=
    { app := fun p q g => u.app p q g
      comp_comm := fun g g' => CollagePoint.hom_ext fun _ _ h => u.vcomp_comm g g' h
      unit_comm := fun p => CollagePoint.hom_ext fun _ _ h => u.vunit_comm p h }

/-- A morphism of points of a row as one of 1-cells. -/
abbrev rowHom {p q : Plane.Rows A} {f g : p ⟶ q} (α : f ⟶ g) :
    CollagePoint.Hom (Plane.RowArrow.point f) (Plane.RowArrow.point g) :=
  α

/-- The cells of an isomorphism of points of a row. -/
def boxIso {p q : Plane.Rows A} {f g : p ⟶ q} (α : f ≅ g) {i j : P} (h : i ≤ j) :
    (Plane.RowArrow.point f).cell i j h ≅ (Plane.RowArrow.point g).cell i j h where
  hom := (rowHom α.hom).app i j h
  inv := (rowHom α.inv).app i j h
  hom_inv_id := congrArg (fun v => CollagePoint.Hom.app v i j h) α.hom_inv_id
  inv_hom_id := congrArg (fun v => CollagePoint.Hom.app v i j h) α.inv_hom_id

/-- The point of a plane that a family of points of rows is. -/
def ofFamily (F : OrderFamily fun q : Q => (⟨q⟩ : Plane.Rows A)) : PlanePoint A where
  row p q g := (F.cell p q g).point
  vcompIso g g' _ _ h := boxIso (F.compIso g g') h
  vunitIso p _ _ h := boxIso (F.unitIso p) h
  vcompIso_assoc g g' g'' i j h :=
    congrArg (fun v => CollagePoint.Hom.app v i j h) (F.compIso_assoc g g' g'')
  vcompIso_lu g i j h := congrArg (fun v => CollagePoint.Hom.app v i j h) (F.compIso_lu g)
  vcompIso_ru g i j h := congrArg (fun v => CollagePoint.Hom.app v i j h) (F.compIso_ru g)
  vcompIso_comp g g' _ _ _ h h' :=
    (Category.assoc _ _ _).symm.trans ((rowHom (F.compIso g g').hom).comp_comm h h')
  vcompIso_unit g g' i :=
    (Category.assoc _ _ _).symm.trans ((rowHom (F.compIso g g').hom).unit_comm i)
  vunitIso_comp p _ _ _ h h' := (rowHom (F.unitIso p).hom).comp_comm h h'
  vunitIso_unit p i := (rowHom (F.unitIso p).hom).unit_comm i

instance : (familyFunctor A).Faithful where
  map_injective e := Hom.ext (funext fun p => funext fun q => funext fun g =>
    congrArg (fun w => OrderFamily.Hom.app w p q g) e)

instance : (familyFunctor A).Full where
  map_surjective u :=
    ⟨⟨fun p q g => u.app p q g,
      fun g g' i j h => congrArg (fun v => CollagePoint.Hom.app v i j h) (u.comp_comm g g'),
      fun p i j h => congrArg (fun v => CollagePoint.Hom.app v i j h) (u.unit_comm p)⟩, rfl⟩

instance : (familyFunctor A).EssSurj where
  mem_essImage F := ⟨ofFamily F, ⟨eqToIso rfl⟩⟩

instance : (familyFunctor A).IsEquivalence where

/-! ### Spines -/

section Spine

variable {a b : ℕ} (A : Plane k (Fin (a + 1)) (Fin (b + 1)))

/-- The spine of a point: its cells at the unit boxes. -/
@[simps]
def spine : PlanePoint A ⥤ ∀ (t : Fin b) (s : Fin a), A.Cell s.castSucc s.succ
    Fin.castSucc_lt_succ.le t.castSucc t.succ Fin.castSucc_lt_succ.le where
  obj x t s := x.cell s.castSucc s.succ Fin.castSucc_lt_succ.le t.castSucc t.succ
    Fin.castSucc_lt_succ.le
  map u t s := Hom.box u Fin.castSucc_lt_succ.le Fin.castSucc_lt_succ.le

instance : (spine A).Faithful where
  map_injective e := (familyFunctor A).map_injective ((OrderFamily.spine _).map_injective
    (funext fun t => (CollagePoint.spine _).map_injective (congrFun e t)))

instance : (spine A).Full where
  map_surjective {x y} u := by
    obtain ⟨v, hv⟩ := (OrderFamily.spine _).map_surjective (X := (familyFunctor A).obj x)
      (Y := (familyFunctor A).obj y)
      fun t => (CollagePoint.spine (A.row t.castSucc t.succ Fin.castSucc_lt_succ.le)).preimage (u t)
    obtain ⟨w, rfl⟩ := (familyFunctor A).map_surjective v
    exact ⟨w, funext fun t => (congrArg (CollagePoint.spine _).map (congrFun hv t)).trans
      ((CollagePoint.spine _).map_preimage (u t))⟩

instance : (spine A).EssSurj where
  mem_essImage X := by
    let Y : ∀ t : Fin b, Plane.RowArrow (A := A) ⟨t.castSucc⟩ ⟨t.succ⟩ := fun t =>
      ⟨Fin.castSucc_lt_succ.le, (CollagePoint.spine _).objPreimage (X t)⟩
    let F := (OrderFamily.spine fun q : Fin (b + 1) => (⟨q⟩ : Plane.Rows A)).objPreimage Y
    let i := (OrderFamily.spine fun q : Fin (b + 1) => (⟨q⟩ : Plane.Rows A)).objObjPreimageIso Y
    exact ⟨ofFamily F, ⟨Pi.isoMk fun t => Pi.isoMk (fun s => boxIso (Pi.isoApp i t) _) ≪≫
      (CollagePoint.spine _).objObjPreimageIso (X t)⟩⟩

instance : (spine A).IsEquivalence where

end Spine

end PlanePoint

end BraidedDualizability.BrTensModel
