import Canon.PrTensor.Presentation.Proofs.GridPoints.OrderFamily
import Canon.PrTensor.Presentation.Proofs.Model.Level
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CollageBicategory

/-!
# The category of points of a collage of presentable categories

A point of a collage has a cell for every pair `i ≤ j`, with coherent isomorphisms for composites
and units.  The points form a category, they are restricted strictly along monotone maps, and a
product of collages sends a pair of points to a point.  On `{0, …, r}` a point is determined by its
cells at the pairs of consecutive indices.

## Main definitions and results

* `BraidedDualizability.TensModel.CollagePoint.Hom`: the morphisms of points.
* `BraidedDualizability.TensModel.CollagePoint.restrictFunctor`: the restriction of points.
* `BraidedDualizability.TensModel.CollageProduct.point`: the product of two points.
* `BraidedDualizability.TensModel.CollagePoint.spine`: the cells at the pairs of consecutive
  indices, an equivalence of categories.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open PrTensor (OrderFamily)
open BrTensModel (CollagePoints CollageArrow)

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-! ### Products of morphisms in a collage -/

section Products

variable (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)

/-- A product with a composite on the left, the other factor in the first step. -/
@[reassoc]
theorem Collage.mulHom_comp_left {X X' X'' : B.Cell i j h} {Y Y' : B.Cell j l h'} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    B.mulHom h h' (f ≫ f') g = B.mulHom h h' f g ≫ B.mulHom h h' f' (𝟙 Y') := by
  rw [B.mulHom_comp, Category.comp_id]

/-- A product with a composite on the right, the other factor in the first step. -/
@[reassoc]
theorem Collage.mulHom_comp_right {X X' : B.Cell i j h} {Y Y' Y'' : B.Cell j l h'} (f : X ⟶ X')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    B.mulHom h h' f (g ≫ g') = B.mulHom h h' f g ≫ B.mulHom h h' (𝟙 X') g' := by
  rw [B.mulHom_comp, Category.comp_id]

end Products

/-! ### The category of points -/

namespace CollagePoint

variable {B : Collage k P}

/-- A morphism of points of a collage: a morphism of cells for every pair of indices, compatible
with the comparisons for composites and units. -/
@[ext]
structure Hom (e e' : CollagePoint B) where
  /-- The morphism of cells. -/
  app (i j : P) (h : i ≤ j) : e.cell i j h ⟶ e'.cell i j h
  /-- It commutes with the comparisons for composites. -/
  comp_comm {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (e.compIso h h').hom ≫ app i l (h.trans h') =
      B.mulHom h h' (app i j h) (app j l h') ≫ (e'.compIso h h').hom
  /-- It commutes with the comparisons for units. -/
  unit_comm (i : P) : (e.unitIso i).hom ≫ app i i le_rfl = (e'.unitIso i).hom

attribute [reassoc] Hom.comp_comm Hom.unit_comm

/-- The points of a collage form a category. -/
instance : Category (CollagePoint B) where
  Hom := Hom
  id e := ⟨fun _ _ _ => 𝟙 _, fun h h' => by simp, fun _ => Category.comp_id _⟩
  comp u v := ⟨fun i j h => u.app i j h ≫ v.app i j h, fun h h' => by
    rw [← Category.assoc, u.comp_comm, Category.assoc, v.comp_comm, ← Category.assoc,
      B.mulHom_comp], fun i => by rw [← Category.assoc, u.unit_comm, v.unit_comm]⟩
  id_comp _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Morphisms of points with the same cells are equal. -/
@[ext]
theorem hom_ext {e e' : CollagePoint B} {u v : e ⟶ e'}
    (h : ∀ (i j : P) (h : i ≤ j), u.app i j h = v.app i j h) : u = v :=
  Hom.ext (funext fun i => funext fun j => funext fun l => h i j l)

/-- The identity of a point has the identities as its cells. -/
@[simp]
theorem id_app (e : CollagePoint B) (i j : P) (h : i ≤ j) :
    Hom.app (𝟙 e) i j h = 𝟙 (e.cell i j h) :=
  rfl

/-- The cells of a composite of morphisms of points are the composites of the cells. -/
@[simp, reassoc]
theorem comp_app {e e' e'' : CollagePoint B} (u : e ⟶ e') (v : e' ⟶ e'') (i j : P)
    (h : i ≤ j) : (u ≫ v).app i j h = u.app i j h ≫ v.app i j h :=
  rfl

/-- Invertible morphisms of cells that form a morphism of points form an invertible one. -/
def isoMk {e e' : CollagePoint B} (u : ∀ (i j : P) (h : i ≤ j), e.cell i j h ≅ e'.cell i j h)
    (comp_comm : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (e.compIso h h').hom ≫ (u i l (h.trans h')).hom =
        B.mulHom h h' (u i j h).hom (u j l h').hom ≫ (e'.compIso h h').hom)
    (unit_comm : ∀ i, (e.unitIso i).hom ≫ (u i i le_rfl).hom = (e'.unitIso i).hom) : e ≅ e' where
  hom := ⟨fun i j h => (u i j h).hom, comp_comm, unit_comm⟩
  inv := ⟨fun i j h => (u i j h).inv, fun {i j l} h h' => by
      rw [Iso.comp_inv_eq, Category.assoc, comp_comm, ← Category.assoc, B.mulHom_comp]
      simp, fun i => by rw [Iso.comp_inv_eq, unit_comm]⟩
  hom_inv_id := hom_ext fun i j h => (u i j h).hom_inv_id
  inv_hom_id := hom_ext fun i j h => (u i j h).inv_hom_id

variable (B) in
/-- The cell of a point at a pair of indices. -/
@[simps]
def cellFunctor (i j : P) (h : i ≤ j) : CollagePoint B ⥤ B.Cell i j h where
  obj e := e.cell i j h
  map u := u.app i j h

variable (B) in
/-- The restriction of points along a monotone map. -/
@[simps]
def restrictFunctor (f : Q →o P) : CollagePoint B ⥤ CollagePoint (B.restrict f) where
  obj e := e.restrict f
  map u := ⟨fun i j h => u.app (f i) (f j) (f.monotone h),
    fun h h' => u.comp_comm (f.monotone h) (f.monotone h'), fun i => u.unit_comm (f i)⟩

/-! ### Laws of points -/

section Laws

variable {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)

/-- The objects of a point are multiplied associatively. -/
@[reassoc]
theorem mul_assoc (x : CollagePoint B) :
    B.mulHom (h.trans h') h'' (x.compIso h h').hom (𝟙 (x.cell _ _ h'')) ≫
        (x.compIso (h.trans h') h'').hom =
      (B.assoc h h' h'' (x.cell _ _ h) (x.cell _ _ h') (x.cell _ _ h'')).hom ≫
        B.mulHom h (h'.trans h'') (𝟙 (x.cell _ _ h)) (x.compIso h' h'').hom ≫
          (x.compIso h (h'.trans h'')).hom := by
  rw [B.mulHom_id_right, B.mulHom_id_left]
  exact x.compIso_assoc h h' h''

/-- The unit is a left unit for the objects of a point. -/
@[reassoc]
theorem mul_lu (x : CollagePoint B) :
    B.mulHom le_rfl h (x.unitIso i).hom (𝟙 (x.cell _ _ h)) ≫ (x.compIso le_rfl h).hom =
      (B.lu h (x.cell _ _ h)).hom := by
  rw [B.mulHom_id_right]
  exact x.compIso_lu h

/-- The unit is a right unit for the objects of a point. -/
@[reassoc]
theorem mul_ru (x : CollagePoint B) :
    B.mulHom h le_rfl (𝟙 (x.cell _ _ h)) (x.unitIso j).hom ≫ (x.compIso h le_rfl).hom =
      (B.ru h (x.cell _ _ h)).hom := by
  rw [B.mulHom_id_left]
  exact x.compIso_ru h

end Laws

/-! ### Points are families in the bicategory of the collage -/

variable (B) in
/-- The points of a collage as families of 1-cells of the bicategory of the collage. -/
def familyFunctor : CollagePoint B ⥤ OrderFamily fun i : P => (⟨i⟩ : CollagePoints B) where
  obj x :=
    { cell := fun i j h => ⟨h, x.cell i j h⟩
      compIso := fun h h' =>
        { hom := (x.compIso h h').hom
          inv := (x.compIso h h').inv
          hom_inv_id := (x.compIso h h').hom_inv_id
          inv_hom_id := (x.compIso h h').inv_hom_id }
      unitIso := fun i =>
        { hom := (x.unitIso i).hom
          inv := (x.unitIso i).inv
          hom_inv_id := (x.unitIso i).hom_inv_id
          inv_hom_id := (x.unitIso i).inv_hom_id }
      compIso_assoc := fun h h' h'' => x.compIso_assoc h h' h''
      compIso_lu := fun h => x.compIso_lu h
      compIso_ru := fun h => x.compIso_ru h }
  map u :=
    { app := fun i j h => u.app i j h
      comp_comm := fun h h' => u.comp_comm h h'
      unit_comm := fun i => u.unit_comm i }

/-- The cells of an isomorphism of 1-cells of the bicategory of a collage. -/
def cellIso {i j : CollagePoints B} {f g : i ⟶ j} (α : f ≅ g) :
    CollageArrow.cell f ≅ CollageArrow.cell g where
  hom := α.hom
  inv := α.inv
  hom_inv_id := α.hom_inv_id
  inv_hom_id := α.inv_hom_id

/-- The point of a collage that a family of 1-cells is. -/
def ofFamily (F : OrderFamily fun i : P => (⟨i⟩ : CollagePoints B)) : CollagePoint B where
  cell i j h := (F.cell i j h).cell
  compIso h h' := cellIso (F.compIso h h')
  unitIso i := cellIso (F.unitIso i)
  compIso_assoc h h' h'' := F.compIso_assoc h h' h''
  compIso_lu h := F.compIso_lu h
  compIso_ru h := F.compIso_ru h

instance : (familyFunctor B).Faithful where
  map_injective e := hom_ext fun i j h => congrArg (fun w => OrderFamily.Hom.app w i j h) e

instance : (familyFunctor B).Full where
  map_surjective u := ⟨⟨fun i j h => u.app i j h, fun h h' => u.comp_comm h h',
    fun i => u.unit_comm i⟩, rfl⟩

instance : (familyFunctor B).EssSurj where
  mem_essImage F := ⟨ofFamily F, ⟨eqToIso rfl⟩⟩

instance : (familyFunctor B).IsEquivalence where

/-! ### Spines -/

section Spine

variable {r : ℕ} (B : Collage k (Fin (r + 1)))

/-- The spine of a point: its cells at the pairs of consecutive indices. -/
@[simps]
def spine : CollagePoint B ⥤ ∀ t : Fin r, B.Cell t.castSucc t.succ Fin.castSucc_lt_succ.le where
  obj x t := x.cell t.castSucc t.succ Fin.castSucc_lt_succ.le
  map u t := u.app t.castSucc t.succ Fin.castSucc_lt_succ.le

instance : (spine B).Faithful where
  map_injective e := (familyFunctor B).map_injective ((OrderFamily.spine _).map_injective e)

instance : (spine B).Full where
  map_surjective {x y} u := by
    obtain ⟨v, hv⟩ := (OrderFamily.spine _).map_surjective (X := (familyFunctor B).obj x)
      (Y := (familyFunctor B).obj y) u
    obtain ⟨w, rfl⟩ := (familyFunctor B).map_surjective v
    exact ⟨w, hv⟩

instance : (spine B).EssSurj where
  mem_essImage X := by
    let F := (OrderFamily.spine fun i : Fin (r + 1) => (⟨i⟩ : CollagePoints B)).objPreimage
      fun t => ⟨Fin.castSucc_lt_succ.le, X t⟩
    let i := (OrderFamily.spine fun i : Fin (r + 1) => (⟨i⟩ : CollagePoints B)).objObjPreimageIso
      fun t => ⟨Fin.castSucc_lt_succ.le, X t⟩
    exact ⟨ofFamily F, ⟨Pi.isoMk fun t => cellIso (Pi.isoApp i t)⟩⟩

instance : (spine B).IsEquivalence where

end Spine

end CollagePoint

/-! ### Products of points -/

namespace CollageProduct

variable {A B C : Collage k P} (Φ : CollageProduct A B C)

/-- The product of a composite on the left with a morphism. -/
@[reassoc]
theorem map_comp_left {i j : P} (h : i ≤ j) {X X' X'' : A.Cell i j h} (f : X ⟶ X')
    (f' : X' ⟶ X'') {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ.map h (f ≫ f') g = Φ.map h f (𝟙 Y) ≫ Φ.map h f' g := by
  rw [Φ.map_comp, Category.id_comp]

/-- The product of a morphism with a composite on the right. -/
@[reassoc]
theorem map_comp_right {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' Y'' : B.Cell i j h} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Φ.map h f (g ≫ g') = Φ.map h (𝟙 X) g ≫ Φ.map h f g' := by
  rw [Φ.map_comp, Category.id_comp]

/-- The exchange of products and composites is natural. -/
@[reassoc]
theorem map_interchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ X₂ : A.Cell i j h}
    (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h} (g : Y₁ ⟶ Y₂) {X₁' X₂' : A.Cell j l h'} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : B.Cell j l h'} (g' : Y₁' ⟶ Y₂') :
    C.mulHom h h' (Φ.map h f g) (Φ.map h' f' g') ≫ (Φ.interchange h h' X₂ Y₂ X₂' Y₂').hom =
      (Φ.interchange h h' X₁ Y₁ X₁' Y₁').hom ≫
        Φ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g') :=
  Φ.interchange_naturality h h' f g f' g'

/-- The exchange of products and composites is associative. -/
@[reassoc]
theorem assoc_interchange {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    C.mulHom (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom (𝟙 (Φ.obj h'' X'' Y'')) ≫
        (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom ≫
          Φ.map _ (A.assoc h h' h'' X X' X'').hom (B.assoc h h' h'' Y Y' Y'').hom =
      (C.assoc h h' h'' (Φ.obj h X Y) (Φ.obj h' X' Y') (Φ.obj h'' X'' Y'')).hom ≫
        C.mulHom h (h'.trans h'') (𝟙 (Φ.obj h X Y)) (Φ.interchange h' h'' X' Y' X'' Y'').hom ≫
          (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom := by
  rw [C.mulHom_id_right, C.mulHom_id_left]
  exact Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y''

/-- The product of two points. -/
def point (x : CollagePoint A) (y : CollagePoint B) : CollagePoint C where
  cell _ _ h := Φ.obj h (x.cell _ _ h) (y.cell _ _ h)
  compIso h h' := Φ.interchange h h' _ _ _ _ ≪≫ Φ.mapIso _ (x.compIso h h') (y.compIso h h')
  unitIso i := Φ.unitIso i ≪≫ Φ.mapIso _ (x.unitIso i) (y.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    rw [← C.mulHom_id_right, ← C.mulHom_id_left]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [C.mulHom_comp_left_assoc, ← Φ.map_id, Φ.map_interchange_assoc, Φ.map_comp, x.mul_assoc,
      y.mul_assoc, ← Φ.map_comp, ← Φ.map_comp, Φ.map_id, Φ.assoc_interchange_assoc,
      C.mulHom_comp_right_assoc, ← Φ.map_id, Φ.map_interchange_assoc]
  compIso_lu {i j} h := by
    rw [← C.mulHom_id_right]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [C.mulHom_comp_left_assoc, ← Φ.map_id, Φ.map_interchange_assoc, Φ.map_comp, x.mul_lu,
      y.mul_lu, Φ.map_id, C.mulHom_id_right]
    exact Φ.interchange_lu h (x.cell _ _ h) (y.cell _ _ h)
  compIso_ru {i j} h := by
    rw [← C.mulHom_id_left]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [C.mulHom_comp_right_assoc, ← Φ.map_id, Φ.map_interchange_assoc, Φ.map_comp, x.mul_ru,
      y.mul_ru, Φ.map_id, C.mulHom_id_left]
    exact Φ.interchange_ru h (x.cell _ _ h) (y.cell _ _ h)

/-- The product of two morphisms of points. -/
def pointMap {x x' : CollagePoint A} {y y' : CollagePoint B} (f : x ⟶ x') (g : y ⟶ y') :
    Φ.point x y ⟶ Φ.point x' y' where
  app _ _ h := Φ.map h (f.app _ _ h) (g.app _ _ h)
  comp_comm {i j l} h h' := by
    change ((Φ.interchange h h' _ _ _ _).hom ≫ Φ.map _ _ _) ≫ Φ.map _ _ _ =
      C.mulHom h h' (Φ.map h (f.app _ _ h) (g.app _ _ h)) (Φ.map h' (f.app _ _ h') (g.app _ _ h')) ≫
        (Φ.interchange h h' _ _ _ _).hom ≫ Φ.map _ _ _
    rw [Φ.map_interchange_assoc, Φ.map_comp, ← f.comp_comm, ← g.comp_comm,
      Category.assoc, Φ.map_comp]
  unit_comm i := by
    change ((Φ.unitIso i).hom ≫ Φ.map _ _ _) ≫ Φ.map _ _ _ = (Φ.unitIso i).hom ≫ Φ.map _ _ _
    rw [Category.assoc, Φ.map_comp, f.unit_comm, g.unit_comm]

end CollageProduct

end BraidedDualizability.TensModel
