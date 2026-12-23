import Canon.PrTensor.Presentation.Proofs.GridPoints.PlaneTensor
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData

/-!
# Points of grids

A point of a grid is a compatible family of points of its planes, one for every subset.  Points are
restricted strictly along maps of subsets and of both preorders.

## Main definitions

* `BraidedDualizability.BrTensModel.GridPoint`: the category of points of a grid.
* `BraidedDualizability.BrTensModel.GridPoint.restrict`: the restriction of points.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {n n' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q']

/-- A *point* of a grid: a point of every plane, with isomorphisms from the products of cells to
cells that respect all the structure. -/
structure GridPoint (L : GridData k n P Q) where
  /-- The point of the plane of a subset. -/
  point (S : Fin n → Bool) : PlanePoint (L.plane S)
  /-- The product of two cells. -/
  mulIso {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : (L.prod s).obj g h ((point T).cell i j h p q g) ((point U).cell i j h p q g) ≅
      (point W).cell i j h p q g
  /-- The unit cell. -/
  oneIso {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    (L.one hE).cell i j h p q g ≅ (point E).cell i j h p q g
  mulIso_comp {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {p q : Q} (g : p ≤ q) :
    ((((L.prod s).row p q g).interchange h h' _ _ _ _).hom ≫ (L.prod s).map g (h.trans h')
        (((point T).row p q g).compIso h h').hom (((point U).row p q g).compIso h h').hom) ≫
          (mulIso s (h.trans h') g).hom =
      ((L.plane W).row p q g).mulHom h h' (mulIso s h g).hom (mulIso s h' g).hom ≫
        (((point W).row p q g).compIso h h').hom
  mulIso_unit {T U W : Fin n → Bool} (s : IsColourSum T U W) (i : P) {p q : Q} (g : p ≤ q) :
    ((((L.prod s).row p q g).unitIso i).hom ≫ (L.prod s).map g le_rfl
        (((point T).row p q g).unitIso i).hom (((point U).row p q g).unitIso i).hom) ≫
          (mulIso s (le_refl i) g).hom = (((point W).row p q g).unitIso i).hom
  mulIso_vcomp {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) {p q r : Q}
    (g : p ≤ q) (g' : q ≤ r) :
    (((L.prod s).vinterchange g g' h _ _ _ _).hom ≫ (L.prod s).map (g.trans g') h
        ((point T).vcompIso g g' h).hom ((point U).vcompIso g g' h).hom) ≫
          (mulIso s h (g.trans g')).hom =
      ((L.plane W).vprod g g').map h (mulIso s h g).hom (mulIso s h g').hom ≫
        ((point W).vcompIso g g' h).hom
  mulIso_vunit {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) (p : Q) :
    (((L.prod s).vunitIso p h).hom ≫ (L.prod s).map le_rfl h ((point T).vunitIso p h).hom
        ((point U).vunitIso p h).hom) ≫ (mulIso s h (le_refl p)).hom =
      ((point W).vunitIso p h).hom
  oneIso_comp {E : Fin n → Bool} (hE : IsColourEmpty E) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {p q : Q} (g : p ≤ q) :
    (((L.one hE).row p q g).compIso h h').hom ≫ (oneIso hE (h.trans h') g).hom =
      ((L.plane E).row p q g).mulHom h h' (oneIso hE h g).hom (oneIso hE h' g).hom ≫
        (((point E).row p q g).compIso h h').hom
  oneIso_unit {E : Fin n → Bool} (hE : IsColourEmpty E) (i : P) {p q : Q} (g : p ≤ q) :
    (((L.one hE).row p q g).unitIso i).hom ≫ (oneIso hE (le_refl i) g).hom =
      (((point E).row p q g).unitIso i).hom
  oneIso_vcomp {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) {p q r : Q}
    (g : p ≤ q) (g' : q ≤ r) :
    ((L.one hE).vcompIso g g' h).hom ≫ (oneIso hE h (g.trans g')).hom =
      ((L.plane E).vprod g g').map h (oneIso hE h g).hom (oneIso hE h g').hom ≫
        ((point E).vcompIso g g' h).hom
  oneIso_vunit {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) (p : Q) :
    ((L.one hE).vunitIso p h).hom ≫ (oneIso hE h (le_refl p)).hom = ((point E).vunitIso p h).hom
  mulIso_α {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    (L.prod b).map g h (mulIso a h g).hom (𝟙 ((point V).cell i j h p q g)) ≫ (mulIso b h g).hom =
      (L.α a b c d g h _ _ _).hom ≫
        (L.prod d).map g h (𝟙 ((point T).cell i j h p q g)) (mulIso c h g).hom ≫ (mulIso d h g).hom
  mulIso_σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) {i j : P}
    (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    (L.σ a b g h _ _).hom ≫ (mulIso b h g).hom = (mulIso a h g).hom
  mulIso_υ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) {i j : P}
    (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    (L.prod a).map g h (oneIso hE h g).hom (𝟙 ((point S).cell i j h p q g)) ≫ (mulIso a h g).hom =
      (L.υ hE a g h _).hom

namespace GridPoint

variable {L : GridData k n P Q}

/-- The cell of a point at a subset and a box. -/
abbrev cell (x : GridPoint L) (S : Fin n → Bool) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) :
    (L.plane S).Cell i j h p q g :=
  (x.point S).cell i j h p q g

/-- A morphism of points of a grid. -/
@[ext]
structure Hom (x y : GridPoint L) where
  /-- The morphism of the points of the plane of a subset. -/
  app (S : Fin n → Bool) : x.point S ⟶ y.point S
  mulIso_comm {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : (x.mulIso s h g).hom ≫ (app W).box h g =
      (L.prod s).map g h ((app T).box h g) ((app U).box h g) ≫ (y.mulIso s h g).hom
  oneIso_comm {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : (x.oneIso hE h g).hom ≫ (app E).box h g = (y.oneIso hE h g).hom

attribute [reassoc] Hom.mulIso_comm Hom.oneIso_comm

instance : Category (GridPoint L) where
  Hom := Hom
  id x :=
    { app := fun S => 𝟙 (x.point S)
      mulIso_comm := fun s i j h p q g => by
        rw [PlanePoint.id_box, PlanePoint.id_box, PlanePoint.id_box, PlaneProduct.map_id,
          Category.id_comp, Category.comp_id]
      oneIso_comm := fun _ _ _ _ _ _ _ => Category.comp_id _ }
  comp f g :=
    { app := fun S => f.app S ≫ g.app S
      mulIso_comm := fun s i j h p q e => by
        rw [PlanePoint.comp_box, PlanePoint.comp_box, PlanePoint.comp_box,
          ← PlaneProduct.map_comp, f.mulIso_comm_assoc, g.mulIso_comm, Category.assoc]
      oneIso_comm := fun hE i j h p q e => by
        rw [PlanePoint.comp_box, f.oneIso_comm_assoc, g.oneIso_comm] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- The component of a morphism of points at a subset and a box. -/
abbrev Hom.box {x y : GridPoint L} (f : x ⟶ y) (S : Fin n → Bool) {i j : P} (h : i ≤ j) {p q : Q}
    (g : p ≤ q) : x.cell S h g ⟶ y.cell S h g :=
  (f.app S).box h g

/-- Morphisms of points of grids are equal if their components are. -/
@[ext]
theorem hom_ext {x y : GridPoint L} {f g : x ⟶ y} (h : ∀ S, f.app S = g.app S) : f = g :=
  Hom.ext (funext h)

variable (L) in
/-- The restriction of the points of a grid along a map of subsets and monotone maps. -/
@[simps]
def restrict (φ : ColourMap n' n) (f : P' →o P) (e : Q' →o Q) :
    GridPoint L ⥤ GridPoint (L.pullback φ f e) where
  obj x :=
    { point := fun S => (x.point (φ.toFun S)).restrict f e
      mulIso := fun s i j h p q g => x.mulIso (φ.map_sum s) (f.monotone h) (e.monotone g)
      oneIso := fun hE i j h p q g => x.oneIso (φ.map_empty hE) (f.monotone h) (e.monotone g)
      mulIso_comp := fun s i j l h h' p q g =>
        x.mulIso_comp (φ.map_sum s) (f.monotone h) (f.monotone h') (e.monotone g)
      mulIso_unit := fun s i p q g => x.mulIso_unit (φ.map_sum s) (f i) (e.monotone g)
      mulIso_vcomp := fun s i j h p q r g g' =>
        x.mulIso_vcomp (φ.map_sum s) (f.monotone h) (e.monotone g) (e.monotone g')
      mulIso_vunit := fun s i j h p => x.mulIso_vunit (φ.map_sum s) (f.monotone h) (e p)
      oneIso_comp := fun hE i j l h h' p q g =>
        x.oneIso_comp (φ.map_empty hE) (f.monotone h) (f.monotone h') (e.monotone g)
      oneIso_unit := fun hE i p q g => x.oneIso_unit (φ.map_empty hE) (f i) (e.monotone g)
      oneIso_vcomp := fun hE i j h p q r g g' =>
        x.oneIso_vcomp (φ.map_empty hE) (f.monotone h) (e.monotone g) (e.monotone g')
      oneIso_vunit := fun hE i j h p => x.oneIso_vunit (φ.map_empty hE) (f.monotone h) (e p)
      mulIso_α := fun a b c d i j h p q g => x.mulIso_α (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
        (φ.map_sum d) (f.monotone h) (e.monotone g)
      mulIso_σ := fun a b i j h p q g =>
        x.mulIso_σ (φ.map_sum a) (φ.map_sum b) (f.monotone h) (e.monotone g)
      mulIso_υ := fun hE a i j h p q g =>
        x.mulIso_υ (φ.map_empty hE) (φ.map_sum a) (f.monotone h) (e.monotone g) }
  map u :=
    { app := fun S => (PlanePoint.restrictFunctor _ f e).map (u.app (φ.toFun S))
      mulIso_comm := fun s i j h p q g =>
        u.mulIso_comm (φ.map_sum s) (f.monotone h) (e.monotone g)
      oneIso_comm := fun hE i j h p q g =>
        u.oneIso_comm (φ.map_empty hE) (f.monotone h) (e.monotone g) }

end GridPoint

end BraidedDualizability.BrTensModel
