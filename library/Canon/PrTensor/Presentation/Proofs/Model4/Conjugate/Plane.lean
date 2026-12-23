import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Collage
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas

/-!
# Planes pulled back along equivalences

Collages on the rows with morphisms of equivalences into those of a plane, and bifunctors and
units along the second direction which these morphisms carry to those of the plane, form a plane
in exactly one way for which they are a morphism of planes.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneSource`: the data.
* `BraidedDualizability.BrTensModel.PlaneSource.plane`: the induced plane, with
  `BraidedDualizability.BrTensModel.PlaneSource.toHom` the morphism out of it.

## Main results

* `BraidedDualizability.BrTensModel.PlaneSource.plane_ofHom`,
  `BraidedDualizability.BrTensModel.PlaneSource.plane_eq_of_heq`: a plane mapping by equivalences
  is the induced one.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q']

/-- Data inducing a plane along equivalences to the boxes of a given one. -/
structure PlaneSource (A : Plane k P Q) where
  /-- The collages on the rows. -/
  row : ∀ (p q : Q), p ≤ q → Collage k P
  /-- The morphisms into the rows of the plane. -/
  hom : ∀ (p q : Q) (g : p ≤ q), CollageHom (row p q g) (A.row p q g)
  /-- They are equivalences on every box. -/
  isEquivalence : ∀ (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j),
    ((hom p q g).app i j h).IsEquivalence
  /-- The compositions along `Q`. -/
  prod : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
    ProductTarget (A.vprod g g') (hom p q g) (hom q r g') (hom p r (g.trans g'))
  /-- The units along `Q`. -/
  point : ∀ p : Q, PointTarget (A.vpoint p) (hom p p le_rfl)

namespace PlaneSource

/-- The morphisms into the rows are equivalences on every box, as instances. -/
instance instIsEquivalence {A : Plane k P Q} (T : PlaneSource A) (p q : Q) (g : p ≤ q) (i j : P)
    (h : i ≤ j) : ((T.hom p q g).app i j h).IsEquivalence :=
  T.isEquivalence p q g i j h

variable {A : Plane k P Q} (T : PlaneSource A)

/-- The data of a column. -/
abbrev colSource (i j : P) (h : i ≤ j) : CollageSource (A.col i j h) where
  hom p q g := (T.row p q g).hom i j h
  app p q g := (T.hom p q g).app i j h
  cocontinuous p q g := (T.hom p q g).cocontinuous i j h
  isEquivalence p q g := T.isEquivalence p q g i j h
  comp g g' := (T.prod g g').functor i j h
  unit p := (T.point p).cell i j h
  μ g g' X Y := (T.prod g g').ν h X Y
  ε p := (T.point p).cellIso h
  μ_naturality_left g g' X X' f Y := by
    have e := (T.prod g g').ν_naturality h f (𝟙 Y)
    simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, Category.comp_id] at e
    exact e
  μ_naturality_right g g' X Y Y' f := by
    have e := (T.prod g g').ν_naturality h (𝟙 X) f
    simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at e
    exact e

/-- The induced associator along `Q`. -/
def vassoc {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    (X : (T.row p q g).Cell i j h) (Y : (T.row q r g').Cell i j h)
    (Z : (T.row r s g'').Cell i j h) :
    (T.prod (g.trans g') g'').obj h ((T.prod g g').obj h X Y) Z ≅
      (T.prod g (g'.trans g'')).obj h X ((T.prod g' g'').obj h Y Z) :=
  (T.colSource i j h).assoc g g' g'' X Y Z

/-- The comparison respects the associators along `Q`. -/
theorem ν_assoc {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    (X : (T.row p q g).Cell i j h) (Y : (T.row q r g').Cell i j h)
    (Z : (T.row r s g'').Cell i j h) :
    (A.vprod (g.trans g') g'').map h ((T.prod g g').ν h X Y).hom (𝟙 _) ≫
        ((T.prod (g.trans g') g'').ν h _ Z).hom ≫
          ((T.hom p s ((g.trans g').trans g'')).app i j h).map (T.vassoc g g' g'' h X Y Z).hom =
      (A.vassoc g g' g'' h _ _ _).hom ≫
        (A.vprod g (g'.trans g'')).map h (𝟙 _) ((T.prod g' g'').ν h Y Z).hom ≫
          ((T.prod g (g'.trans g'')).ν h X _).hom := by
  have e := (T.colSource i j h).toHom.μ_assoc g g' g'' X Y Z
  simp only [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at e
  exact e

/-- The associator along `Q` of the plane is natural. -/
theorem assoc_map {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'} (f' : Y ⟶ Y')
    {Z Z' : A.Cell i j h r s g''} (f'' : Z ⟶ Z') :
    (A.vprod (g.trans g') g'').map h ((A.vprod g g').map h f f') f'' ≫
        (A.vassoc g g' g'' h X' Y' Z').hom =
      (A.vassoc g g' g'' h X Y Z).hom ≫
        (A.vprod g (g'.trans g'')).map h f ((A.vprod g' g'').map h f' f'') :=
  (A.col i j h).assoc_naturality g g' g'' f f' f''

/-- The induced associator along `Q` commutes with composition along `P`. -/
theorem assoc_comp {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (X : (T.row p q g).Cell i j h) (Y : (T.row q r g').Cell i j h)
    (Z : (T.row r s g'').Cell i j h) (X' : (T.row p q g).Cell j l h')
    (Y' : (T.row q r g').Cell j l h') (Z' : (T.row r s g'').Cell j l h') :
    ((T.prod (g.trans g') g'').interchange h h' ((T.prod g g').obj h X Y) Z
          ((T.prod g g').obj h' X' Y') Z').hom ≫
        (T.prod (g.trans g') g'').map (h.trans h')
            ((T.prod g g').interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (T.vassoc g g' g'' (h.trans h') ((T.row p q g).mul h h' X X')
            ((T.row q r g').mul h h' Y Y') ((T.row r s g'').mul h h' Z Z')).hom =
      (T.row p s ((g.trans g').trans g'')).mulHom h h'
          (T.vassoc g g' g'' h X Y Z).hom (T.vassoc g g' g'' h' X' Y' Z').hom ≫
        ((T.prod g (g'.trans g'')).interchange h h' X ((T.prod g' g'').obj h Y Z) X'
          ((T.prod g' g'').obj h' Y' Z')).hom ≫
          (T.prod g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((T.prod g' g'').interchange h h' Y Z Y' Z').hom := by
  have n₁ := (A.vprod (g.trans g') g'').interchange_naturality h h'
    ((T.prod g g').ν h X Y).hom (𝟙 (((T.hom r s g'').app i j h).obj Z))
    ((T.prod g g').ν h' X' Y').hom (𝟙 (((T.hom r s g'').app j l h').obj Z'))
  rw [Collage.mulHom_id] at n₁
  have n₂ := (A.vprod g (g'.trans g'')).interchange_naturality h h'
    (𝟙 (((T.hom p q g).app i j h).obj X)) ((T.prod g' g'').ν h Y Z).hom
    (𝟙 (((T.hom p q g).app j l h').obj X')) ((T.prod g' g'').ν h' Y' Z').hom
  rw [Collage.mulHom_id] at n₂
  apply ((T.hom p s ((g.trans g').trans g'')).app i l (h.trans h')).map_injective
  rw [← cancel_epi ((T.hom p s _).μ h h' _ _).hom,
    ← cancel_epi ((A.row p s ((g.trans g').trans g'')).mulHom h h'
      ((T.prod (g.trans g') g'').ν h _ _).hom ((T.prod (g.trans g') g'').ν h' _ _).hom),
    ← cancel_epi ((A.row p s ((g.trans g').trans g'')).mulHom h h'
      ((A.vprod (g.trans g') g'').mapIso h ((T.prod g g').ν h X Y) (Iso.refl _)).hom
      ((A.vprod (g.trans g') g'').mapIso h' ((T.prod g g').ν h' X' Y') (Iso.refl _)).hom)]
  simp only [Functor.map_comp, CollageProduct.mapIso_hom, Iso.refl_hom]
  rw [← reassoc_of% ((T.prod (g.trans g') g'').ν_comp h h' _ Z _ Z'),
    ← reassoc_of% ((T.prod (g.trans g') g'').ν_naturality (h.trans h') _ _)]
  erw [reassoc_of% n₁]
  simp only [CollageProduct.map_comp_assoc, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.prod g g').ν_comp h h' X Y X' Y',
    ← Category.id_comp (((T.hom r s g'').μ h h' Z Z').hom), ← CollageProduct.map_comp_assoc,
    ← Category.comp_id (((T.hom r s g'').μ h h' Z Z').hom), ← CollageProduct.map_comp_assoc,
    T.ν_assoc g g' g'' (h.trans h'),
    reassoc_of% (assoc_map g g' g'' (h.trans h') ((T.hom p q g).μ h h' X X').hom
      ((T.hom q r g').μ h h' Y Y').hom ((T.hom r s g'').μ h h' Z Z').hom),
    reassoc_of% (A.vassoc_comp g g' g'' h h' _ _ _ _ _ _),
    ← reassoc_of% ((T.hom p s ((g.trans g').trans g'')).μ_naturality h h'
      (T.vassoc g g' g'' h X Y Z).hom (T.vassoc g g' g'' h' X' Y' Z').hom)]
  simp only [Collage.mulHom_comp_assoc]
  rw [T.ν_assoc g g' g'' h, T.ν_assoc g g' g'' h']
  simp only [← Collage.mulHom_comp_assoc]
  rw [← reassoc_of% ((T.prod g (g'.trans g'')).ν_comp h h' X _ X' _),
    ← (T.prod g (g'.trans g'')).ν_naturality (h.trans h') _ _]
  erw [reassoc_of% n₂]
  simp only [CollageProduct.map_comp_assoc, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.prod g' g'').ν_comp h h' Y Z Y' Z']

/-- The induced associator along `Q` respects units along `P`. -/
theorem assoc_unit {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (i : P) :
    ((T.prod (g.trans g') g'').unitIso i).hom ≫
        (T.prod (g.trans g') g'').map le_rfl ((T.prod g g').unitIso i).hom (𝟙 _) ≫
          (T.vassoc g g' g'' le_rfl ((T.row p q g).unit i)
            ((T.row q r g').unit i) ((T.row r s g'').unit i)).hom =
      ((T.prod g (g'.trans g'')).unitIso i).hom ≫
        (T.prod g (g'.trans g'')).map le_rfl (𝟙 _) ((T.prod g' g'').unitIso i).hom := by
  apply ((T.hom p s ((g.trans g').trans g'')).app i i le_rfl).map_injective
  rw [← cancel_epi ((T.hom p s _).ε i).hom]
  simp only [Functor.map_comp]
  rw [← reassoc_of% ((T.prod (g.trans g') g'').ν_unit i),
    ← reassoc_of% ((T.prod (g.trans g') g'').ν_naturality le_rfl _ _)]
  simp only [CollageProduct.map_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.prod g g').ν_unit i]
  rw [← Category.id_comp ((T.hom r s g'').ε i).hom, ← CollageProduct.map_comp_assoc,
    ← Category.comp_id ((T.hom r s g'').ε i).hom, ← CollageProduct.map_comp_assoc,
    T.ν_assoc g g' g'' le_rfl,
    reassoc_of% (assoc_map g g' g'' le_rfl ((T.hom p q g).ε i).hom ((T.hom q r g').ε i).hom
      ((T.hom r s g'').ε i).hom),
    reassoc_of% (A.vassoc_unit g g' g'' i),
    ← reassoc_of% ((T.prod g (g'.trans g'')).ν_unit i),
    ← (T.prod g (g'.trans g'')).ν_naturality le_rfl _ _]
  simp only [CollageProduct.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  rw [← (T.prod g' g'').ν_unit i]

/-- The induced left unitor along `Q`. -/
def vleftUnitor {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    ((T.prod le_rfl g).functor i j h).obj ((T.point p).cell i j h) ≅ 𝟭 _ :=
  (T.colSource i j h).leftUnitor g

/-- The induced right unitor along `Q`. -/
def vrightUnitor {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    ((T.prod g le_rfl).functor i j h).flip.obj ((T.point q).cell i j h) ≅ 𝟭 _ :=
  (T.colSource i j h).rightUnitor g

/-- The comparison respects the left unitors along `Q`. -/
theorem ν_lu {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (T.row p q g).Cell i j h) :
    (A.vprod le_rfl g).map h ((T.point p).cellIso h).hom (𝟙 _) ≫
        ((T.prod le_rfl g).ν h ((T.point p).cell i j h) X).hom ≫
          ((T.hom p q g).app i j h).map ((T.vleftUnitor g h).hom.app X) =
      (A.vleftUnitor g h).hom.app (((T.hom p q g).app i j h).obj X) := by
  have e := (T.colSource i j h).toHom.μ_lu g X
  rw [← Collage.mulHom_id_right] at e
  exact e

/-- The comparison respects the right unitors along `Q`. -/
theorem ν_ru {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (T.row p q g).Cell i j h) :
    (A.vprod g le_rfl).map h (𝟙 _) ((T.point q).cellIso h).hom ≫
        ((T.prod g le_rfl).ν h X ((T.point q).cell i j h)).hom ≫
          ((T.hom p q g).app i j h).map ((T.vrightUnitor g h).hom.app X) =
      (A.vrightUnitor g h).hom.app (((T.hom p q g).app i j h).obj X) := by
  have e := (T.colSource i j h).toHom.μ_ru g X
  rw [← Collage.mulHom_id_left] at e
  exact e

/-- The left unitor along `Q` of the plane is natural. -/
theorem lu_map {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : A.Cell i j h p q g}
    (f : X ⟶ X') :
    (A.vprod le_rfl g).map h (𝟙 _) f ≫ (A.vleftUnitor g h).hom.app X' =
      (A.vleftUnitor g h).hom.app X ≫ f := by
  have e := (A.col i j h).lu_naturality g f
  simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  exact e

/-- The right unitor along `Q` of the plane is natural. -/
theorem ru_map {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : A.Cell i j h p q g}
    (f : X ⟶ X') :
    (A.vprod g le_rfl).map h f (𝟙 _) ≫ (A.vrightUnitor g h).hom.app X' =
      (A.vrightUnitor g h).hom.app X ≫ f := by
  have e := (A.col i j h).ru_naturality g f
  simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, Category.comp_id]
  exact e

/-- The induced left unitor along `Q` commutes with composition along `P`. -/
theorem leftUnitor_comp {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (T.row p q g).Cell i j h) (X' : (T.row p q g).Cell j l h') :
    ((T.prod le_rfl g).interchange h h' ((T.point p).cell i j h) X ((T.point p).cell j l h')
          X').hom ≫
        (T.prod le_rfl g).map (h.trans h') ((T.point p).compIso h h').hom (𝟙 _) ≫
          (T.vleftUnitor g (h.trans h')).hom.app ((T.row p q g).mul h h' X X') =
      (T.row p q g).mulHom h h' ((T.vleftUnitor g h).hom.app X)
        ((T.vleftUnitor g h').hom.app X') := by
  have n₁ := (A.vprod le_rfl g).interchange_naturality h h'
    ((T.point p).cellIso h).hom (𝟙 (((T.hom p q g).app i j h).obj X))
    ((T.point p).cellIso h').hom (𝟙 (((T.hom p q g).app j l h').obj X'))
  rw [Collage.mulHom_id] at n₁
  apply ((T.hom p q g).app i l (h.trans h')).map_injective
  rw [← cancel_epi ((T.hom p q g).μ h h' _ _).hom,
    ← cancel_epi ((A.row p q g).mulHom h h' ((T.prod le_rfl g).ν h _ _).hom
      ((T.prod le_rfl g).ν h' _ _).hom),
    ← cancel_epi ((A.row p q g).mulHom h h'
      ((A.vprod le_rfl g).mapIso h ((T.point p).cellIso h) (Iso.refl _)).hom
      ((A.vprod le_rfl g).mapIso h' ((T.point p).cellIso h') (Iso.refl _)).hom)]
  simp only [Functor.map_comp, CollageProduct.mapIso_hom, Iso.refl_hom]
  rw [← reassoc_of% ((T.prod le_rfl g).ν_comp h h' _ X _ X'),
    ← reassoc_of% ((T.prod le_rfl g).ν_naturality (h.trans h') _ _)]
  erw [reassoc_of% n₁]
  simp only [CollageProduct.map_comp_assoc, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.point p).cellIso_comp h h', ← Category.comp_id ((T.hom p q g).μ h h' X X').hom,
    ← CollageProduct.map_comp_assoc, T.ν_lu g (h.trans h')]
  rw [show (A.vprod le_rfl g).map (h.trans h') ((A.vpoint p).compIso h h').hom
      ((T.hom p q g).μ h h' X X').hom =
    (A.vprod le_rfl g).map (h.trans h') ((A.vpoint p).compIso h h').hom (𝟙 _) ≫
      (A.vprod le_rfl g).map (h.trans h') (𝟙 _) ((T.hom p q g).μ h h' X X').hom by
    rw [CollageProduct.map_comp, Category.comp_id, Category.id_comp]]
  rw [Category.assoc, lu_map, reassoc_of% (A.vleftUnitor_comp g h h'
    (((T.hom p q g).app i j h).obj X)
      (((T.hom p q g).app j l h').obj X')),
    ← (T.hom p q g).μ_naturality h h']
  simp only [Collage.mulHom_comp_assoc]
  rw [T.ν_lu g h, T.ν_lu g h']
  rfl

/-- The induced right unitor along `Q` commutes with composition along `P`. -/
theorem rightUnitor_comp {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (T.row p q g).Cell i j h) (X' : (T.row p q g).Cell j l h') :
    ((T.prod g le_rfl).interchange h h' X ((T.point q).cell i j h) X'
          ((T.point q).cell j l h')).hom ≫
        (T.prod g le_rfl).map (h.trans h') (𝟙 _) ((T.point q).compIso h h').hom ≫
          (T.vrightUnitor g (h.trans h')).hom.app ((T.row p q g).mul h h' X X') =
      (T.row p q g).mulHom h h' ((T.vrightUnitor g h).hom.app X)
        ((T.vrightUnitor g h').hom.app X') := by
  have n₁ := (A.vprod g le_rfl).interchange_naturality h h'
    (𝟙 (((T.hom p q g).app i j h).obj X)) ((T.point q).cellIso h).hom
    (𝟙 (((T.hom p q g).app j l h').obj X')) ((T.point q).cellIso h').hom
  rw [Collage.mulHom_id] at n₁
  apply ((T.hom p q g).app i l (h.trans h')).map_injective
  rw [← cancel_epi ((T.hom p q g).μ h h' _ _).hom,
    ← cancel_epi ((A.row p q g).mulHom h h' ((T.prod g le_rfl).ν h _ _).hom
      ((T.prod g le_rfl).ν h' _ _).hom),
    ← cancel_epi ((A.row p q g).mulHom h h'
      ((A.vprod g le_rfl).mapIso h (Iso.refl _) ((T.point q).cellIso h)).hom
      ((A.vprod g le_rfl).mapIso h' (Iso.refl _) ((T.point q).cellIso h')).hom)]
  simp only [Functor.map_comp, CollageProduct.mapIso_hom, Iso.refl_hom]
  rw [← reassoc_of% ((T.prod g le_rfl).ν_comp h h' X _ X' _),
    ← reassoc_of% ((T.prod g le_rfl).ν_naturality (h.trans h') _ _)]
  erw [reassoc_of% n₁]
  simp only [CollageProduct.map_comp_assoc, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.point q).cellIso_comp h h', ← Category.comp_id ((T.hom p q g).μ h h' X X').hom,
    ← CollageProduct.map_comp_assoc, T.ν_ru g (h.trans h')]
  rw [show (A.vprod g le_rfl).map (h.trans h') ((T.hom p q g).μ h h' X X').hom
      ((A.vpoint q).compIso h h').hom =
    (A.vprod g le_rfl).map (h.trans h') (𝟙 _) ((A.vpoint q).compIso h h').hom ≫
      (A.vprod g le_rfl).map (h.trans h') ((T.hom p q g).μ h h' X X').hom (𝟙 _) by
    rw [CollageProduct.map_comp, Category.comp_id, Category.id_comp]]
  rw [Category.assoc, ru_map, reassoc_of% (A.vrightUnitor_comp g h h'
    (((T.hom p q g).app i j h).obj X)
      (((T.hom p q g).app j l h').obj X')),
    ← (T.hom p q g).μ_naturality h h']
  simp only [Collage.mulHom_comp_assoc]
  rw [T.ν_ru g h, T.ν_ru g h']
  rfl

/-- The induced left unitor along `Q` respects units along `P`. -/
theorem leftUnitor_unit {p q : Q} (g : p ≤ q) (i : P) :
    ((T.prod le_rfl g).unitIso i).hom ≫
        (T.prod le_rfl g).map le_rfl ((T.point p).unitIso i).hom (𝟙 _) ≫
          (T.vleftUnitor g le_rfl).hom.app ((T.row p q g).unit i) = 𝟙 _ := by
  apply ((T.hom p q g).app i i le_rfl).map_injective
  rw [← cancel_epi ((T.hom p q g).ε i).hom]
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← reassoc_of% ((T.prod le_rfl g).ν_unit i),
    ← reassoc_of% ((T.prod le_rfl g).ν_naturality le_rfl _ _)]
  simp only [CollageProduct.map_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.point p).cellIso_unit i, ← Category.comp_id ((T.hom p q g).ε i).hom,
    ← CollageProduct.map_comp_assoc, T.ν_lu g le_rfl,
    show (A.vprod le_rfl g).map le_rfl ((A.vpoint p).unitIso i).hom ((T.hom p q g).ε i).hom =
      (A.vprod le_rfl g).map le_rfl ((A.vpoint p).unitIso i).hom (𝟙 _) ≫
        (A.vprod le_rfl g).map le_rfl (𝟙 _) ((T.hom p q g).ε i).hom by
      rw [CollageProduct.map_comp, Category.comp_id, Category.id_comp],
    Category.assoc, lu_map, reassoc_of% (A.vleftUnitor_unit g i)]
  exact (Category.comp_id _).symm

/-- The induced right unitor along `Q` respects units along `P`. -/
theorem rightUnitor_unit {p q : Q} (g : p ≤ q) (i : P) :
    ((T.prod g le_rfl).unitIso i).hom ≫
        (T.prod g le_rfl).map le_rfl (𝟙 _) ((T.point q).unitIso i).hom ≫
          (T.vrightUnitor g le_rfl).hom.app ((T.row p q g).unit i) = 𝟙 _ := by
  apply ((T.hom p q g).app i i le_rfl).map_injective
  rw [← cancel_epi ((T.hom p q g).ε i).hom]
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← reassoc_of% ((T.prod g le_rfl).ν_unit i),
    ← reassoc_of% ((T.prod g le_rfl).ν_naturality le_rfl _ _)]
  simp only [CollageProduct.map_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← (T.point q).cellIso_unit i, ← Category.comp_id ((T.hom p q g).ε i).hom,
    ← CollageProduct.map_comp_assoc, T.ν_ru g le_rfl,
    show (A.vprod g le_rfl).map le_rfl ((T.hom p q g).ε i).hom ((A.vpoint q).unitIso i).hom =
      (A.vprod g le_rfl).map le_rfl (𝟙 _) ((A.vpoint q).unitIso i).hom ≫
        (A.vprod g le_rfl).map le_rfl ((T.hom p q g).ε i).hom (𝟙 _) by
      rw [CollageProduct.map_comp, Category.comp_id, Category.id_comp],
    Category.assoc, ru_map, reassoc_of% (A.vrightUnitor_unit g i)]
  exact (Category.comp_id _).symm

/-- The induced plane. -/
def plane : Plane k P Q where
  row := T.row
  vprod g g' := (T.prod g g').product
  vpoint p := (T.point p).point
  vassoc g g' g'' _ _ h X Y Z := T.vassoc g g' g'' h X Y Z
  vassoc_naturality_left g g' g'' i j h :=
    (T.colSource i j h).collage.assoc_naturality_left g g' g''
  vassoc_naturality_middle g g' g'' i j h :=
    (T.colSource i j h).collage.assoc_naturality_middle g g' g''
  vassoc_naturality_right g g' g'' i j h :=
    (T.colSource i j h).collage.assoc_naturality_right g g' g''
  vleftUnitor g _ _ h := T.vleftUnitor g h
  vrightUnitor g _ _ h := T.vrightUnitor g h
  vpentagon g g' g'' e i j h := (T.colSource i j h).collage.pentagon g g' g'' e
  vtriangle g g' i j h := (T.colSource i j h).collage.triangle g g'
  vassoc_comp g g' g'' _ _ _ h h' := T.assoc_comp g g' g'' h h'
  vassoc_unit g g' g'' := T.assoc_unit g g' g''
  vleftUnitor_comp g _ _ _ h h' := T.leftUnitor_comp g h h'
  vrightUnitor_comp g _ _ _ h h' := T.rightUnitor_comp g h h'
  vleftUnitor_unit g := T.leftUnitor_unit g
  vrightUnitor_unit g := T.rightUnitor_unit g

/-- The morphism out of the induced plane. -/
def toHom : PlaneHom T.plane A where
  row := T.hom
  vμ g g' _ _ h X Y := (T.prod g g').ν h X Y
  vε p _ _ h := (T.point p).cellIso h
  vequiv p i j h := T.isEquivalence p p le_rfl i j h
  vμ_naturality_left g g' i j h := (T.colSource i j h).toHom.μ_naturality_left g g'
  vμ_naturality_right g g' i j h := (T.colSource i j h).toHom.μ_naturality_right g g'
  vμ_comp g g' _ _ _ h h' := (T.prod g g').ν_comp h h'
  vμ_unit g g' := (T.prod g g').ν_unit
  vε_comp p _ _ _ h h' := (T.point p).cellIso_comp h h'
  vε_unit p := (T.point p).cellIso_unit
  vμ_assoc g g' g'' i j h := (T.colSource i j h).toHom.μ_assoc g g' g''
  vμ_lu g i j h := (T.colSource i j h).toHom.μ_lu g
  vμ_ru g i j h := (T.colSource i j h).toHom.μ_ru g

/-- The morphism out of the induced plane consists of equivalences. -/
instance isEquivalence_toHom (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j) :
    ((T.toHom.row p q g).app i j h).IsEquivalence :=
  T.isEquivalence p q g i j h

/-- Restriction along monotone maps of both preorders. -/
def restrict (f : P' →o P) (e : Q' →o Q) : PlaneSource (A.restrict f e) where
  row p q g := (T.row (e p) (e q) (e.monotone g)).restrict f
  hom p q g := (T.hom (e p) (e q) (e.monotone g)).restrict f
  isEquivalence p q g i j h :=
    T.isEquivalence (e p) (e q) (e.monotone g) (f i) (f j) (f.monotone h)
  prod g g' := (T.prod (e.monotone g) (e.monotone g')).restrict f
  point p := (T.point (e p)).restrict f

omit T in
/-- The data of a morphism of planes whose functors are equivalences. -/
abbrev ofHom {B : Plane k P Q} (F : PlaneHom B A)
    [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence] : PlaneSource A where
  row := B.row
  hom := F.row
  isEquivalence _ _ _ _ _ _ := inferInstance
  prod g g' := ProductTarget.ofHom (F.prodHom g g')
  point p := ⟨(B.vpoint p).cell, fun h ↦ F.vε p h⟩

omit T in
/-- A plane mapping by equivalences is the induced one. -/
theorem plane_ofHom {B : Plane k P Q} (F : PlaneHom B A)
    [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence] : (ofHom F).plane = B := by
  have (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) :
      ((F.col i j h).app p q g).IsEquivalence :=
    inferInstanceAs ((F.row p q g).app i j h).IsEquivalence
  have hcol : ∀ i j h, ((ofHom F).colSource i j h).collage = B.col i j h := fun i j h ↦
    CollageSource.collage_ofHom (F.col i j h)
  refine Plane.ext_of_heq (fun _ _ _ ↦ rfl)
    (fun g g' ↦ heq_of_eq (ProductTarget.product_ofHom (F.prodHom g g'))) (fun p ↦ heq_of_eq ?_)
    (fun {p q r s} g g' g'' {i j} h ↦ ?_) (fun {p q} g {i j} h ↦ ?_) fun {p q} g {i j} h ↦ ?_
  · exact PointTarget.point_mk (B.vpoint p) (fun h ↦ F.vε p h) (fun h h' ↦ F.vε_comp p h h')
      fun i ↦ F.vε_unit p i
  · exact congr_arg_heq (fun C : Collage k Q ↦ C.assoc g g' g'') (hcol i j h)
  · exact congr_arg_heq (fun C : Collage k Q ↦ C.leftUnitor g) (hcol i j h)
  · exact congr_arg_heq (fun C : Collage k Q ↦ C.rightUnitor g) (hcol i j h)

/-- A plane mapping by equivalences with the prescribed data is the induced one, and its
morphism is the one out of the induced plane. -/
theorem plane_eq_of_heq {B : Plane k P Q} (F : PlaneHom B A)
    (hrow : ∀ p q g, T.row p q g = B.row p q g) (hhom : ∀ p q g, HEq (T.hom p q g) (F.row p q g))
    (hfun : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
      HEq (T.prod g g').functor (B.vprod g g').functor)
    (hν : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
      HEq (@ProductTarget.ν _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T.prod g g'))
        fun {i j : P} (h : i ≤ j) (X : B.Cell i j h p q g) (Y : B.Cell i j h q r g') ↦
          F.vμ g g' h X Y)
    (hcell : ∀ p : Q, HEq (T.point p).cell (B.vpoint p).cell)
    (hcellIso : ∀ p : Q, HEq (@PointTarget.cellIso _ _ _ _ _ _ _ _ (T.point p))
      fun {i j : P} (h : i ≤ j) ↦ F.vε p h) :
    T.plane = B ∧ HEq T.toHom F := by
  obtain ⟨R, H, hE, π, π₀⟩ := T
  obtain rfl : R = B.row := funext fun p ↦ funext fun q ↦ funext fun g ↦ hrow p q g
  obtain rfl : H = F.row := funext fun p ↦ funext fun q ↦ funext fun g ↦ eq_of_heq (hhom p q g)
  have := hE
  obtain rfl : @π = fun {p q r} g g' ↦ ProductTarget.ofHom (F.prodHom g g') := by
    funext p q r g g'
    have a : HEq (π g g').functor (B.vprod g g').functor := hfun g g'
    have b : HEq (@ProductTarget.ν _ _ _ _ _ _ _ _ _ _ _ _ _ _ (π g g'))
        fun {i j : P} (h : i ≤ j) (X : B.Cell i j h p q g) (Y : B.Cell i j h q r g') ↦
          F.vμ g g' h X Y := hν g g'
    generalize π g g' = t at a b
    obtain ⟨f, ν, _⟩ := t
    cases a
    cases b
    rfl
  obtain rfl : π₀ = fun p ↦ ⟨(B.vpoint p).cell, fun h ↦ F.vε p h⟩ := by
    funext p
    have a : HEq (π₀ p).cell (B.vpoint p).cell := hcell p
    have b : HEq (@PointTarget.cellIso _ _ _ _ _ _ _ _ (π₀ p))
        fun {i j : P} (h : i ≤ j) ↦ F.vε p h := hcellIso p
    generalize π₀ p = t at a b
    obtain ⟨c, o⟩ := t
    cases a
    cases b
    rfl
  refine ⟨plane_ofHom F, ?_⟩
  exact PlaneHom.heq_of_heq (plane_ofHom F) rfl (fun _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ _ _ _ _ hX hY ↦ by cases hX; cases hY; rfl) fun _ _ _ _ ↦ HEq.rfl

end PlaneSource

end BraidedDualizability.BrTensModel

end
