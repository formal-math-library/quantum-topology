import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane

/-!
# Products and points of planes

A product of planes is a product of collages on every row together with an exchange against the
composition along `Q` and a comparison of the units along `Q`, which commute with the exchange
against the composition along `P`. Then every column is a product of collages too. A point of a
plane is in the same way a point of every row and of every column.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneProduct`: bifunctors of planes.
* `BraidedDualizability.BrTensModel.PlaneProduct.col`: the product of the columns.
* `BraidedDualizability.BrTensModel.PlanePoint`: multiplicative families of cells of a plane.
* `BraidedDualizability.BrTensModel.PlanePoint.col`: the point of a column.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder P''] [Preorder Q'']

set_option genSizeOf false in
set_option genInjectivity false in
/-- A bifunctor of planes, cocontinuous linear in each variable, with exchanges against both
compositions and both families of units that commute with each other. -/
structure PlaneProduct (A B C : Plane k P Q) where
  /-- The product of the rows. Its exchange is that with composition along `P`. -/
  row : ∀ p q g, CollageProduct (A.row p q g) (B.row p q g) (C.row p q g)
  /-- The exchange of products with composition along `Q`. -/
  vinterchange : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : B.Cell i j h p q g) (X' : A.Cell i j h q r g')
    (Y' : B.Cell i j h q r g'),
    C.vmul g g' h ((row p q g).obj h X Y) ((row q r g').obj h X' Y') ≅
      (row p r (g.trans g')).obj h (A.vmul g g' h X X') (B.vmul g g' h Y Y')
  /-- The product of units along `Q`. -/
  vunitIso : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (C.vpoint p).cell i j h ≅
      (row p p le_rfl).obj h ((A.vpoint p).cell i j h) ((B.vpoint p).cell i j h)
  /-- The exchange with composition along `Q` is natural. -/
  vinterchange_naturality : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    {X₁ X₂ : A.Cell i j h p q g} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h p q g} (e : Y₁ ⟶ Y₂)
    {X₁' X₂' : A.Cell i j h q r g'} (f' : X₁' ⟶ X₂') {Y₁' Y₂' : B.Cell i j h q r g'}
    (e' : Y₁' ⟶ Y₂'),
    (C.vprod g g').map h ((row p q g).map h f e) ((row q r g').map h f' e') ≫
        (vinterchange g g' h X₂ Y₂ X₂' Y₂').hom =
      (vinterchange g g' h X₁ Y₁ X₁' Y₁').hom ≫
        (row p r (g.trans g')).map h ((A.vprod g g').map h f f') ((B.vprod g g').map h e e')
  /-- The exchange respects associators along `Q`. -/
  vinterchange_assoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P}
    (h : i ≤ j) (X : A.Cell i j h p q g) (Y : B.Cell i j h p q g) (X' : A.Cell i j h q r g')
    (Y' : B.Cell i j h q r g') (X'' : A.Cell i j h r s g'') (Y'' : B.Cell i j h r s g''),
    (((C.vprod (g.trans g') g'').functor i j h).map (vinterchange g g' h X Y X' Y').hom).app
          ((row r s g'').obj h X'' Y'') ≫
        (vinterchange (g.trans g') g'' h (A.vmul g g' h X X') (B.vmul g g' h Y Y') X'' Y'').hom ≫
          (row p s ((g.trans g').trans g'')).map h (A.vassoc g g' g'' h X X' X'').hom
            (B.vassoc g g' g'' h Y Y' Y'').hom =
      (C.vassoc g g' g'' h ((row p q g).obj h X Y) ((row q r g').obj h X' Y')
          ((row r s g'').obj h X'' Y'')).hom ≫
        (((C.vprod g (g'.trans g'')).functor i j h).obj ((row p q g).obj h X Y)).map
            (vinterchange g' g'' h X' Y' X'' Y'').hom ≫
          (vinterchange g (g'.trans g'') h X Y (A.vmul g' g'' h X' X'')
            (B.vmul g' g'' h Y' Y'')).hom
  /-- The exchange respects left unitors along `Q`. -/
  vinterchange_lu : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : B.Cell i j h p q g),
    (((C.vprod le_rfl g).functor i j h).map (vunitIso p h).hom).app ((row p q g).obj h X Y) ≫
        (vinterchange le_rfl g h ((A.vpoint p).cell i j h) ((B.vpoint p).cell i j h) X Y).hom ≫
          (row p q g).map h ((A.vleftUnitor g h).hom.app X) ((B.vleftUnitor g h).hom.app Y) =
      (C.vleftUnitor g h).hom.app ((row p q g).obj h X Y)
  /-- The exchange respects right unitors along `Q`. -/
  vinterchange_ru : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : B.Cell i j h p q g),
    (((C.vprod g le_rfl).functor i j h).obj ((row p q g).obj h X Y)).map (vunitIso q h).hom ≫
        (vinterchange g le_rfl h X Y ((A.vpoint q).cell i j h) ((B.vpoint q).cell i j h)).hom ≫
          (row p q g).map h ((A.vrightUnitor g h).hom.app X) ((B.vrightUnitor g h).hom.app Y) =
      (C.vrightUnitor g h).hom.app ((row p q g).obj h X Y)
  /-- The two exchanges and the interchanges of the planes commute. -/
  vinterchange_comp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h p q g) (Y : B.Cell i j h p q g) (X' : A.Cell i j h q r g')
    (Y' : B.Cell i j h q r g') (Z : A.Cell j l h' p q g) (W : B.Cell j l h' p q g)
    (Z' : A.Cell j l h' q r g') (W' : B.Cell j l h' q r g'),
    ((C.vprod g g').interchange h h' ((row p q g).obj h X Y) ((row q r g').obj h X' Y')
          ((row p q g).obj h' Z W) ((row q r g').obj h' Z' W')).hom ≫
        (C.vprod g g').map (h.trans h') ((row p q g).interchange h h' X Y Z W).hom
            ((row q r g').interchange h h' X' Y' Z' W').hom ≫
          (vinterchange g g' (h.trans h') ((A.row p q g).mul h h' X Z) ((B.row p q g).mul h h' Y W)
            ((A.row q r g').mul h h' X' Z') ((B.row q r g').mul h h' Y' W')).hom =
      (C.row p r (g.trans g')).mulHom h h' (vinterchange g g' h X Y X' Y').hom
          (vinterchange g g' h' Z W Z' W').hom ≫
        ((row p r (g.trans g')).interchange h h' (A.vmul g g' h X X') (B.vmul g g' h Y Y')
            (A.vmul g g' h' Z Z') (B.vmul g g' h' W W')).hom ≫
          (row p r (g.trans g')).map (h.trans h')
            ((A.vprod g g').interchange h h' X X' Z Z').hom
            ((B.vprod g g').interchange h h' Y Y' W W').hom
  /-- The exchange with composition along `Q` respects units along `P`. -/
  vinterchange_unit : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P),
    ((C.vprod g g').unitIso i).hom ≫
        (C.vprod g g').map le_rfl ((row p q g).unitIso i).hom ((row q r g').unitIso i).hom ≫
          (vinterchange g g' le_rfl ((A.row p q g).unit i) ((B.row p q g).unit i)
            ((A.row q r g').unit i) ((B.row q r g').unit i)).hom =
      ((row p r (g.trans g')).unitIso i).hom ≫
        (row p r (g.trans g')).map le_rfl ((A.vprod g g').unitIso i).hom
          ((B.vprod g g').unitIso i).hom
  /-- The product of units along `Q` commutes with composition along `P`. -/
  vunitIso_comp : ∀ (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((C.vpoint p).compIso h h').hom ≫ (vunitIso p (h.trans h')).hom =
      (C.row p p le_rfl).mulHom h h' (vunitIso p h).hom (vunitIso p h').hom ≫
        ((row p p le_rfl).interchange h h' ((A.vpoint p).cell i j h) ((B.vpoint p).cell i j h)
            ((A.vpoint p).cell j l h') ((B.vpoint p).cell j l h')).hom ≫
          (row p p le_rfl).map (h.trans h') ((A.vpoint p).compIso h h').hom
            ((B.vpoint p).compIso h h').hom
  /-- The products of the two kinds of units agree. -/
  vunitIso_unit : ∀ (p : Q) (i : P),
    ((C.vpoint p).unitIso i).hom ≫ (vunitIso p le_rfl).hom =
      ((row p p le_rfl).unitIso i).hom ≫
        (row p p le_rfl).map le_rfl ((A.vpoint p).unitIso i).hom ((B.vpoint p).unitIso i).hom

namespace PlaneProduct

variable {A B C : Plane k P Q} (Φ : PlaneProduct A B C)

/-- The product of two cells. -/
abbrev obj {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : B.Cell i j h p q g) : C.Cell i j h p q g :=
  (Φ.row p q g).obj h X Y

/-- The product of two morphisms of cells. -/
abbrev map {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) {X X' : A.Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : B.Cell i j h p q g} (f' : Y ⟶ Y') : Φ.obj g h X Y ⟶ Φ.obj g h X' Y' :=
  (Φ.row p q g).map h f f'

/-- The product of the columns over two points of `P`. -/
def col (i j : P) (h : i ≤ j) :
    CollageProduct (A.col i j h) (B.col i j h) (C.col i j h) where
  functor p q g := (Φ.row p q g).functor i j h
  cocontinuous_left p q g := (Φ.row p q g).cocontinuous_left i j h
  cocontinuous_right p q g := (Φ.row p q g).cocontinuous_right i j h
  interchange g g' := Φ.vinterchange g g' h
  unitIso p := Φ.vunitIso p h
  interchange_naturality g g' := Φ.vinterchange_naturality g g' h
  interchange_assoc g g' g'' := Φ.vinterchange_assoc g g' g'' h
  interchange_lu g := Φ.vinterchange_lu g h
  interchange_ru g := Φ.vinterchange_ru g h

/-- Restriction along monotone maps of both preorders. -/
def restrict (f : P' →o P) (e : Q' →o Q) :
    PlaneProduct (A.restrict f e) (B.restrict f e) (C.restrict f e) where
  row p q g := (Φ.row (e p) (e q) (e.monotone g)).restrict f
  vinterchange g g' _ _ h := Φ.vinterchange (e.monotone g) (e.monotone g') (f.monotone h)
  vunitIso p _ _ h := Φ.vunitIso (e p) (f.monotone h)
  vinterchange_naturality g g' _ _ h :=
    Φ.vinterchange_naturality (e.monotone g) (e.monotone g') (f.monotone h)
  vinterchange_assoc g g' g'' _ _ h :=
    Φ.vinterchange_assoc (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vinterchange_lu g _ _ h := Φ.vinterchange_lu (e.monotone g) (f.monotone h)
  vinterchange_ru g _ _ h := Φ.vinterchange_ru (e.monotone g) (f.monotone h)
  vinterchange_comp g g' _ _ _ h h' :=
    Φ.vinterchange_comp (e.monotone g) (e.monotone g') (f.monotone h) (f.monotone h')
  vinterchange_unit g g' i := Φ.vinterchange_unit (e.monotone g) (e.monotone g') (f i)
  vunitIso_comp p _ _ _ h h' := Φ.vunitIso_comp (e p) (f.monotone h) (f.monotone h')
  vunitIso_unit p i := Φ.vunitIso_unit (e p) (f i)

/-- Products with equal rows and equal exchanges along `Q` are equal. -/
theorem ext_of_eq {Φ Ψ : PlaneProduct A B C} (hrow : ∀ p q g, Φ.row p q g = Ψ.row p q g)
    (hint : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
      (Y : B.Cell i j h p q g) (X' : A.Cell i j h q r g') (Y' : B.Cell i j h q r g'),
      HEq (Φ.vinterchange g g' h X Y X' Y') (Ψ.vinterchange g g' h X Y X' Y'))
    (hunit : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (Φ.vunitIso p h) (Ψ.vunitIso p h)) :
    Φ = Ψ := by
  obtain ⟨R, I, U⟩ := Φ
  obtain ⟨R', I', U'⟩ := Ψ
  obtain rfl : R = R' := funext fun p ↦ funext fun q ↦ funext fun g ↦ hrow p q g
  obtain rfl : @I = @I' := by
    funext p q r g g' i j h X Y X' Y'
    exact eq_of_heq (hint g g' h X Y X' Y')
  obtain rfl : @U = @U' := by
    funext p i j h
    exact eq_of_heq (hunit p h)
  rfl

/-- Products of equal planes with equal data are equal. -/
theorem heq_of_planes {A' B' C' : Plane k P Q} (hA : A = A') (hB : B = B') (hC : C = C')
    {Φ : PlaneProduct A B C} {Ψ : PlaneProduct A' B' C'}
    (hrow : ∀ p q g, HEq (Φ.row p q g) (Ψ.row p q g))
    (hint : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      HEq (fun X Y X' Y' ↦ Φ.vinterchange g g' h X Y X' Y')
        (fun X Y X' Y' ↦ Ψ.vinterchange g g' h X Y X' Y'))
    (hunit : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (Φ.vunitIso p h) (Ψ.vunitIso p h)) :
    HEq Φ Ψ := by
  subst hA hB hC
  obtain ⟨R, I, U⟩ := Φ
  obtain ⟨R', I', U'⟩ := Ψ
  obtain rfl : R = R' := funext fun p ↦ funext fun q ↦ funext fun g ↦ eq_of_heq (hrow p q g)
  obtain rfl : @I = @I' := by
    funext p q r g g' i j h
    exact eq_of_heq (hint g g' h)
  obtain rfl : @U = @U' := by
    funext p i j h
    exact eq_of_heq (hunit p h)
  rfl

/-- Restriction along the identities changes nothing. -/
theorem heq_restrict_id : HEq (Φ.restrict OrderHom.id OrderHom.id) Φ :=
  heq_of_planes A.restrict_id B.restrict_id C.restrict_id (fun _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Restriction is strictly functorial. -/
theorem heq_restrict_restrict (f : P' →o P) (e : Q' →o Q) (f' : P'' →o P') (e' : Q'' →o Q') :
    HEq ((Φ.restrict f e).restrict f' e') (Φ.restrict (f.comp f') (e.comp e')) :=
  heq_of_planes (A.restrict_restrict f e f' e') (B.restrict_restrict f e f' e')
    (C.restrict_restrict f e f' e') (fun _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

end PlaneProduct

set_option genSizeOf false in
set_option genInjectivity false in
/-- A multiplicative family of cells of a plane: a point of every row and, compatibly, of every
column. -/
structure PlanePoint (A : Plane k P Q) where
  /-- The point of a row. -/
  row : ∀ p q g, CollagePoint (A.row p q g)
  /-- Composites of the cells along `Q`. -/
  vcompIso : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
    A.vmul g g' h ((row p q g).cell i j h) ((row q r g').cell i j h) ≅
      (row p r (g.trans g')).cell i j h
  /-- Over a point of `Q` the cell is the unit along `Q`. -/
  vunitIso : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (A.vpoint p).cell i j h ≅ (row p p le_rfl).cell i j h
  /-- Composites along `Q` are associative. -/
  vcompIso_assoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j),
    (((A.vprod (g.trans g') g'').functor i j h).map (vcompIso g g' h).hom).app
          ((row r s g'').cell i j h) ≫
        (vcompIso (g.trans g') g'' h).hom =
      (A.vassoc g g' g'' h _ _ _).hom ≫
        (((A.vprod g (g'.trans g'')).functor i j h).obj ((row p q g).cell i j h)).map
            (vcompIso g' g'' h).hom ≫
          (vcompIso g (g'.trans g'') h).hom
  /-- Composites along `Q` are unital on the left. -/
  vcompIso_lu : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    (((A.vprod le_rfl g).functor i j h).map (vunitIso p h).hom).app ((row p q g).cell i j h) ≫
        (vcompIso le_rfl g h).hom =
      (A.vleftUnitor g h).hom.app ((row p q g).cell i j h)
  /-- Composites along `Q` are unital on the right. -/
  vcompIso_ru : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    (((A.vprod g le_rfl).functor i j h).obj ((row p q g).cell i j h)).map (vunitIso q h).hom ≫
        (vcompIso g le_rfl h).hom =
      (A.vrightUnitor g h).hom.app ((row p q g).cell i j h)
  /-- Composites along the two preorders commute. -/
  vcompIso_comp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((A.vprod g g').interchange h h' ((row p q g).cell i j h) ((row q r g').cell i j h)
          ((row p q g).cell j l h') ((row q r g').cell j l h')).hom ≫
        (A.vprod g g').map (h.trans h') ((row p q g).compIso h h').hom
            ((row q r g').compIso h h').hom ≫
          (vcompIso g g' (h.trans h')).hom =
      (A.row p r (g.trans g')).mulHom h h' (vcompIso g g' h).hom (vcompIso g g' h').hom ≫
        ((row p r (g.trans g')).compIso h h').hom
  /-- Composites along `Q` respect units along `P`. -/
  vcompIso_unit : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P),
    ((A.vprod g g').unitIso i).hom ≫
        (A.vprod g g').map le_rfl ((row p q g).unitIso i).hom ((row q r g').unitIso i).hom ≫
          (vcompIso g g' le_rfl).hom =
      ((row p r (g.trans g')).unitIso i).hom
  /-- Units along `Q` commute with composition along `P`. -/
  vunitIso_comp : ∀ (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((A.vpoint p).compIso h h').hom ≫ (vunitIso p (h.trans h')).hom =
      (A.row p p le_rfl).mulHom h h' (vunitIso p h).hom (vunitIso p h').hom ≫
        ((row p p le_rfl).compIso h h').hom
  /-- The two kinds of units agree. -/
  vunitIso_unit : ∀ (p : Q) (i : P),
    ((A.vpoint p).unitIso i).hom ≫ (vunitIso p le_rfl).hom = ((row p p le_rfl).unitIso i).hom

namespace PlanePoint

variable {A : Plane k P Q} (e : PlanePoint A)

/-- The cell of a box. -/
abbrev cell (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) : A.Cell i j h p q g :=
  (e.row p q g).cell i j h

/-- The point of the column over two points of `P`. -/
def col (i j : P) (h : i ≤ j) : CollagePoint (A.col i j h) where
  cell p q g := (e.row p q g).cell i j h
  compIso g g' := e.vcompIso g g' h
  unitIso p := e.vunitIso p h
  compIso_assoc g g' g'' := e.vcompIso_assoc g g' g'' h
  compIso_lu g := e.vcompIso_lu g h
  compIso_ru g := e.vcompIso_ru g h

/-- Restriction along monotone maps of both preorders. -/
def restrict (f : P' →o P) (f' : Q' →o Q) : PlanePoint (A.restrict f f') where
  row p q g := (e.row (f' p) (f' q) (f'.monotone g)).restrict f
  vcompIso g g' _ _ h := e.vcompIso (f'.monotone g) (f'.monotone g') (f.monotone h)
  vunitIso p _ _ h := e.vunitIso (f' p) (f.monotone h)
  vcompIso_assoc g g' g'' _ _ h :=
    e.vcompIso_assoc (f'.monotone g) (f'.monotone g') (f'.monotone g'') (f.monotone h)
  vcompIso_lu g _ _ h := e.vcompIso_lu (f'.monotone g) (f.monotone h)
  vcompIso_ru g _ _ h := e.vcompIso_ru (f'.monotone g) (f.monotone h)
  vcompIso_comp g g' _ _ _ h h' :=
    e.vcompIso_comp (f'.monotone g) (f'.monotone g') (f.monotone h) (f.monotone h')
  vcompIso_unit g g' i := e.vcompIso_unit (f'.monotone g) (f'.monotone g') (f i)
  vunitIso_comp p _ _ _ h h' := e.vunitIso_comp (f' p) (f.monotone h) (f.monotone h')
  vunitIso_unit p i := e.vunitIso_unit (f' p) (f i)

/-- Points with equal rows and equal composites along `Q` are equal. -/
theorem ext_of_eq {e e' : PlanePoint A} (hrow : ∀ p q g, e.row p q g = e'.row p q g)
    (hcomp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      HEq (e.vcompIso g g' h) (e'.vcompIso g g' h))
    (hunit : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (e.vunitIso p h) (e'.vunitIso p h)) :
    e = e' := by
  obtain ⟨R, I, U⟩ := e
  obtain ⟨R', I', U'⟩ := e'
  obtain rfl : R = R' := funext fun p ↦ funext fun q ↦ funext fun g ↦ hrow p q g
  obtain rfl : @I = @I' := by
    funext p q r g g' i j h
    exact eq_of_heq (hcomp g g' h)
  obtain rfl : @U = @U' := by
    funext p i j h
    exact eq_of_heq (hunit p h)
  rfl

/-- Points of equal planes with equal data are equal. -/
theorem heq_of_plane {A' : Plane k P Q} (hA : A = A') {e : PlanePoint A} {e' : PlanePoint A'}
    (hrow : ∀ p q g, HEq (e.row p q g) (e'.row p q g))
    (hcomp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      HEq (e.vcompIso g g' h) (e'.vcompIso g g' h))
    (hunit : ∀ (p : Q) {i j : P} (h : i ≤ j), HEq (e.vunitIso p h) (e'.vunitIso p h)) :
    HEq e e' := by
  subst hA
  exact heq_of_eq (ext_of_eq (fun p q g ↦ eq_of_heq (hrow p q g)) hcomp hunit)

/-- Restriction along the identities changes nothing. -/
theorem heq_restrict_id : HEq (e.restrict OrderHom.id OrderHom.id) e :=
  heq_of_plane A.restrict_id (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Restriction is strictly functorial. -/
theorem heq_restrict_restrict (f : P' →o P) (f' : Q' →o Q) (f₁ : P'' →o P') (f₁' : Q'' →o Q') :
    HEq ((e.restrict f f').restrict f₁ f₁') (e.restrict (f.comp f₁) (f'.comp f₁')) :=
  heq_of_plane (A.restrict_restrict f f' f₁ f₁') (fun _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

end PlanePoint

end BraidedDualizability.BrTensModel

end
