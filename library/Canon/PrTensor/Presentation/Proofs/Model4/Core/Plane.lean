import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Planes of coded presentable categories

A plane on preorders `P` and `Q` has a coded locally presentable category for each box
`[i, j] × [p, q]` and compositions in both directions. For fixed `p ≤ q` the boxes form a collage
on `P`; composition along `Q` is a product of these collages, whose exchange is the interchange
of the two compositions, and the units along `Q` are points of the collages over the diagonal.
The associator and unitors along `Q` respect composition and units along `P`.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane`: planes.
* `BraidedDualizability.BrTensModel.Plane.col`: the collage on `Q` over two points of `P`.
* `BraidedDualizability.BrTensModel.Plane.restrict`: restriction along monotone maps.
* `BraidedDualizability.BrTensModel.Plane.IsMorita`: all rows and columns are Morita diagrams.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

set_option genSizeOf false in
set_option genInjectivity false in
/-- A diagram of coded presentable categories on the boxes of `P × Q`, with compositions along
both preorders, coherent with each other. -/
structure Plane (k : Type u) [Field k] (P Q : Type) [Preorder P] [Preorder Q] where
  /-- The collage on `P` over two points of `Q`. -/
  row : ∀ p q : Q, p ≤ q → Collage k P
  /-- Composition along `Q`. Its exchange is the interchange of the two compositions. -/
  vprod : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
    CollageProduct (row p q g) (row q r g') (row p r (g.trans g'))
  /-- The units along `Q`. -/
  vpoint : ∀ p : Q, CollagePoint (row p p le_rfl)
  /-- The associator along `Q`. -/
  vassoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j)
    (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h) (Z : (row r s g'').Cell i j h),
    (vprod (g.trans g') g'').obj h ((vprod g g').obj h X Y) Z ≅
      (vprod g (g'.trans g'')).obj h X ((vprod g' g'').obj h Y Z)
  /-- The associator is natural in the first variable. -/
  vassoc_naturality_left : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P}
    (h : i ≤ j) {X X' : (row p q g).Cell i j h} (f : X ⟶ X') (Y : (row q r g').Cell i j h)
    (Z : (row r s g'').Cell i j h),
    (((vprod (g.trans g') g'').functor i j h).map
          ((((vprod g g').functor i j h).map f).app Y)).app Z ≫
        (vassoc g g' g'' h X' Y Z).hom =
      (vassoc g g' g'' h X Y Z).hom ≫
        (((vprod g (g'.trans g'')).functor i j h).map f).app ((vprod g' g'').obj h Y Z)
  /-- The associator is natural in the second variable. -/
  vassoc_naturality_middle : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P}
    (h : i ≤ j) (X : (row p q g).Cell i j h) {Y Y' : (row q r g').Cell i j h} (f : Y ⟶ Y')
    (Z : (row r s g'').Cell i j h),
    (((vprod (g.trans g') g'').functor i j h).map
          ((((vprod g g').functor i j h).obj X).map f)).app Z ≫
        (vassoc g g' g'' h X Y' Z).hom =
      (vassoc g g' g'' h X Y Z).hom ≫
        (((vprod g (g'.trans g'')).functor i j h).obj X).map
          ((((vprod g' g'').functor i j h).map f).app Z)
  /-- The associator is natural in the third variable. -/
  vassoc_naturality_right : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P}
    (h : i ≤ j) (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h)
    {Z Z' : (row r s g'').Cell i j h} (f : Z ⟶ Z'),
    (((vprod (g.trans g') g'').functor i j h).obj ((vprod g g').obj h X Y)).map f ≫
        (vassoc g g' g'' h X Y Z').hom =
      (vassoc g g' g'' h X Y Z).hom ≫
        (((vprod g (g'.trans g'')).functor i j h).obj X).map
          ((((vprod g' g'').functor i j h).obj Y).map f)
  /-- The left unitor along `Q`. -/
  vleftUnitor : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    ((vprod le_rfl g).functor i j h).obj ((vpoint p).cell i j h) ≅ 𝟭 _
  /-- The right unitor along `Q`. -/
  vrightUnitor : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    ((vprod g le_rfl).functor i j h).flip.obj ((vpoint q).cell i j h) ≅ 𝟭 _
  /-- The pentagon along `Q`. -/
  vpentagon : ∀ {p q r s t : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (e : s ≤ t) {i j : P}
    (h : i ≤ j) (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h)
    (Z : (row r s g'').Cell i j h) (W : (row s t e).Cell i j h),
    (((vprod ((g.trans g').trans g'') e).functor i j h).map
          (vassoc g g' g'' h X Y Z).hom).app W ≫
        (vassoc g (g'.trans g'') e h X ((vprod g' g'').obj h Y Z) W).hom ≫
          (((vprod g ((g'.trans g'').trans e)).functor i j h).obj X).map
            (vassoc g' g'' e h Y Z W).hom =
      (vassoc (g.trans g') g'' e h ((vprod g g').obj h X Y) Z W).hom ≫
        (vassoc g g' (g''.trans e) h X Y ((vprod g'' e).obj h Z W)).hom
  /-- The triangle along `Q`. -/
  vtriangle : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h),
    (vassoc g le_rfl g' h X ((vpoint q).cell i j h) Y).hom ≫
        (((vprod g g').functor i j h).obj X).map ((vleftUnitor g' h).hom.app Y) =
      (((vprod g g').functor i j h).map ((vrightUnitor g h).hom.app X)).app Y
  /-- The associator along `Q` commutes with composition along `P`. -/
  vassoc_comp : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h)
    (Z : (row r s g'').Cell i j h) (X' : (row p q g).Cell j l h')
    (Y' : (row q r g').Cell j l h') (Z' : (row r s g'').Cell j l h'),
    ((vprod (g.trans g') g'').interchange h h' ((vprod g g').obj h X Y) Z
          ((vprod g g').obj h' X' Y') Z').hom ≫
        (vprod (g.trans g') g'').map (h.trans h')
            ((vprod g g').interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (vassoc g g' g'' (h.trans h') ((row p q g).mul h h' X X')
            ((row q r g').mul h h' Y Y') ((row r s g'').mul h h' Z Z')).hom =
      (row p s ((g.trans g').trans g'')).mulHom h h' (vassoc g g' g'' h X Y Z).hom
          (vassoc g g' g'' h' X' Y' Z').hom ≫
        ((vprod g (g'.trans g'')).interchange h h' X ((vprod g' g'').obj h Y Z) X'
          ((vprod g' g'').obj h' Y' Z')).hom ≫
          (vprod g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((vprod g' g'').interchange h h' Y Z Y' Z').hom
  /-- The associator along `Q` respects units along `P`. -/
  vassoc_unit : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (i : P),
    ((vprod (g.trans g') g'').unitIso i).hom ≫
        (vprod (g.trans g') g'').map le_rfl ((vprod g g').unitIso i).hom (𝟙 _) ≫
          (vassoc g g' g'' le_rfl ((row p q g).unit i) ((row q r g').unit i)
            ((row r s g'').unit i)).hom =
      ((vprod g (g'.trans g'')).unitIso i).hom ≫
        (vprod g (g'.trans g'')).map le_rfl (𝟙 _) ((vprod g' g'').unitIso i).hom
  /-- The left unitor along `Q` commutes with composition along `P`. -/
  vleftUnitor_comp : ∀ {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (row p q g).Cell i j h) (X' : (row p q g).Cell j l h'),
    ((vprod le_rfl g).interchange h h' ((vpoint p).cell i j h) X ((vpoint p).cell j l h')
          X').hom ≫
        (vprod le_rfl g).map (h.trans h') ((vpoint p).compIso h h').hom (𝟙 _) ≫
          (vleftUnitor g (h.trans h')).hom.app ((row p q g).mul h h' X X') =
      (row p q g).mulHom h h' ((vleftUnitor g h).hom.app X) ((vleftUnitor g h').hom.app X')
  /-- The right unitor along `Q` commutes with composition along `P`. -/
  vrightUnitor_comp : ∀ {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (row p q g).Cell i j h) (X' : (row p q g).Cell j l h'),
    ((vprod g le_rfl).interchange h h' X ((vpoint q).cell i j h) X'
          ((vpoint q).cell j l h')).hom ≫
        (vprod g le_rfl).map (h.trans h') (𝟙 _) ((vpoint q).compIso h h').hom ≫
          (vrightUnitor g (h.trans h')).hom.app ((row p q g).mul h h' X X') =
      (row p q g).mulHom h h' ((vrightUnitor g h).hom.app X) ((vrightUnitor g h').hom.app X')
  /-- The left unitor along `Q` respects units along `P`. -/
  vleftUnitor_unit : ∀ {p q : Q} (g : p ≤ q) (i : P),
    ((vprod le_rfl g).unitIso i).hom ≫
        (vprod le_rfl g).map le_rfl ((vpoint p).unitIso i).hom (𝟙 _) ≫
          (vleftUnitor g le_rfl).hom.app ((row p q g).unit i) = 𝟙 _
  /-- The right unitor along `Q` respects units along `P`. -/
  vrightUnitor_unit : ∀ {p q : Q} (g : p ≤ q) (i : P),
    ((vprod g le_rfl).unitIso i).hom ≫
        (vprod g le_rfl).map le_rfl (𝟙 _) ((vpoint q).unitIso i).hom ≫
          (vrightUnitor g le_rfl).hom.app ((row p q g).unit i) = 𝟙 _

/-- A plane on the points of two simplices. -/
abbrev PlaneData (k : Type u) [Field k] (n m : SimplexCategory) :=
  Plane k (Fin (n.len + 1)) (Fin (m.len + 1))

namespace Plane

variable {k : Type u} [Field k] {P Q P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder P''] [Preorder Q''] (A : Plane k P Q)

/-- The category of a box. -/
abbrev Cell (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) : Type (u + 1) :=
  (A.row p q g).Cell i j h

/-- Composition along `Q` of objects. -/
abbrev vmul {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') : A.Cell i j h p r (g.trans g') :=
  (A.vprod g g').obj h X Y

/-- The collage on `Q` over two points of `P`: the same boxes, composed along `Q`. -/
def col (i j : P) (h : i ≤ j) : Collage k Q where
  hom p q g := (A.row p q g).hom i j h
  comp g g' := (A.vprod g g').functor i j h
  cocontinuous_left g g' := (A.vprod g g').cocontinuous_left i j h
  cocontinuous_right g g' := (A.vprod g g').cocontinuous_right i j h
  unit p := (A.vpoint p).cell i j h
  assoc g g' g'' := A.vassoc g g' g'' h
  assoc_naturality_left g g' g'' := A.vassoc_naturality_left g g' g'' h
  assoc_naturality_middle g g' g'' := A.vassoc_naturality_middle g g' g'' h
  assoc_naturality_right g g' g'' := A.vassoc_naturality_right g g' g'' h
  leftUnitor g := A.vleftUnitor g h
  rightUnitor g := A.vrightUnitor g h
  pentagon g g' g'' e := A.vpentagon g g' g'' e h
  triangle g g' := A.vtriangle g g' h

/-- A plane is a diagram of the Morita 4-category: every composition, in either direction,
exhibits a balanced Deligne–Kelly product. -/
structure IsMorita : Prop where
  /-- Compositions along `P` are universal. -/
  row : ∀ p q g, (A.row p q g).IsMoritaDiagram
  /-- Compositions along `Q` are universal. -/
  col : ∀ i j h, (A.col i j h).IsMoritaDiagram

/-- Restriction along monotone maps of both preorders. -/
def restrict (f : P' →o P) (e : Q' →o Q) : Plane k P' Q' where
  row p q g := (A.row (e p) (e q) (e.monotone g)).restrict f
  vprod g g' := (A.vprod (e.monotone g) (e.monotone g')).restrict f
  vpoint p := (A.vpoint (e p)).restrict f
  vassoc g g' g'' _ _ h := A.vassoc (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vassoc_naturality_left g g' g'' _ _ h :=
    A.vassoc_naturality_left (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vassoc_naturality_middle g g' g'' _ _ h :=
    A.vassoc_naturality_middle (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vassoc_naturality_right g g' g'' _ _ h :=
    A.vassoc_naturality_right (e.monotone g) (e.monotone g') (e.monotone g'') (f.monotone h)
  vleftUnitor g _ _ h := A.vleftUnitor (e.monotone g) (f.monotone h)
  vrightUnitor g _ _ h := A.vrightUnitor (e.monotone g) (f.monotone h)
  vpentagon g g' g'' e' _ _ h := A.vpentagon (e.monotone g) (e.monotone g') (e.monotone g'')
    (e.monotone e') (f.monotone h)
  vtriangle g g' _ _ h := A.vtriangle (e.monotone g) (e.monotone g') (f.monotone h)
  vassoc_comp g g' g'' _ _ _ h h' := A.vassoc_comp (e.monotone g) (e.monotone g')
    (e.monotone g'') (f.monotone h) (f.monotone h')
  vassoc_unit g g' g'' i := A.vassoc_unit (e.monotone g) (e.monotone g') (e.monotone g'') (f i)
  vleftUnitor_comp g _ _ _ h h' :=
    A.vleftUnitor_comp (e.monotone g) (f.monotone h) (f.monotone h')
  vrightUnitor_comp g _ _ _ h h' :=
    A.vrightUnitor_comp (e.monotone g) (f.monotone h) (f.monotone h')
  vleftUnitor_unit g i := A.vleftUnitor_unit (e.monotone g) (f i)
  vrightUnitor_unit g i := A.vrightUnitor_unit (e.monotone g) (f i)

/-- Restriction along the identities changes nothing. -/
theorem restrict_id : A.restrict OrderHom.id OrderHom.id = A := rfl

/-- Restriction is strictly functorial. -/
theorem restrict_restrict (f : P' →o P) (e : Q' →o Q) (f' : P'' →o P') (e' : Q'' →o Q') :
    (A.restrict f e).restrict f' e' = A.restrict (f.comp f') (e.comp e') := rfl

variable {A} in
/-- Restrictions of Morita planes are Morita. -/
theorem IsMorita.restrict (hA : A.IsMorita) (f : P' →o P) (e : Q' →o Q) :
    (A.restrict f e).IsMorita where
  row p q g := (hA.row (e p) (e q) (e.monotone g)).restrict _ f
  col i j h := (hA.col (f i) (f j) (f.monotone h)).restrict _ e

end Plane

namespace PlaneData

variable {k : Type u} [Field k] {n m n' m' : SimplexCategory}

/-- The restriction of a plane along maps of simplices. -/
abbrev pullback (A : PlaneData k n m) (f : n' ⟶ n) (e : m' ⟶ m) : PlaneData k n' m' :=
  A.restrict f.toOrderHom e.toOrderHom

end PlaneData

end BraidedDualizability.BrTensModel

end
