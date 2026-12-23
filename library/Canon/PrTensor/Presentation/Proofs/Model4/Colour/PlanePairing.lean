import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.Span
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct

/-!
# Pairings of spans of planes

A pairing along a splitting is a product of the planes of three spans which is a Deligne–Kelly
product on every box, with comparisons on pure cells that make every row and every column a
pairing of spans of collages. A tupling chooses spans at all colours and pairings along all
splittings; its rows and columns are tuplings of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.PlanePairing`: pairings, with their rows and columns.
* `BraidedDualizability.BrTensModel.PlaneTupling`: tuplings, with their rows and columns.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {T U W : Fin m → Bool}

namespace PlanePairing

variable {d : IsColourSum T U W} {X : PlaneSpan B T} {Y : PlaneSpan B U} {Z : PlaneSpan B W}
  (prod : PlaneProduct X.plane Y.plane Z.plane)
  (ν : ∀ {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (x : BoxTuple B W i j h p q g),
    prod.obj g h ((X.pure i j h p q g).obj ((TupleCell.left d i j h).obj x))
        ((Y.pure i j h p q g).obj ((TupleCell.right d i j h).obj x)) ≅
      (Z.pure i j h p q g).obj x)

/-! The laws of a comparison, each a named proposition. -/

/-- The law of a comparison on pure cells that says the comparison is natural. -/
def IsNatural : Prop :=
  ∀ {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) {x y : BoxTuple B W i j h p q g}
    (f : x ⟶ y),
    prod.map g h ((X.pure i j h p q g).map ((TupleCell.left d i j h).map f))
          ((Y.pure i j h p q g).map ((TupleCell.right d i j h).map f)) ≫ (ν h g y).hom =
      (ν h g x).hom ≫ (Z.pure i j h p q g).map f

/-- The law of a comparison on pure cells that says it commutes with composition along `P`. -/
def RespectsComp : Prop :=
  ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q : Q} (g : p ≤ q)
    (x : BoxTuple B W i j h p q g) (y : BoxTuple B W j l h' p q g),
    ((prod.row p q g).interchange h h' _ _ _ _).hom ≫
        prod.map g (h.trans h') ((X.rowStr p q g).μ h h' _ _).hom
            ((Y.rowStr p q g).μ h h' _ _).hom ≫
          (ν (h.trans h') g (BoxTuple.hmul h h' x y)).hom =
      (Z.plane.row p q g).mulHom h h' (ν h g x).hom (ν h' g y).hom ≫
        ((Z.rowStr p q g).μ h h' x y).hom

/-- The law of a comparison on pure cells that says it respects units along `P`. -/
def RespectsUnit : Prop :=
  ∀ (i : P) {p q : Q} (g : p ≤ q),
    ((prod.row p q g).unitIso i).hom ≫
        prod.map g le_rfl ((X.rowStr p q g).ε i).hom ((Y.rowStr p q g).ε i).hom ≫
          (ν le_rfl g (BoxTuple.hunit B W i g)).hom =
      ((Z.rowStr p q g).ε i).hom

/-- The law of a comparison on pure cells that says it commutes with composition along `Q`. -/
def RespectsVComp : Prop :=
  ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (x : BoxTuple B W i j h p q g) (y : BoxTuple B W i j h q r g'),
    (prod.vinterchange g g' h _ _ _ _).hom ≫
        prod.map (g.trans g') h
            ((X.colStr i j h).μ g g' ((TupleCell.left d i j h).obj x)
              ((TupleCell.left d i j h).obj y)).hom
            ((Y.colStr i j h).μ g g' ((TupleCell.right d i j h).obj x)
              ((TupleCell.right d i j h).obj y)).hom ≫
          (ν h (g.trans g') (BoxTuple.vmul g g' x y)).hom =
      (Z.plane.col i j h).mulHom g g' (ν h g x).hom (ν h g' y).hom ≫
        ((Z.colStr i j h).μ g g' x y).hom

/-- The law of a comparison on pure cells that says it respects units along `Q`. -/
def RespectsVUnit : Prop :=
  ∀ (p : Q) {i j : P} (h : i ≤ j),
    (prod.vunitIso p h).hom ≫
        prod.map le_rfl h ((X.colStr i j h).ε p).hom ((Y.colStr i j h).ε p).hom ≫
          (ν h le_rfl (BoxTuple.vunit B W h p)).hom =
      ((Z.colStr i j h).ε p).hom

end PlanePairing

set_option genSizeOf false in
set_option genInjectivity false in
/-- A product of the planes of spans which respects pure cells. -/
structure PlanePairing (d : IsColourSum T U W) (X : PlaneSpan B T) (Y : PlaneSpan B U)
    (Z : PlaneSpan B W) where
  /-- The product. -/
  prod : PlaneProduct X.plane Y.plane Z.plane
  /-- It is a Deligne–Kelly product on every box. -/
  isDeligneProduct : ∀ i j h p q g, IsDeligneKellyProduct k ((prod.row p q g).functor i j h)
  /-- The product of the pure cells of the parts is the pure cell. -/
  ν : ∀ {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (x : BoxTuple B W i j h p q g),
    prod.obj g h ((X.pure i j h p q g).obj ((TupleCell.left d i j h).obj x))
        ((Y.pure i j h p q g).obj ((TupleCell.right d i j h).obj x)) ≅
      (Z.pure i j h p q g).obj x
  /-- The comparison is natural. -/
  ν_naturality : PlanePairing.IsNatural prod ν
  /-- The comparison commutes with composition along `P`. -/
  ν_comp : PlanePairing.RespectsComp prod ν
  /-- The comparison respects units along `P`. -/
  ν_unit : PlanePairing.RespectsUnit prod ν
  /-- The comparison commutes with composition along `Q`. -/
  vν_comp : PlanePairing.RespectsVComp prod ν
  /-- The comparison respects units along `Q`. -/
  vν_unit : PlanePairing.RespectsVUnit prod ν

namespace PlanePairing

variable {d : IsColourSum T U W} {X : PlaneSpan B T} {Y : PlaneSpan B U} {Z : PlaneSpan B W}
  (π : PlanePairing d X Y Z)

/-- The pairing of a row. -/
abbrev rowPairing (p q : Q) (g : p ≤ q) :
    CollageSpan.Pairing d (X.rowSpan p q g) (Y.rowSpan p q g) (Z.rowSpan p q g) where
  prod := π.prod.row p q g
  isDeligneProduct i j h := π.isDeligneProduct i j h p q g
  ν h x := π.ν h g x
  ν_naturality h _ _ f := π.ν_naturality h g f
  ν_comp h h' x y := π.ν_comp h h' g x y
  ν_unit i := π.ν_unit i g

/-- The pairing of a column. -/
abbrev colPairing (i j : P) (h : i ≤ j) :
    CollageSpan.Pairing d (X.colSpan i j h) (Y.colSpan i j h) (Z.colSpan i j h) where
  prod := π.prod.col i j h
  isDeligneProduct p q g := π.isDeligneProduct i j h p q g
  ν g x := π.ν h g x
  ν_naturality g _ _ f := π.ν_naturality h g f
  ν_comp g g' x y := π.vν_comp g g' h x y
  ν_unit p := π.vν_unit p h

end PlanePairing

/-- Spans of planes at all colours with pairings along all splittings. -/
structure PlaneTupling (B : Fin m → Plane k P Q) where
  /-- The span at a colour. -/
  span : ∀ S : Fin m → Bool, PlaneSpan B S
  /-- The pairing along a splitting. -/
  pairing : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W),
    PlanePairing d (span T) (span U) (span W)

namespace PlaneTupling

variable (M : PlaneTupling B)

/-- The tupling of a row. -/
abbrev rowTupling (p q : Q) (g : p ≤ q) : Tupling (fun a ↦ (B a).row p q g) where
  span S := (M.span S).rowSpan p q g
  pairing d := (M.pairing d).rowPairing p q g

/-- The tupling of a column. -/
abbrev colTupling (i j : P) (h : i ≤ j) : Tupling (fun a ↦ (B a).col i j h) where
  span S := (M.span S).colSpan i j h
  pairing d := (M.pairing d).colPairing i j h

end PlaneTupling

end BraidedDualizability.BrTensModel

end
