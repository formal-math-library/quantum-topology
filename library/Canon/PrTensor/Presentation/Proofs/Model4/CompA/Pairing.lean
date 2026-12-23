import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# Pairings of centred collages

A pairing of two centred collages over `A₁, A₂` and over `A₂, A₃` into one over `A₁, A₃` is a
product of the collages with three monoidal comparisons of central systems: the outer systems of
the target are those of the factors, and the two systems of `A₂` agree in the target, compatibly
with all crossings. Over one point it is a composite of central algebras, over two a composite
along an object of centred bimodule categories.

## Main definitions

* `BraidedDualizability.BrTensModel.pairCross`: two crossings of cells as one crossing of their
  products.
* `BraidedDualizability.BrTensModel.CentredPairing`: pairings, with their restriction.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q Q' : Type} [Preorder Q] [Preorder Q'] {B B' C : Collage k Q}

/-- A cell times the unit at its end, from the unit at its start times the cell. -/
def unitCross (B : Collage k Q) {p q : Q} (g : p ≤ q) (X : B.Cell p q g) :
    B.mul le_rfl g (B.unit p) X ⟶ B.mul g le_rfl X (B.unit q) :=
  (B.lu g X).hom ≫ (B.ru g X).inv

/-- Crossings of the two factors of a product, as a crossing of the product. -/
def pairCross (Φ : CollageProduct B B' C) {p q : Q} (g : p ≤ q) {x : B.Cell p p le_rfl}
    {y : B'.Cell p p le_rfl} {m : B.Cell p q g} {n : B'.Cell p q g} {x' : B.Cell q q le_rfl}
    {y' : B'.Cell q q le_rfl} (s : B.mul le_rfl g x m ⟶ B.mul g le_rfl m x')
    (t : B'.mul le_rfl g y n ⟶ B'.mul g le_rfl n y') :
    C.mul le_rfl g (Φ.obj le_rfl x y) (Φ.obj g m n) ⟶
      C.mul g le_rfl (Φ.obj g m n) (Φ.obj le_rfl x' y') :=
  (Φ.interchange le_rfl g x y m n).hom ≫ Φ.map g s t ≫ (Φ.interchange g le_rfl m n x' y').inv

variable {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃]

set_option genSizeOf false in
set_option genInjectivity false in
/-- A pairing of centred collages `X` over `A₁, A₂` and `Y` over `A₂, A₃` into `Z` over `A₁, A₃`:
a product of collages under which the systems of `A₁` and of `A₃` in `Z` are those of `X` and of
`Y`, and the systems of `A₂` in `X` and in `Y` have the same image, monoidally and compatibly
with the crossings. -/
structure CentredPairing (X : CentredCollage k Q A₁ A₂) (Y : CentredCollage k Q A₂ A₃)
    (Z : CentredCollage k Q A₁ A₃) where
  /-- The product of the collages. -/
  prod : CollageProduct X.collage Y.collage Z.collage
  /-- The system of `A₁` in the target is that of the first factor. -/
  left : ∀ q (a : A₁), (Z.left.obj q).obj a ≅
    prod.obj le_rfl ((X.left.obj q).obj a) (Y.collage.unit q)
  /-- The comparison for `A₁` is natural. -/
  left_naturality : ∀ q {a a' : A₁} (f : a ⟶ a'),
    (Z.left.obj q).map f ≫ (left q a').hom =
      (left q a).hom ≫ prod.map le_rfl ((X.left.obj q).map f) (𝟙 _)
  /-- The comparison for `A₁` respects tensor products. -/
  left_tensor : ∀ q (a a' : A₁),
    Z.collage.mulHom le_rfl le_rfl (left q a).hom (left q a').hom ≫
        (prod.interchange le_rfl le_rfl _ _ _ _).hom ≫
          prod.map le_rfl (X.left.μ q a a').hom (Y.collage.lu le_rfl (Y.collage.unit q)).hom =
      (Z.left.μ q a a').hom ≫ (left q (a ⊗ a')).hom
  /-- The comparison for `A₁` respects units. -/
  left_unit : ∀ q, (Z.left.ε q).hom ≫ (left q (𝟙_ A₁)).hom =
    (prod.unitIso q).hom ≫ prod.map le_rfl (X.left.ε q).hom (𝟙 _)
  /-- The comparison for `A₁` respects crossings. -/
  left_cross : ∀ {p q : Q} (g : p ≤ q) (a : A₁) (m : X.collage.Cell p q g)
    (n : Y.collage.Cell p q g),
    Z.collage.mulRight le_rfl g (left p a).hom (prod.obj g m n) ≫
        pairCross prod g (X.left.cross g a m).hom (unitCross Y.collage g n) =
      (Z.left.cross g a (prod.obj g m n)).hom ≫
        Z.collage.mulLeft g le_rfl (prod.obj g m n) (left q a).hom
  /-- The system of `A₃` in the target is that of the second factor. -/
  right : ∀ q (e : A₃), (Z.right.obj q).obj e ≅
    prod.obj le_rfl (X.collage.unit q) ((Y.right.obj q).obj e)
  /-- The comparison for `A₃` is natural. -/
  right_naturality : ∀ q {e e' : A₃} (f : e ⟶ e'),
    (Z.right.obj q).map f ≫ (right q e').hom =
      (right q e).hom ≫ prod.map le_rfl (𝟙 _) ((Y.right.obj q).map f)
  /-- The comparison for `A₃` respects tensor products. -/
  right_tensor : ∀ q (e e' : A₃),
    Z.collage.mulHom le_rfl le_rfl (right q e).hom (right q e').hom ≫
        (prod.interchange le_rfl le_rfl _ _ _ _).hom ≫
          prod.map le_rfl (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.right.μ q e e').hom =
      (Z.right.μ q e e').hom ≫ (right q (e ⊗ e')).hom
  /-- The comparison for `A₃` respects units. -/
  right_unit : ∀ q, (Z.right.ε q).hom ≫ (right q (𝟙_ A₃)).hom =
    (prod.unitIso q).hom ≫ prod.map le_rfl (𝟙 _) (Y.right.ε q).hom
  /-- The comparison for `A₃` respects crossings. -/
  right_cross : ∀ {p q : Q} (g : p ≤ q) (e : A₃) (m : X.collage.Cell p q g)
    (n : Y.collage.Cell p q g),
    Z.collage.mulRight le_rfl g (right p e).hom (prod.obj g m n) ≫
        pairCross prod g (unitCross X.collage g m) (Y.right.cross g e n).hom =
      (Z.right.cross g e (prod.obj g m n)).hom ≫
        Z.collage.mulLeft g le_rfl (prod.obj g m n) (right q e).hom
  /-- The two systems of `A₂` agree in the target. -/
  middle : ∀ q (b : A₂), prod.obj le_rfl ((X.right.obj q).obj b) (Y.collage.unit q) ≅
    prod.obj le_rfl (X.collage.unit q) ((Y.left.obj q).obj b)
  /-- The comparison for `A₂` is natural. -/
  middle_naturality : ∀ q {b b' : A₂} (f : b ⟶ b'),
    prod.map le_rfl ((X.right.obj q).map f) (𝟙 _) ≫ (middle q b').hom =
      (middle q b).hom ≫ prod.map le_rfl (𝟙 _) ((Y.left.obj q).map f)
  /-- The comparison for `A₂` respects tensor products. -/
  middle_tensor : ∀ q (b b' : A₂),
    Z.collage.mulHom le_rfl le_rfl (middle q b).hom (middle q b').hom ≫
        (prod.interchange le_rfl le_rfl _ _ _ _).hom ≫
          prod.map le_rfl (X.collage.lu le_rfl (X.collage.unit q)).hom (Y.left.μ q b b').hom =
      (prod.interchange le_rfl le_rfl _ _ _ _).hom ≫
        prod.map le_rfl (X.right.μ q b b').hom (Y.collage.lu le_rfl (Y.collage.unit q)).hom ≫
          (middle q (b ⊗ b')).hom
  /-- The comparison for `A₂` respects units. -/
  middle_unit : ∀ q, prod.map le_rfl (X.right.ε q).hom (𝟙 _) ≫ (middle q (𝟙_ A₂)).hom =
    prod.map le_rfl (𝟙 _) (Y.left.ε q).hom
  /-- The comparison for `A₂` respects crossings. -/
  middle_cross : ∀ {p q : Q} (g : p ≤ q) (b : A₂) (m : X.collage.Cell p q g)
    (n : Y.collage.Cell p q g),
    Z.collage.mulRight le_rfl g (middle p b).hom (prod.obj g m n) ≫
        pairCross prod g (unitCross X.collage g m) (Y.left.cross g b n).hom =
      pairCross prod g (X.right.cross g b m).hom (unitCross Y.collage g n) ≫
        Z.collage.mulLeft g le_rfl (prod.obj g m n) (middle q b).hom

namespace CentredPairing

variable {X : CentredCollage k Q A₁ A₂} {Y : CentredCollage k Q A₂ A₃}
  {Z : CentredCollage k Q A₁ A₃}

/-- Restriction of a pairing along a monotone map of points. -/
def restrict (T : CentredPairing X Y Z) (f : Q' →o Q) :
    CentredPairing (X.restrict f) (Y.restrict f) (Z.restrict f) where
  prod := T.prod.restrict f
  left q := T.left (f q)
  left_naturality q := T.left_naturality (f q)
  left_tensor q := T.left_tensor (f q)
  left_unit q := T.left_unit (f q)
  left_cross g := T.left_cross (f.monotone g)
  right q := T.right (f q)
  right_naturality q := T.right_naturality (f q)
  right_tensor q := T.right_tensor (f q)
  right_unit q := T.right_unit (f q)
  right_cross g := T.right_cross (f.monotone g)
  middle q := T.middle (f q)
  middle_naturality q := T.middle_naturality (f q)
  middle_tensor q := T.middle_tensor (f q)
  middle_unit q := T.middle_unit (f q)
  middle_cross g := T.middle_cross (f.monotone g)

end CentredPairing

end BraidedDualizability.BrTensModel

end
