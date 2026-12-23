/-
Pairings of spans along splittings of colours.
-/
import Canon.PrTensor.Presentation.Proofs.Model.CollageSpan

/-!
# Pairings and tuplings

A pairing along a splitting is a Deligne–Kelly product of the collages of three spans under which
the pure cells of two partial tuples multiply to the pure cell of the whole tuple, respecting
composition and units. A tupling chooses a span at each colour and a pairing at each splitting.

* `BraidedDualizability.TensModel.CollageSpan.Pairing`: pairings.
* `BraidedDualizability.TensModel.Tupling`: tuplings.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace CollageSpan

variable {B : Fin m → Collage k P} {T U W : Fin m → Bool}

set_option genSizeOf false in
set_option genInjectivity false in
/-- A product of the collages of spans which respects pure cells. -/
structure Pairing (d : IsColourSum T U W) (X : CollageSpan B T) (Y : CollageSpan B U)
    (Z : CollageSpan B W) where
  /-- The product. -/
  prod : CollageProduct X.collage Y.collage Z.collage
  /-- It is a Deligne–Kelly product. -/
  isDeligneProduct : ∀ i j h, IsDeligneKellyProduct k (prod.functor i j h)
  /-- The product of the pure cells of the parts is the pure cell. -/
  ν : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B W i j h),
    prod.obj h ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
        ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x)) ≅ (Z.pure i j h).obj x
  /-- The comparison is natural. -/
  ν_naturality : ∀ {i j : P} (h : i ≤ j) {x y : TupleCell B W i j h} (f : x ⟶ y),
    prod.map h ((X.pure i j h).map ((TupleCell.left d i j h).map f))
          ((Y.pure i j h).map ((TupleCell.right d i j h).map f)) ≫ (ν h y).hom =
      (ν h x).hom ≫ (Z.pure i j h).map f
  /-- The comparison commutes with composition. -/
  ν_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B W i j h)
    (y : TupleCell B W j l h'),
    (prod.interchange h h' _ _ _ _).hom ≫
        prod.map (h.trans h') (X.μ h h' _ _).hom (Y.μ h h' _ _).hom ≫
          (ν (h.trans h') (TupleCell.mul h h' x y)).hom =
      Z.collage.mulHom h h' (ν h x).hom (ν h' y).hom ≫ (Z.μ h h' x y).hom
  /-- The comparison respects units. -/
  ν_unit : ∀ i, (prod.unitIso i).hom ≫ prod.map le_rfl (X.ε i).hom (Y.ε i).hom ≫
      (ν le_rfl (TupleCell.unit B W i)).hom = (Z.ε i).hom

end CollageSpan

/-- Spans at all colours with pairings along all splittings. -/
structure Tupling (B : Fin m → Collage k P) where
  /-- The span at a colour. -/
  span : ∀ S : Fin m → Bool, CollageSpan B S
  /-- The pairing along a splitting. -/
  pairing : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W),
    CollageSpan.Pairing d (span T) (span U) (span W)

end BraidedDualizability.TensModel

end
