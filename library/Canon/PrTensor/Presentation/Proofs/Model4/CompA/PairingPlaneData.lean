import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingBalanced
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneData

/-!
# The data of the plane of a pairing

The plane of a pairing has the triangle collages of the pairing as rows. Along the preorder, cells
are composed by the three collages and objects of the three categories by their tensor products.
Its interchange is that of the planes of the three centred collages on their sides, and the
inverse exchange of the product where cells of the two factors meet.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.prodFunctor`,
  `BraidedDualizability.BrTensModel.CentredPairing.prodInterchange`: composition along the
  preorder and its interchange.
* `BraidedDualizability.BrTensModel.CentredPairing.pointCell`,
  `BraidedDualizability.BrTensModel.CentredPairing.pointCompIso`: the units along the preorder.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredPairing

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z)

/-- Composition along the preorder in the plane of a pairing. -/
def prodFunctor {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ (i j : Fin 3) (h : i ≤ j),
    (T.triangle p q g).Cell i j h ⥤ (T.triangle q r g').Cell i j h ⥤
      (T.triangle p r (g.trans g')).Cell i j h
  | 0, 0, _ => curriedTensor A₁.Obj
  | 0, 1, _ => X.collage.comp g g'
  | 0, 2, _ => Z.collage.comp g g'
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => curriedTensor A₂.Obj
  | 1, 2, _ => Y.collage.comp g g'
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => curriedTensor A₃.Obj

/-- The interchange of composition along the preorder with composition in the triangles. -/
def prodInterchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : Fin 3} (h : i ≤ j)
    (h' : j ≤ l)
    (c : (T.triangle p q g).Cell i j h) (d : (T.triangle q r g').Cell i j h)
    (c' : (T.triangle p q g).Cell j l h') (d' : (T.triangle q r g').Cell j l h') :
    (T.triangle p r (g.trans g')).mul h h' (((T.prodFunctor g g' i j h).obj c).obj d)
        (((T.prodFunctor g g' j l h').obj c').obj d') ≅
      ((T.prodFunctor g g' i l (h.trans h')).obj ((T.triangle p q g).mul h h' c c')).obj
        ((T.triangle q r g').mul h h' d d') :=
  match i, j, l, h, h', c, d, c', d' with
  | 0, 0, 0, _, _, c, d, c', d' =>
    (tensorProduct A₁).interchange (i := 0) (j := 0) (l := 0) le_rfl le_rfl c d c' d'
  | 0, 0, 1, _, _, c, d, c', d' => X.left.leftExchange g g' c d c' d'
  | 0, 0, 2, _, _, c, d, c', d' => Z.left.leftExchange g g' c d c' d'
  | 0, 1, 0, _, h', _, _, _, _ => absurd h' (by decide)
  | 0, 1, 1, _, _, c, d, c', d' => X.right.rightExchange g g' c d c' d'
  | 0, 1, 2, _, _, c, d, c', d' => (T.prod.interchange g g' c c' d d').symm
  | 0, 2, 0, _, h', _, _, _, _ => absurd h' (by decide)
  | 0, 2, 1, _, h', _, _, _, _ => absurd h' (by decide)
  | 0, 2, 2, _, _, c, d, c', d' => Z.right.rightExchange g g' c d c' d'
  | 1, 0, _, h, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h', _, _, _, _ => absurd h' (by decide)
  | 1, 1, 1, _, _, c, d, c', d' =>
    (tensorProduct A₂).interchange (i := 0) (j := 0) (l := 0) le_rfl le_rfl c d c' d'
  | 1, 1, 2, _, _, c, d, c', d' => Y.left.leftExchange g g' c d c' d'
  | 1, 2, 0, _, h', _, _, _, _ => absurd h' (by decide)
  | 1, 2, 1, _, h', _, _, _, _ => absurd h' (by decide)
  | 1, 2, 2, _, _, c, d, c', d' => Y.right.rightExchange g g' c d c' d'
  | 2, 0, _, h, _, _, _, _, _ => absurd h (by decide)
  | 2, 1, _, h, _, _, _, _, _ => absurd h (by decide)
  | 2, 2, 0, _, h', _, _, _, _ => absurd h' (by decide)
  | 2, 2, 1, _, h', _, _, _, _ => absurd h' (by decide)
  | 2, 2, 2, _, _, c, d, c', d' =>
    (tensorProduct A₃).interchange (i := 0) (j := 0) (l := 0) le_rfl le_rfl c d c' d'

/-- The product of units in composition along the preorder. -/
def prodUnitIso {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ i : Fin 3,
    (T.triangle p r (g.trans g')).unit i ≅
      ((T.prodFunctor g g' i i le_rfl).obj ((T.triangle p q g).unit i)).obj
        ((T.triangle q r g').unit i)
  | 0 => (λ_ (𝟙_ A₁.Obj)).symm
  | 1 => (λ_ (𝟙_ A₂.Obj)).symm
  | 2 => (λ_ (𝟙_ A₃.Obj)).symm

/-- The units along the preorder: the units of the three categories and of the three collages. -/
def pointCell (p : Q) : ∀ (i j : Fin 3) (h : i ≤ j), (T.triangle p p le_rfl).Cell i j h
  | 0, 0, _ => 𝟙_ A₁.Obj
  | 0, 1, _ => X.collage.unit p
  | 0, 2, _ => Z.collage.unit p
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => 𝟙_ A₂.Obj
  | 1, 2, _ => Y.collage.unit p
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => 𝟙_ A₃.Obj

/-- The units along the preorder compose to units, the two unit cells of the factors by the unit
isomorphism of the product. -/
def pointCompIso (p : Q) {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    (T.triangle p p le_rfl).mul h h' (T.pointCell p i j h) (T.pointCell p j l h') ≅
      T.pointCell p i l (h.trans h') :=
  match i, j, l, h, h' with
  | 0, 0, 0, _, _ => (tensorPoint A₁).compIso (i := 0) (j := 0) (l := 0) le_rfl le_rfl
  | 0, 0, 1, _, h' => (T.triangle p p le_rfl).lu h' (X.collage.unit p)
  | 0, 0, 2, _, h' => (T.triangle p p le_rfl).lu h' (Z.collage.unit p)
  | 0, 1, 0, _, h' => absurd h' (by decide)
  | 0, 1, 1, h, _ => (T.triangle p p le_rfl).ru h (X.collage.unit p)
  | 0, 1, 2, _, _ => (T.prod.unitIso p).symm
  | 0, 2, 0, _, h' => absurd h' (by decide)
  | 0, 2, 1, _, h' => absurd h' (by decide)
  | 0, 2, 2, h, _ => (T.triangle p p le_rfl).ru h (Z.collage.unit p)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h' => absurd h' (by decide)
  | 1, 1, 1, _, _ => (tensorPoint A₂).compIso (i := 0) (j := 0) (l := 0) le_rfl le_rfl
  | 1, 1, 2, _, h' => (T.triangle p p le_rfl).lu h' (Y.collage.unit p)
  | 1, 2, 0, _, h' => absurd h' (by decide)
  | 1, 2, 1, _, h' => absurd h' (by decide)
  | 1, 2, 2, h, _ => (T.triangle p p le_rfl).ru h (Y.collage.unit p)
  | 2, 0, _, h, _ => absurd h (by decide)
  | 2, 1, _, h, _ => absurd h (by decide)
  | 2, 2, 0, _, h' => absurd h' (by decide)
  | 2, 2, 1, _, h' => absurd h' (by decide)
  | 2, 2, 2, _, _ => (tensorPoint A₃).compIso (i := 0) (j := 0) (l := 0) le_rfl le_rfl

/-- The units along the preorder over a point are the units. -/
def pointUnitIso (p : Q) : ∀ i : Fin 3,
    (T.triangle p p le_rfl).unit i ≅ T.pointCell p i i le_rfl
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | 2 => Iso.refl _

end CentredPairing

end BraidedDualizability.BrTensModel

end
