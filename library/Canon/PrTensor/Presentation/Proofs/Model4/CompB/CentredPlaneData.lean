import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow

/-!
# The data of the plane of a centred collage

Composition along the preorder of a centred collage composes cells by the collage and objects of
the acting categories by their tensor products. Its interchange with the actions is the exchange
of middle factors, the unit cells are points of the rows, and its constraints are those of the
collage and of the two categories.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.prodFunctor`,
  `BraidedDualizability.BrTensModel.CentredCollage.prodInterchange`: composition along the
  preorder and its interchange.
* `BraidedDualizability.BrTensModel.CentredCollage.pointCell`,
  `BraidedDualizability.BrTensModel.CentredCollage.pointCompIso`: the units along the preorder.
* `BraidedDualizability.BrTensModel.CentredCollage.planeAssoc`: the associator.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- Composition along the preorder in the plane of a centred collage. -/
def prodFunctor {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ (i j : Fin 2) (h : i ≤ j),
    (M.row p q g).Cell i j h ⥤ (M.row q r g').Cell i j h ⥤ (M.row p r (g.trans g')).Cell i j h
  | 0, 0, _ => curriedTensor A.Obj
  | 0, 1, _ => M.collage.comp g g'
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => curriedTensor A'.Obj

/-- The interchange of composition along the preorder with the actions. -/
def prodInterchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (X : (M.row p q g).Cell i j h)
      (Y : (M.row q r g').Cell i j h) (X' : (M.row p q g).Cell j l h')
      (Y' : (M.row q r g').Cell j l h'),
      (M.row p r (g.trans g')).mul h h' (((M.prodFunctor g g' i j h).obj X).obj Y)
          (((M.prodFunctor g g' j l h').obj X').obj Y') ≅
        ((M.prodFunctor g g' i l (h.trans h')).obj ((M.row p q g).mul h h' X X')).obj
          ((M.row q r g').mul h h' Y Y') :=
  fun {i j l} h h' ↦ match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun X Y X' Y' ↦
    (tensorProduct A).interchange (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y X' Y'
  | 0, 0, 1, _, _ => fun X Y X' Y' ↦ M.left.leftExchange g g' X Y X' Y'
  | 0, 1, 0, _, h' => absurd h' (by decide)
  | 0, 1, 1, _, _ => fun X Y X' Y' ↦ M.right.rightExchange g g' X Y X' Y'
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h' => absurd h' (by decide)
  | 1, 1, 1, _, _ => fun X Y X' Y' ↦
    (tensorProduct A').interchange (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y X' Y'

/-- The product of units in composition along the preorder. -/
def prodUnitIso {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ i : Fin 2,
    (M.row p r (g.trans g')).unit i ≅
      ((M.prodFunctor g g' i i le_rfl).obj ((M.row p q g).unit i)).obj ((M.row q r g').unit i)
  | 0 => (λ_ (𝟙_ A.Obj)).symm
  | 1 => (λ_ (𝟙_ A'.Obj)).symm

/-- The units along the preorder: the units of the acting categories and of the collage. -/
def pointCell (p : Q) : ∀ (i j : Fin 2) (h : i ≤ j), (M.row p p le_rfl).Cell i j h
  | 0, 0, _ => 𝟙_ A.Obj
  | 0, 1, _ => M.collage.unit p
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => 𝟙_ A'.Obj

/-- The units along the preorder compose to units. -/
def pointCompIso (p : Q) {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) :
    (M.row p p le_rfl).mul h h' (M.pointCell p i j h) (M.pointCell p j l h') ≅
      M.pointCell p i l (h.trans h') :=
  match i, j, l, h, h' with
  | 0, 0, 0, _, _ => (tensorPoint A).compIso (i := 0) (j := 0) (l := 0) le_rfl le_rfl
  | 0, 0, 1, _, h' => (M.row p p le_rfl).lu h' (M.collage.unit p)
  | 0, 1, 0, _, h' => absurd h' (by decide)
  | 0, 1, 1, h, _ => (M.row p p le_rfl).ru h (M.collage.unit p)
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h' => absurd h' (by decide)
  | 1, 1, 1, _, _ => (tensorPoint A').compIso (i := 0) (j := 0) (l := 0) le_rfl le_rfl

/-- The units along the preorder over a point are the units. -/
def pointUnitIso (p : Q) : ∀ i : Fin 2, (M.row p p le_rfl).unit i ≅ M.pointCell p i i le_rfl
  | 0 => Iso.refl _
  | 1 => Iso.refl _

/-- The associator of composition along the preorder. -/
def planeAssoc {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) :
    ∀ {i j : Fin 2} (h : i ≤ j) (X : (M.row p q g).Cell i j h) (Y : (M.row q r g').Cell i j h)
      (Z : (M.row r s g'').Cell i j h),
      ((M.prodFunctor (g.trans g') g'' i j h).obj (((M.prodFunctor g g' i j h).obj X).obj Y)).obj
          Z ≅
        ((M.prodFunctor g (g'.trans g'') i j h).obj X).obj
          (((M.prodFunctor g' g'' i j h).obj Y).obj Z) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun (X Y Z : A.Obj) ↦ (α_ X Y Z :)
  | 0, 1, _ => fun X Y Z ↦ (M.collage.assoc g g' g'' X Y Z :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun (X Y Z : A'.Obj) ↦ (α_ X Y Z :)

/-- The left unitor of composition along the preorder. -/
def planeLeftUnitor {p q : Q} (g : p ≤ q) : ∀ {i j : Fin 2} (h : i ≤ j),
    (M.prodFunctor le_rfl g i j h).obj (M.pointCell p i j h) ≅ 𝟭 _ :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => leftUnitorNatIso A.Obj
  | 0, 1, _ => M.collage.leftUnitor g
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => leftUnitorNatIso A'.Obj

/-- The right unitor of composition along the preorder. -/
def planeRightUnitor {p q : Q} (g : p ≤ q) : ∀ {i j : Fin 2} (h : i ≤ j),
    (M.prodFunctor g le_rfl i j h).flip.obj (M.pointCell q i j h) ≅ 𝟭 _ :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => rightUnitorNatIso A.Obj
  | 0, 1, _ => M.collage.rightUnitor g
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => rightUnitorNatIso A'.Obj

end CentredCollage

end BraidedDualizability.BrTensModel

end
