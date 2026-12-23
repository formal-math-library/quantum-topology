import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingRowMap
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ProdComparison

/-!
# Morphisms of pairings and composition along the preorder

A morphism of pairings compares composition and units along the preorder in the planes of the two
pairings by the comparisons of its three morphisms of centred collages; that these commute with
composition in the triangles is, where cells of the two factors meet, the compatibility of the
comparison of products with composition and units.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.planeComparison`: compositions.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.planePointComparison`: units.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.planeComparison_comp`,
  `BraidedDualizability.BrTensModel.CentredPairing.Hom.planePointComparison_comp`: they commute
  with composition in the triangles.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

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
  {X X' : CentredCollage k Q A₁.Obj A₂.Obj} {Y Y' : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z Z' : CentredCollage k Q A₁.Obj A₃.Obj}
  {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'}

namespace CentredPairing.Hom

variable (F : Hom T T') {p q r s : Q}

/-- The comparison of compositions along the preorder. -/
def planeComparison (g : p ≤ q) (g' : q ≤ r) : ∀ {i j : Fin 3} (h : i ≤ j)
    (c : (T.triangle p q g).Cell i j h) (d : (T.triangle q r g').Cell i j h),
    ((T'.prodFunctor g g' i j h).obj (((F.rowHom p q g).app i j h).obj c)).obj
        (((F.rowHom q r g').app i j h).obj d) ≅
      ((F.rowHom p r (g.trans g')).app i j h).obj (((T.prodFunctor g g' i j h).obj c).obj d) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun _ _ ↦ Iso.refl _
  | 0, 1, _ => fun c d ↦ (F.fst.hom.μ g g' c d :)
  | 0, 2, _ => fun c d ↦ (F.target.hom.μ g g' c d :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun _ _ ↦ Iso.refl _
  | 1, 2, _ => fun c d ↦ (F.snd.hom.μ g g' c d :)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => fun _ _ ↦ Iso.refl _

/-- The comparison of units along the preorder. -/
def planePointComparison (p : Q) : ∀ {i j : Fin 3} (h : i ≤ j),
    T'.pointCell p i j h ≅ ((F.rowHom p p le_rfl).app i j h).obj (T.pointCell p i j h) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => Iso.refl _
  | 0, 1, _ => (F.fst.hom.ε p :)
  | 0, 2, _ => (F.target.hom.ε p :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Iso.refl _
  | 1, 2, _ => (F.snd.hom.ε p :)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => Iso.refl _

/-- The comparison of compositions along the preorder commutes with composition in the
triangles. -/
theorem planeComparison_comp (g : p ≤ q) (g' : q ≤ r) {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    ∀ (c : (T.triangle p q g).Cell i j h) (d : (T.triangle q r g').Cell i j h)
      (c' : (T.triangle p q g).Cell j l h') (d' : (T.triangle q r g').Cell j l h'),
    (T'.prodInterchange g g' h h' (((F.rowHom p q g).app i j h).obj c)
          (((F.rowHom q r g').app i j h).obj d) (((F.rowHom p q g).app j l h').obj c')
          (((F.rowHom q r g').app j l h').obj d')).hom ≫
        TensModel.bimap (T'.prodFunctor g g' i l (h.trans h'))
            ((F.rowHom p q g).μ h h' c c').hom ((F.rowHom q r g').μ h h' d d').hom ≫
          (F.planeComparison g g' (h.trans h') _ _).hom =
      (T'.triangle p r (g.trans g')).mulHom h h' (F.planeComparison g g' h c d).hom
          (F.planeComparison g g' h' c' d').hom ≫
        ((F.rowHom p r (g.trans g')).μ h h' _ _).hom ≫
          ((F.rowHom p r (g.trans g')).app i l (h.trans h')).map
            (T.prodInterchange g g' h h' c d c' d').hom := by
  induction i, j, l, h, h' using Collage.forall_monotone_three
  · exact F.fst.prodComparison_comp g g' (i := 0) (j := 0) (l := 0) (by decide) (by decide)
  · exact F.fst.prodComparison_comp g g' (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.target.prodComparison_comp g g' (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.fst.prodComparison_comp g g' (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact fun m m' n n' ↦
      (prodMap_interchange_inv F.prod g g' m n m' n').trans (Category.assoc _ _ _)
  · exact F.target.prodComparison_comp g g' (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.fst.prodComparison_comp g g' (i := 1) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.snd.prodComparison_comp g g' (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.snd.prodComparison_comp g g' (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.snd.prodComparison_comp g g' (i := 1) (j := 1) (l := 1) (by decide) (by decide)

/-- The comparison of units along the preorder commutes with composition in the triangles. -/
theorem planePointComparison_comp (p : Q) {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    (T'.pointCompIso p h h').hom ≫ (F.planePointComparison p (h.trans h')).hom =
      (T'.triangle p p le_rfl).mulHom h h' (F.planePointComparison p h).hom
          (F.planePointComparison p h').hom ≫
        ((F.rowHom p p le_rfl).μ h h' _ _).hom ≫
          ((F.rowHom p p le_rfl).app i l (h.trans h')).map (T.pointCompIso p h h').hom := by
  induction i, j, l, h, h' using Collage.forall_monotone_three
  · exact F.fst.pointComparison_comp p (i := 0) (j := 0) (l := 0) (by decide) (by decide)
  · exact F.fst.pointComparison_comp p (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.target.pointComparison_comp p (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.fst.pointComparison_comp p (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact (prodMap_unit_inv F.prod p).trans (Category.assoc _ _ _)
  · exact F.target.pointComparison_comp p (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.fst.pointComparison_comp p (i := 1) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.snd.pointComparison_comp p (i := 0) (j := 0) (l := 1) (by decide) (by decide)
  · exact F.snd.pointComparison_comp p (i := 0) (j := 1) (l := 1) (by decide) (by decide)
  · exact F.snd.pointComparison_comp p (i := 1) (j := 1) (l := 1) (by decide) (by decide)

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
