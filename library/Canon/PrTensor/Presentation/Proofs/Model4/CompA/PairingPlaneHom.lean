import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingHomComparison
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom

/-!
# Morphisms of pairings as morphisms of planes

A morphism of pairings gives a morphism of their planes that is the identity on the boxes where
one category acts, and an icon gives an icon.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHom`: the morphism of planes.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHomFunctor`: the functor.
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

/-- The morphism of planes of a morphism of pairings. -/
def toPlaneHom (F : Hom T T') : PlaneHom T.toPlane T'.toPlane where
  row := F.rowHom
  vμ g g' _ _ h c d := F.planeComparison g g' h c d
  vε p _ _ h := F.planePointComparison p h
  vequiv p i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact inferInstanceAs (𝟭 A₁.Obj).IsEquivalence
    · exact F.fst.hom.isEquivalence p
    · exact F.target.hom.isEquivalence p
    · exact inferInstanceAs (𝟭 A₂.Obj).IsEquivalence
    · exact F.snd.hom.isEquivalence p
    · exact inferInstanceAs (𝟭 A₃.Obj).IsEquivalence
  vμ_naturality_left g g' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact F.fst.prodComparison_naturality_left g g' (i := 0) (j := 0) (by decide)
    · exact F.fst.prodComparison_naturality_left g g' (i := 0) (j := 1) (by decide)
    · exact F.target.prodComparison_naturality_left g g' (i := 0) (j := 1) (by decide)
    · exact F.fst.prodComparison_naturality_left g g' (i := 1) (j := 1) (by decide)
    · exact F.snd.prodComparison_naturality_left g g' (i := 0) (j := 1) (by decide)
    · exact F.snd.prodComparison_naturality_left g g' (i := 1) (j := 1) (by decide)
  vμ_naturality_right g g' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact F.fst.prodComparison_naturality_right g g' (i := 0) (j := 0) (by decide)
    · exact F.fst.prodComparison_naturality_right g g' (i := 0) (j := 1) (by decide)
    · exact F.target.prodComparison_naturality_right g g' (i := 0) (j := 1) (by decide)
    · exact F.fst.prodComparison_naturality_right g g' (i := 1) (j := 1) (by decide)
    · exact F.snd.prodComparison_naturality_right g g' (i := 0) (j := 1) (by decide)
    · exact F.snd.prodComparison_naturality_right g g' (i := 1) (j := 1) (by decide)
  vμ_comp g g' _ _ _ h h' c d c' d' := F.planeComparison_comp g g' h h' c d c' d'
  vμ_unit g g' i := by
    fin_cases i
    · exact F.fst.prodComparison_unit g g' 0
    · exact F.fst.prodComparison_unit g g' 1
    · exact F.snd.prodComparison_unit g g' 1
  vε_comp p _ _ _ h h' := F.planePointComparison_comp p h h'
  vε_unit p i := by fin_cases i <;> rfl
  vμ_assoc g g' g'' i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact F.fst.prodComparison_assoc g g' g'' (i := 0) (j := 0) (by decide)
    · exact F.fst.prodComparison_assoc g g' g'' (i := 0) (j := 1) (by decide)
    · exact F.target.prodComparison_assoc g g' g'' (i := 0) (j := 1) (by decide)
    · exact F.fst.prodComparison_assoc g g' g'' (i := 1) (j := 1) (by decide)
    · exact F.snd.prodComparison_assoc g g' g'' (i := 0) (j := 1) (by decide)
    · exact F.snd.prodComparison_assoc g g' g'' (i := 1) (j := 1) (by decide)
  vμ_lu g i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact F.fst.prodComparison_leftUnitor g (i := 0) (j := 0) (by decide)
    · exact F.fst.prodComparison_leftUnitor g (i := 0) (j := 1) (by decide)
    · exact F.target.prodComparison_leftUnitor g (i := 0) (j := 1) (by decide)
    · exact F.fst.prodComparison_leftUnitor g (i := 1) (j := 1) (by decide)
    · exact F.snd.prodComparison_leftUnitor g (i := 0) (j := 1) (by decide)
    · exact F.snd.prodComparison_leftUnitor g (i := 1) (j := 1) (by decide)
  vμ_ru g i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact F.fst.prodComparison_rightUnitor g (i := 0) (j := 0) (by decide)
    · exact F.fst.prodComparison_rightUnitor g (i := 0) (j := 1) (by decide)
    · exact F.target.prodComparison_rightUnitor g (i := 0) (j := 1) (by decide)
    · exact F.fst.prodComparison_rightUnitor g (i := 1) (j := 1) (by decide)
    · exact F.snd.prodComparison_rightUnitor g (i := 0) (j := 1) (by decide)
    · exact F.snd.prodComparison_rightUnitor g (i := 1) (j := 1) (by decide)

variable {F G : Hom T T'} (η : F ⟶ G) {p q r : Q}

/-- Icons of triangles commute with the comparisons of compositions. -/
theorem rowIcon_planeComparison (g : p ≤ q) (g' : q ≤ r) {i j : Fin 3} (h : i ≤ j)
    (c : (T.triangle p q g).Cell i j h) (d : (T.triangle q r g').Cell i j h) :
    (F.planeComparison g g' h c d).hom ≫ ((rowIcon p r (g.trans g') η).app i j h).app
        (((T.prodFunctor g g' i j h).obj c).obj d) =
      TensModel.bimap (T'.prodFunctor g g' i j h) (((rowIcon p q g η).app i j h).app c)
          (((rowIcon q r g' η).app i j h).app d) ≫ (G.planeComparison g g' h c d).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact CentredCollage.Hom.rowIcon_prodComparison η.fst g g' (i := 0) (j := 0)
      (by decide) _ _
  · exact CentredCollage.Hom.rowIcon_prodComparison η.fst g g' (i := 0) (j := 1)
      (by decide) _ _
  · exact CentredCollage.Hom.rowIcon_prodComparison η.target g g' (i := 0) (j := 1)
      (by decide) _ _
  · exact CentredCollage.Hom.rowIcon_prodComparison η.fst g g' (i := 1) (j := 1)
      (by decide) _ _
  · exact CentredCollage.Hom.rowIcon_prodComparison η.snd g g' (i := 0) (j := 1)
      (by decide) _ _
  · exact CentredCollage.Hom.rowIcon_prodComparison η.snd g g' (i := 1) (j := 1)
      (by decide) _ _

/-- Icons of triangles commute with the comparisons of units. -/
theorem rowIcon_planePointComparison (p : Q) {i j : Fin 3} (h : i ≤ j) :
    (F.planePointComparison p h).hom ≫
        ((rowIcon p p le_rfl η).app i j h).app (T.pointCell p i j h) =
      (G.planePointComparison p h).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact CentredCollage.Hom.rowIcon_pointComparison η.fst p (i := 0) (j := 0)
      (by decide)
  · exact CentredCollage.Hom.rowIcon_pointComparison η.fst p (i := 0) (j := 1)
      (by decide)
  · exact CentredCollage.Hom.rowIcon_pointComparison η.target p (i := 0) (j := 1)
      (by decide)
  · exact CentredCollage.Hom.rowIcon_pointComparison η.fst p (i := 1) (j := 1)
      (by decide)
  · exact CentredCollage.Hom.rowIcon_pointComparison η.snd p (i := 0) (j := 1)
      (by decide)
  · exact CentredCollage.Hom.rowIcon_pointComparison η.snd p (i := 1) (j := 1)
      (by decide)

/-- Morphisms of pairings and their icons as morphisms of planes and icons. -/
def toPlaneHomFunctor : Hom T T' ⥤ PlaneHom T.toPlane T'.toPlane where
  obj F := F.toPlaneHom
  map η :=
    { app := fun p q g ↦ rowIcon p q g η
      vμ_comm := fun {_ _ _} g g' {_ _} h c d ↦ rowIcon_planeComparison η g g' h c d
      vε_comm := fun p {_ _} h ↦ rowIcon_planePointComparison η p h }
  map_id F := PlaneHom.hom_ext_cell fun {p q} g {i j} h c ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  map_comp η θ := PlaneHom.hom_ext_cell fun {p q} g {i j} h c ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [(Category.id_comp _).symm, rfl, rfl, (Category.id_comp _).symm, rfl,
      (Category.id_comp _).symm]

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
