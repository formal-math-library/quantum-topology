import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangleHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ProdComparison
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMapComp
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon

/-!
# Morphisms of centred collages as morphisms of planes

A morphism of centred collages gives a morphism of their planes that is the identity on the boxes
where one category acts, and an icon gives an icon. This is strictly compatible with identities,
composites and restriction along monotone maps.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHom`: the morphism of planes.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHomFunctor`: the functor.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHom_comp`: composites.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHom_restrict`: restrictions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- Restriction of a morphism of collages along the identity changes nothing. -/
theorem collageHom_restrict_id {P : Type} [Preorder P] {B B' : Collage k P} (F : CollageHom B B') :
    HEq (F.restrict OrderHom.id) F :=
  HEq.rfl

namespace CentredCollage

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

namespace Hom

variable {M N : CentredCollage k Q A.Obj A'.Obj}

/-- The morphism of planes of a morphism of centred collages. -/
def toPlaneHom (F : Hom M N) : PlaneHom M.toPlane N.toPlane where
  row := F.rowHom
  vμ g g' _ _ h X Y := F.prodComparison g g' h X Y
  vε p _ _ h := F.pointComparison p h
  vequiv := F.isEquivalence_rowHom
  vμ_naturality_left g g' _ _ h _ _ f Y := F.prodComparison_naturality_left g g' h f Y
  vμ_naturality_right g g' _ _ h X _ _ f := F.prodComparison_naturality_right g g' h X f
  vμ_comp g g' _ _ _ h h' X Y X' Y' := F.prodComparison_comp g g' h h' X Y X' Y'
  vμ_unit := F.prodComparison_unit
  vε_comp p _ _ _ h h' := F.pointComparison_comp p h h'
  vε_unit := F.pointComparison_unit
  vμ_assoc g g' g'' _ _ h X Y Z := F.prodComparison_assoc g g' g'' h X Y Z
  vμ_lu g _ _ h X := F.prodComparison_leftUnitor g h X
  vμ_ru g _ _ h X := F.prodComparison_rightUnitor g h X

/-- Morphisms of centred collages and their icons as morphisms of planes and icons. -/
def toPlaneHomFunctor : Hom M N ⥤ PlaneHom M.toPlane N.toPlane where
  obj F := F.toPlaneHom
  map η :=
    { app := fun p q g ↦ rowIcon p q g η
      vμ_comm := fun {_ _ _} g g' {_ _} h X Y ↦ rowIcon_prodComparison η g g' h X Y
      vε_comm := fun p {_ _} h ↦ rowIcon_pointComparison η p h }
  map_id F := PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  map_comp η θ := PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Category.id_comp _).symm
    · rfl
    · exact (Category.id_comp _).symm

/-- The icon of planes of an icon invertible on the diagonal cells is invertible on degenerate
boxes. -/
theorem isIsoDiag_toPlaneHomFunctor {F G : Hom M N} (η : F ⟶ G)
    (hη : ∀ p X, IsIso ((η.icon.app p p le_rfl).app X)) :
    PlaneHom.IsIsoDiag (toPlaneHomFunctor.map η) where
  row g i X := isIso_rowIcon η g i X
  col p _ _ h X := isIso_rowIcon_point η p (hη p) h X

/-- The morphism of planes of an identity is the identity. -/
theorem toPlaneHom_id (M : CentredCollage k Q A.Obj A'.Obj) :
    (Hom.id M).toPlaneHom = PlaneHom.id M.toPlane := by
  refine PlaneHom.ext_of_comparisons (funext fun p ↦ funext fun q ↦ funext fun g ↦ rowHom_id p q g)
    (fun {p q r} g g' {i j} h X Y ↦ ?_) fun p {i j} h ↦ ?_ <;>
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- The morphism of planes of a composite is the composite of the morphisms of planes. -/
theorem toPlaneHom_comp {R : CentredCollage k Q A.Obj A'.Obj} (F : Hom M N) (G : Hom N R) :
    (F.comp G).toPlaneHom = F.toPlaneHom.comp G.toPlaneHom := by
  refine PlaneHom.ext_of_comparisons
    (funext fun p ↦ funext fun q ↦ funext fun g ↦ rowHom_comp F G p q g)
    (fun {p q r} g g' {i j} h X Y ↦ ?_) fun p {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [heq_of_eq (Iso.ext (Category.id_comp _).symm), HEq.rfl,
      heq_of_eq (Iso.ext (Category.id_comp _).symm)]
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [heq_of_eq (Iso.ext (Category.id_comp _).symm), HEq.rfl,
      heq_of_eq (Iso.ext (Category.id_comp _).symm)]

/-- Morphisms of rows of a restriction are those at the images of the points. -/
theorem rowHom_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (F : Hom M N) (p q : Q')
    (g : p ≤ q) : (F.restrict f).rowHom p q g = F.rowHom (f p) (f q) (f.monotone g) :=
  rfl

/-- Restriction of morphisms of centred collages restricts the morphisms of planes. -/
theorem toPlaneHom_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) (F : Hom M N) :
    HEq (F.restrict f).toPlaneHom (F.toPlaneHom.restrict OrderHom.id f) := by
  refine PlaneHom.heq_of_heq (M.toPlane_restrict f) (N.toPlane_restrict f) (fun p q g ↦ ?_)
    (fun {p q r} g g' {i j} h X Y X' Y' hX hY ↦ ?_) fun p {i j} h ↦ ?_
  · exact (heq_of_eq (rowHom_restrict f F p q g)).trans (collageHom_restrict_id _).symm
  · obtain rfl := eq_of_heq hX
    obtain rfl := eq_of_heq hY
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- Restriction of icons of centred collages restricts the icons of planes. -/
theorem toPlaneHomFunctor_map_restrict {Q' : Type} [Preorder Q'] (f : Q' →o Q) {F G : Hom M N}
    (η : F ⟶ G) :
    HEq (toPlaneHomFunctor.map ((restrictFunctor f).map η))
      ((PlaneHom.restrictFunctor OrderHom.id f).map (toPlaneHomFunctor.map η)) := by
  refine PlaneHom.icon_heq_of_heq (M.toPlane_restrict f) (N.toPlane_restrict f)
    (F.toPlaneHom_restrict f) (G.toPlaneHom_restrict f) fun p q g ↦
      CollageHom.icon_heq_of_heq ((M.row_restrict f p q g).trans (collage_restrict_id _).symm)
        ((N.row_restrict f p q g).trans (collage_restrict_id _).symm)
        ((heq_of_eq (rowHom_restrict f F p q g)).trans (collageHom_restrict_id _).symm)
        ((heq_of_eq (rowHom_restrict f G p q g)).trans (collageHom_restrict_id _).symm)
        fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- Equal morphisms between equal centred collages give the same morphism of planes. -/
theorem toPlaneHom_heq {M' N' : CentredCollage k Q A.Obj A'.Obj} (hM : M = M') (hN : N = N')
    {F : Hom M N} {F' : Hom M' N'} (h : HEq F F') : HEq F.toPlaneHom F'.toPlaneHom := by
  subst hM hN
  cases h
  rfl

/-- Equal icons between equal centred collages give the same icon of planes. -/
theorem toPlaneHomFunctor_map_heq {M' N' : CentredCollage k Q A.Obj A'.Obj} (hM : M = M')
    (hN : N = N') {F G : Hom M N} {F' G' : Hom M' N'} (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G}
    {η' : F' ⟶ G'} (h : HEq η η') :
    HEq (toPlaneHomFunctor.map η) (toPlaneHomFunctor.map η') := by
  subst hM hN
  cases hF
  cases hG
  cases h
  rfl

end Hom

end CentredCollage

end BraidedDualizability.BrTensModel

end
