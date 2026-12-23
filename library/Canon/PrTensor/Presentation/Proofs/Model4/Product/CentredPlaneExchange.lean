import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ProdComparison
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredRowProductHom

/-!
# Exchanges of a product of centred collages along the preorder

A product of centred collages exchanges with composition along the preorder by the constraints of
the functors of pairs where an acting category occurs and by those of the product of the collages
on the cells, and products of morphisms respect these exchanges.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredProduct.vinterchange`,
  `BraidedDualizability.BrTensModel.CentredProduct.vunitIso`: the exchanges.

## Main results

* `BraidedDualizability.BrTensModel.CentredProductHom.rowIso_vcomp`,
  `BraidedDualizability.BrTensModel.CentredProductHom.rowIso_vunit`: products of morphisms respect
  them.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredProduct

variable {A A' AA C C' CC : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory AA.Obj] [BraidedCategory AA.Obj] [MonoidalPreadditive AA.Obj]
  [MonoidalLinear k AA.Obj] [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C'.Obj] [BraidedCategory C'.Obj] [MonoidalPreadditive C'.Obj]
  [MonoidalLinear k C'.Obj] [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory CC.Obj] [BraidedCategory CC.Obj] [MonoidalPreadditive CC.Obj]
  [MonoidalLinear k CC.Obj] [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {T : A.Obj × A'.Obj ⥤ AA.Obj} [T.Monoidal] {U : C.Obj × C'.Obj ⥤ CC.Obj} [U.Monoidal]
  {M : CentredCollage k Q A.Obj C.Obj} {M' : CentredCollage k Q A'.Obj C'.Obj}
  {MM : CentredCollage k Q AA.Obj CC.Obj}
  (P : CentredProduct T U M M' MM)

/-- The exchange of the product with composition along the preorder. -/
def vinterchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M'.row p q g).Cell i j h)
    (X' : (M.row q r g').Cell i j h) (Y' : (M'.row q r g').Cell i j h),
    ((MM.prodFunctor g g' i j h).obj (((P.rowFunctor p q g i j h).obj X).obj Y)).obj
        (((P.rowFunctor q r g' i j h).obj X').obj Y') ≅
      ((P.rowFunctor p r (g.trans g') i j h).obj (((M.prodFunctor g g' i j h).obj X).obj X')).obj
        (((M'.prodFunctor g g' i j h).obj Y).obj Y') :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) ↦
    Functor.Monoidal.μIso T (X, Y) (X', Y')
  | 0, 1, _ => fun X Y X' Y' ↦ P.product.interchange g g' X Y X' Y'
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun (X : C.Obj) (Y : C'.Obj) (X' : C.Obj) (Y' : C'.Obj) ↦
    Functor.Monoidal.μIso U (X, Y) (X', Y')

/-- The product of the units along the preorder. -/
def vunitIso (p : Q) : ∀ {i j : Fin 2} (h : i ≤ j),
    MM.pointCell p i j h ≅
      ((P.rowFunctor p p le_rfl i j h).obj (M.pointCell p i j h)).obj (M'.pointCell p i j h) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => Functor.Monoidal.εIso T
  | 0, 1, _ => P.product.unitIso p
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Functor.Monoidal.εIso U

end CentredProduct

namespace CentredProductHom

variable {A A' AA C C' CC : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory AA.Obj] [BraidedCategory AA.Obj] [MonoidalPreadditive AA.Obj]
  [MonoidalLinear k AA.Obj] [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : AA.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C'.Obj] [BraidedCategory C'.Obj] [MonoidalPreadditive C'.Obj]
  [MonoidalLinear k C'.Obj] [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory CC.Obj] [BraidedCategory CC.Obj] [MonoidalPreadditive CC.Obj]
  [MonoidalLinear k CC.Obj] [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : CC.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {T : A.Obj × A'.Obj ⥤ AA.Obj} [T.Monoidal] {U : C.Obj × C'.Obj ⥤ CC.Obj} [U.Monoidal]
  {M N : CentredCollage k Q A.Obj C.Obj} {M' N' : CentredCollage k Q A'.Obj C'.Obj}
  {MM NN : CentredCollage k Q AA.Obj CC.Obj}
  {Φ : CentredProduct T U M M' MM} {Ψ : CentredProduct T U N N' NN}
  {F : CentredCollage.Hom M N} {F' : CentredCollage.Hom M' N'} {FF : CentredCollage.Hom MM NN}
  (e : CentredProductHom Φ Ψ F F' FF)

/-- The comparisons commute with composition along the preorder. -/
theorem rowIso_vcomp {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : Fin 2} (h : i ≤ j)
    (X : (M.row p q g).Cell i j h) (Y : (M'.row p q g).Cell i j h)
    (X' : (M.row q r g').Cell i j h) (Y' : (M'.row q r g').Cell i j h) :
    (Ψ.vinterchange g g' h (((F.rowHom p q g).app i j h).obj X)
          (((F'.rowHom p q g).app i j h).obj Y) (((F.rowHom q r g').app i j h).obj X')
          (((F'.rowHom q r g').app i j h).obj Y')).hom ≫
        bimap (Ψ.rowFunctor p r (g.trans g') i j h) (F.prodComparison g g' h X X').hom
            (F'.prodComparison g g' h Y Y').hom ≫
          (e.rowIso p r (g.trans g') h _ _).hom =
      bimap (NN.prodFunctor g g' i j h) (e.rowIso p q g h X Y).hom
          (e.rowIso q r g' h X' Y').hom ≫
        (FF.prodComparison g g' h _ _).hom ≫
          ((FF.rowHom p r (g.trans g')).app i j h).map (Φ.vinterchange g g' h X Y X' Y').hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · change A.Obj at X X'
    change A'.Obj at Y Y'
    change Functor.LaxMonoidal.μ T (X, Y) (X', Y') ≫
        bimap (Functor.curry.obj T) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
      (𝟙 (T.obj (X, Y)) ▷ T.obj (X', Y') ≫ T.obj (X, Y) ◁ 𝟙 (T.obj (X', Y'))) ≫ 𝟙 _ ≫
        Functor.LaxMonoidal.μ T (X, Y) (X', Y')
    rw [TensModel.bimap_id]
    simp
  · exact e.hom.iso_comp g g' X Y X' Y'
  · change C.Obj at X X'
    change C'.Obj at Y Y'
    change Functor.LaxMonoidal.μ U (X, Y) (X', Y') ≫
        bimap (Functor.curry.obj U) (𝟙 (X ⊗ X')) (𝟙 (Y ⊗ Y')) ≫ 𝟙 _ =
      (𝟙 (U.obj (X, Y)) ▷ U.obj (X', Y') ≫ U.obj (X, Y) ◁ 𝟙 (U.obj (X', Y'))) ≫ 𝟙 _ ≫
        Functor.LaxMonoidal.μ U (X, Y) (X', Y')
    rw [TensModel.bimap_id]
    simp

/-- The comparisons respect units along the preorder. -/
theorem rowIso_vunit (p : Q) {i j : Fin 2} (h : i ≤ j) :
    (Ψ.vunitIso p h).hom ≫
        bimap (Ψ.rowFunctor p p le_rfl i j h) (F.pointComparison p h).hom
            (F'.pointComparison p h).hom ≫
          (e.rowIso p p le_rfl h _ _).hom =
      (FF.pointComparison p h).hom ≫
        ((FF.rowHom p p le_rfl).app i j h).map (Φ.vunitIso p h).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · change Functor.LaxMonoidal.ε T ≫
        bimap (Functor.curry.obj T) (𝟙 (𝟙_ A.Obj)) (𝟙 (𝟙_ A'.Obj)) ≫ 𝟙 _ =
      𝟙 _ ≫ Functor.LaxMonoidal.ε T
    rw [TensModel.bimap_id]
    simp
  · exact e.hom.iso_unit p
  · change Functor.LaxMonoidal.ε U ≫
        bimap (Functor.curry.obj U) (𝟙 (𝟙_ C.Obj)) (𝟙 (𝟙_ C'.Obj)) ≫ 𝟙 _ =
      𝟙 _ ≫ Functor.LaxMonoidal.ε U
    rw [TensModel.bimap_id]
    simp

end CentredProductHom

end BraidedDualizability.BrTensModel

end
