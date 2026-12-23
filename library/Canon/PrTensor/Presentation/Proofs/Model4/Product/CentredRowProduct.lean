import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentralSquare

/-!
# The rows of a product of centred collages

A product of centred collages gives a product of the rows of their planes: monoidal functors of
pairs of the acting categories at the two vertices, the product of the collages on the edge, and
as exchanges the comparisons of the central systems followed by those of the product.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredProduct.rowProduct`: the product of the rows.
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

/-- The product of cells and objects of the rows. -/
def rowFunctor (p q : Q) (g : p ≤ q) : ∀ (i j : Fin 2) (h : i ≤ j),
    (M.row p q g).Cell i j h ⥤ (M'.row p q g).Cell i j h ⥤ (MM.row p q g).Cell i j h
  | 0, 0, _ => Functor.curry.obj T
  | 0, 1, _ => P.product.functor p q g
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Functor.curry.obj U

/-- The exchange of the product of the rows with their composition. -/
def rowInterchange (p q : Q) (g : p ≤ q) : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : (M.row p q g).Cell i j h) (Y : (M'.row p q g).Cell i j h)
    (X' : (M.row p q g).Cell j l h') (Y' : (M'.row p q g).Cell j l h'),
    (MM.row p q g).mul h h' (((P.rowFunctor p q g i j h).obj X).obj Y)
        (((P.rowFunctor p q g j l h').obj X').obj Y') ≅
      ((P.rowFunctor p q g i l (h.trans h')).obj ((M.row p q g).mul h h' X X')).obj
        ((M'.row p q g).mul h h' Y Y') :=
  fun {i j l} h h' ↦ match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) ↦
    Functor.Monoidal.μIso T (X, Y) (X', Y')
  | 0, 0, 1, _, _ => fun (X : A.Obj) (Y : A'.Obj) (X' : M.collage.Cell p q g)
      (Y' : M'.collage.Cell p q g) ↦
    MM.collage.mulIso le_rfl g (P.left.iso p X Y) (Iso.refl _) ≪≫
      P.product.interchange le_rfl g _ _ X' Y'
  | 0, 1, 0, _, h => absurd h (by decide)
  | 0, 1, 1, _, _ => fun (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g) (X' : C.Obj)
      (Y' : C'.Obj) ↦
    MM.collage.mulIso g le_rfl (Iso.refl _) (P.right.iso q X' Y') ≪≫
      P.product.interchange g le_rfl X Y _ _
  | 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 1, _, _ => fun (X : C.Obj) (Y : C'.Obj) (X' : C.Obj) (Y' : C'.Obj) ↦
    Functor.Monoidal.μIso U (X, Y) (X', Y')

variable (hT : IsCocontinuousBilinear k (Functor.curry.obj T))
  (hU : IsCocontinuousBilinear k (Functor.curry.obj U))

/-- The product of the rows of a product of centred collages. -/
def rowProduct (p q : Q) (g : p ≤ q) :
    CollageProduct (M.row p q g) (M'.row p q g) (MM.row p q g) where
  functor := P.rowFunctor p q g
  cocontinuous_left i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [hT.cocontinuousLinear_left, P.product.cocontinuous_left p q g,
      hU.cocontinuousLinear_left]
  cocontinuous_right i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [hT.cocontinuousLinear_right, P.product.cocontinuous_right p q g,
      hU.cocontinuousLinear_right]
  interchange h h' := P.rowInterchange p q g h h'
  unitIso i := match i with
    | 0 => Functor.Monoidal.εIso T
    | 1 => Functor.Monoidal.εIso U
  interchange_naturality {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (Collage.pointProduct T hT).interchange_naturality (i := 0) le_rfl le_rfl
    · intro X₁ X₂ f Y₁ Y₂ f₂ X₁' X₂' f' Y₁' Y₂' f₂'
      change A.Obj at X₁ X₂; change A'.Obj at Y₁ Y₂; change M.collage.Cell p q g at X₁' X₂'
      change M'.collage.Cell p q g at Y₁' Y₂'
      change X₁ ⟶ X₂ at f; change Y₁ ⟶ Y₂ at f₂; change X₁' ⟶ X₂' at f'; change Y₁' ⟶ Y₂' at f₂'
      have e₁ : ProductLiesOver P.product (P.left.iso p X₁ Y₁).hom (P.left.iso p X₂ Y₂).hom
          ((MM.left.obj p).map (bimap (Functor.curry.obj T) f f₂)) ((M.left.obj p).map f)
          ((M'.left.obj p).map f₂) := by
        rw [TensModel.bimap_curry]
        exact P.left.naturality p f f₂
      have e₂ : ProductLiesOver P.product (𝟙 _) (𝟙 _) (P.product.map g f' f₂') f' f₂' :=
        (Category.comp_id _).trans (Category.id_comp _).symm
      exact e₁.mulHom e₂
    · intro X₁ X₂ f Y₁ Y₂ f₂ X₁' X₂' f' Y₁' Y₂' f₂'
      change M.collage.Cell p q g at X₁ X₂; change M'.collage.Cell p q g at Y₁ Y₂
      change C.Obj at X₁' X₂'; change C'.Obj at Y₁' Y₂'
      change X₁ ⟶ X₂ at f; change Y₁ ⟶ Y₂ at f₂; change X₁' ⟶ X₂' at f'; change Y₁' ⟶ Y₂' at f₂'
      have e₁ : ProductLiesOver P.product (P.right.iso q X₁' Y₁').hom (P.right.iso q X₂' Y₂').hom
          ((MM.right.obj q).map (bimap (Functor.curry.obj U) f' f₂')) ((M.right.obj q).map f')
          ((M'.right.obj q).map f₂') := by
        rw [TensModel.bimap_curry]
        exact P.right.naturality q f' f₂'
      have e₂ : ProductLiesOver P.product (𝟙 _) (𝟙 _) (P.product.map g f f₂) f f₂ :=
        (Category.comp_id _).trans (Category.id_comp _).symm
      exact e₂.mulHom e₁
    · exact (Collage.pointProduct U hU).interchange_naturality (i := 0) le_rfl le_rfl
  interchange_assoc {i j l m} h h' h'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      fin_cases m <;> (try exact absurd h'' (by decide))
    · exact (Collage.pointProduct T hT).interchange_assoc (i := 0) le_rfl le_rfl le_rfl
    · intro (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) (X'' : M.collage.Cell p q g)
        (Y'' : M'.collage.Cell p q g)
      exact P.left.actionAssoc_left g X X' Y Y' X'' Y''
    · intro (X : A.Obj) (Y : A'.Obj) (X' : M.collage.Cell p q g) (Y' : M'.collage.Cell p q g)
        (X'' : C.Obj) (Y'' : C'.Obj)
      exact productPair_assoc_middle P.product le_rfl g le_rfl (P.left.iso p X Y).hom
        (P.right.iso q X'' Y'').hom
    · intro (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g) (X' : C.Obj) (Y' : C'.Obj)
        (X'' : C.Obj) (Y'' : C'.Obj)
      exact P.right.actionAssoc_right g X Y X' X'' Y' Y''
    · exact (Collage.pointProduct U hU).interchange_assoc (i := 0) le_rfl le_rfl le_rfl
  interchange_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Collage.pointProduct T hT).interchange_lu (i := 0) le_rfl
    · intro (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g)
      exact P.left.actionUnit_left g X Y
    · exact (Collage.pointProduct U hU).interchange_lu (i := 0) le_rfl
  interchange_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (Collage.pointProduct T hT).interchange_ru (i := 0) le_rfl
    · intro (X : M.collage.Cell p q g) (Y : M'.collage.Cell p q g)
      exact P.right.actionUnit_right g X Y
    · exact (Collage.pointProduct U hU).interchange_ru (i := 0) le_rfl

/-- The products of the rows are Deligne–Kelly products when the functors of pairs and the
products of the cells are. -/
theorem isDeligneKellyProduct_rowProduct (hT' : IsDeligneKellyProduct k (Functor.curry.obj T))
    (hU' : IsDeligneKellyProduct k (Functor.curry.obj U))
    (hP : ∀ p q g, IsDeligneKellyProduct k (P.product.functor p q g)) (p q : Q) (g : p ≤ q)
    (i j : Fin 2) (h : i ≤ j) :
    IsDeligneKellyProduct k ((P.rowProduct hT hU p q g).functor i j h) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [hT', hP p q g, hU']

end CentredProduct

end BraidedDualizability.BrTensModel

end
