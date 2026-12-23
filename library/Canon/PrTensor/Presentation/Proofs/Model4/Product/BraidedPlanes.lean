import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.BraidedCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.Flip
import Canon.PrTensor.Presentation.Proofs.Model4.Product.ProdBraided

/-!
# Products of the constant planes of braided tensor categories

A monoidal bilinear functor of pairs of coded braided tensor categories that is braided
componentwise is a product of their constant planes: its exchange is the structure of a monoidal
functor along both compositions, and the two agree because it carries exchanges of middle factors
to exchanges of middle factors. Products of braided tensor categories are of this kind on codes.

## Main definitions

* `BraidedDualizability.BrTensModel.braidedPlaneProduct`: the product of constant planes;
* `BraidedDualizability.BrTensModel.brPlaneProduct`: that of a product of braided tensor categories.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

section Unit

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal]

/-- The two units of a monoidal functor compose to the one along the unitor, read backwards. -/
theorem ε_μ_leftUnitor_inv :
    (λ_ (𝟙_ D)).inv ≫ (ε F ▷ 𝟙_ D ≫ F.obj (𝟙_ C) ◁ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) =
      ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
  rw [← Functor.LaxMonoidal.left_unitality_inv, ← whisker_exchange, Category.assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- The two units of a monoidal functor compose to the one along the unitor. -/
theorem leftUnitor_hom_ε :
    (λ_ (𝟙_ D)).hom ≫ ε F =
      (ε F ▷ 𝟙_ D ≫ F.obj (𝟙_ C) ◁ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom := by
  rw [← whisker_exchange, Category.assoc, ← Functor.LaxMonoidal.left_unitality,
    leftUnitor_naturality]

end Unit

section Coded

variable {A A' P : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory P.Obj] [BraidedCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (T : A.Obj × A'.Obj ⥤ P.Obj) [T.Monoidal] (hT : TensorCat.IsProdBraided T)
  (hc : IsCocontinuousBilinear k (Functor.curry.obj T))

/-- The product of constant planes of a functor of pairs that is braided componentwise. -/
def braidedPlaneProduct (Q : Type) [Preorder Q] :
    PlaneProduct (braidedPlane A Q) (braidedPlane A' Q) (braidedPlane P Q) where
  row _ _ _ := Collage.pointProduct T hc
  vinterchange _ _ _ _ _ (X : A.Obj) (Y : A'.Obj) (X' : A.Obj) (Y' : A'.Obj) :=
    Functor.Monoidal.μIso T (X, Y) (X', Y')
  vunitIso _ _ _ _ := Functor.Monoidal.εIso T
  vinterchange_naturality := fun {p q r} _ _ {i j} _ ↦
    (Collage.pointProduct T hc).interchange_naturality (i := 0) le_rfl le_rfl
  vinterchange_assoc := fun {p q r s} _ _ _ {i j} _ ↦
    (Collage.pointProduct T hc).interchange_assoc (i := 0) le_rfl le_rfl le_rfl
  vinterchange_lu := fun {p q} _ {i j} _ ↦
    (Collage.pointProduct T hc).interchange_lu (i := 0) le_rfl
  vinterchange_ru := fun {p q} _ {i j} _ ↦
    (Collage.pointProduct T hc).interchange_ru (i := 0) le_rfl
  vinterchange_comp {p q r} g g' {i j l} h h' := fun (X : A.Obj) (Y : A'.Obj) (X' : A.Obj)
      (Y' : A'.Obj) (Z : A.Obj) (W : A'.Obj) (Z' : A.Obj) (W' : A'.Obj) ↦ by
    change tensorμ (T.obj (X, Y)) (T.obj (X', Y')) (T.obj (Z, W)) (T.obj (Z', W')) ≫
        (μ T (X, Y) (Z, W) ▷ _ ≫ _ ◁ μ T (X', Y') (Z', W')) ≫
          μ T ((X, Y) ⊗ (Z, W)) ((X', Y') ⊗ (Z', W')) =
      (μ T (X, Y) (X', Y') ▷ _ ≫ _ ◁ μ T (Z, W) (Z', W')) ≫
        μ T ((X, Y) ⊗ (X', Y')) ((Z, W) ⊗ (Z', W')) ≫
          bimap (Functor.curry.obj T) (tensorμ X X' Z Z') (tensorμ Y Y' W W')
    rw [bimap_curry, ← tensorHom_def, ← tensorHom_def]
    exact (tensorμ_μ_prod T hT (X, Y) (X', Y') (Z, W) (Z', W')).symm
  vinterchange_unit g g' i := by
    change (λ_ (𝟙_ P.Obj)).inv ≫ (ε T ▷ 𝟙_ P.Obj ≫ T.obj (𝟙_ A.Obj, 𝟙_ A'.Obj) ◁ ε T) ≫
        μ T (𝟙_ A.Obj, 𝟙_ A'.Obj) (𝟙_ A.Obj, 𝟙_ A'.Obj) =
      ε T ≫ bimap (Functor.curry.obj T) (λ_ (𝟙_ A.Obj)).inv (λ_ (𝟙_ A'.Obj)).inv
    rw [bimap_curry]
    exact ε_μ_leftUnitor_inv T
  vunitIso_comp p {i j l} h h' := by
    change (λ_ (𝟙_ P.Obj)).hom ≫ ε T =
      (ε T ▷ 𝟙_ P.Obj ≫ T.obj (𝟙_ A.Obj, 𝟙_ A'.Obj) ◁ ε T) ≫
        μ T (𝟙_ A.Obj, 𝟙_ A'.Obj) (𝟙_ A.Obj, 𝟙_ A'.Obj) ≫
          bimap (Functor.curry.obj T) (λ_ (𝟙_ A.Obj)).hom (λ_ (𝟙_ A'.Obj)).hom
    rw [bimap_curry]
    exact leftUnitor_hom_ε T
  vunitIso_unit p i := by
    change 𝟙 _ ≫ ε T = ε T ≫ bimap (Functor.curry.obj T) (𝟙 (𝟙_ A.Obj)) (𝟙 (𝟙_ A'.Obj))
    rw [bimap_curry]
    simp

variable (Q : Type) [Preorder Q]

end Coded

variable {X Y Z : PrTensor.BrTensCat k}

/-- A product of braided tensor categories on their codes. -/
abbrev brCodedBox (T : PrTensor.BrTensCat.Product X Y Z) : BrCode X × BrCode Y ⥤ BrCode Z :=
  TensModel.TensorCatProduct.codedBox (tensProduct (toTensProduct T))

/-- A product of braided tensor categories on their codes is monoidal. -/
instance brCodedBoxMonoidal (T : PrTensor.BrTensCat.Product X Y Z) : (brCodedBox T).Monoidal :=
  inferInstanceAs (((brDecode X).prod (brDecode Y) ⋙ T.functor) ⋙ brEncode Z).Monoidal

/-- A product of braided tensor categories is braided componentwise on codes. -/
theorem isProdBraided_brCodedBox (T : PrTensor.BrTensCat.Product X Y Z) :
    TensorCat.IsProdBraided (brCodedBox T) :=
  isProdBraided_comp _ (isProdBraided_prod_comp (brDecode X) (brDecode Y) T.functor
    T.isProdBraided) (brEncode Z)

/-- The product of constant planes of a product of braided tensor categories. -/
def brPlaneProduct (T : PrTensor.BrTensCat.Product X Y Z) (Q : Type) [Preorder Q] :
    PlaneProduct (braidedPlane (TensorCat.code (tens X.toTensCat)) Q)
      (braidedPlane (TensorCat.code (tens Y.toTensCat)) Q)
      (braidedPlane (TensorCat.code (tens Z.toTensCat)) Q) :=
  braidedPlaneProduct (brCodedBox T) (isProdBraided_brCodedBox T)
    (TensModel.TensorCatProduct.isDeligneKellyProduct_codedBox
      (tensProduct (toTensProduct T))).isCocontinuousBilinear Q

/-- The products of constant planes of products of braided tensor categories restrict. -/
theorem brPlaneProduct_restrict (T : PrTensor.BrTensCat.Product X Y Z) {Q Q' : Type} [Preorder Q]
    [Preorder Q'] (e : Q' →o Q) :
    (brPlaneProduct T Q).restrict OrderHom.id e = brPlaneProduct T Q' :=
  rfl

end BraidedDualizability.BrTensModel

end
