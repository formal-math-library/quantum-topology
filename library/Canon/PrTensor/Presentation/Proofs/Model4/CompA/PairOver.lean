import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow
import Canon.PrTensor.Presentation.Proofs.Model4.Product.ProductSquare

/-!
# Exchanges over pairs of maps

Further rules for maps of cells that lie over pairs of maps of a product of collages: maps pass
into and out of the comparison of a composite, and an exchange of middle factors lies over the
exchanges in the factors.

## Main results

* `BraidedDualizability.BrTensModel.productPair_map`: pairs of maps after a comparison.
* `BraidedDualizability.BrTensModel.ProductLiesOver.middleIso`: exchanges of middle factors lie
  over exchanges in the factors.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ : CollageProduct A B C)

/-- Pairs of maps after the comparisons of the factors follow that of their composite. -/
theorem productPair_map {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ U₁ : A.Cell i j h}
    {X₂ U₂ : B.Cell i j h} {Y₁ V₁ : A.Cell j l h'} {Y₂ V₂ : B.Cell j l h'} {X : C.Cell i j h}
    {Y : C.Cell j l h'} (a : X ⟶ Φ.obj h X₁ X₂) (b : Y ⟶ Φ.obj h' Y₁ Y₂) (f₁ : X₁ ⟶ U₁)
    (f₂ : X₂ ⟶ U₂) (g₁ : Y₁ ⟶ V₁) (g₂ : Y₂ ⟶ V₂) :
    productPair Φ h h' (a ≫ Φ.map h f₁ f₂) (b ≫ Φ.map h' g₁ g₂) =
      productPair Φ h h' a b ≫
        Φ.map (h.trans h') (A.mulHom h h' f₁ g₁) (B.mulHom h h' f₂ g₂) := by
  simp only [productPair, ← C.mulHom_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (Φ.interchange_naturality h h' f₁ f₂ g₁ g₂)

namespace ProductLiesOver

variable {Φ} {i j l p j' : P} {h : i ≤ j} {h' : j ≤ l} {k₁ : i ≤ j'} {k₂ : j' ≤ l}

/-- An exchange of middle factors lies over the exchanges in the factors when the crossing lies
over the crossings. -/
theorem middleIso {t : P} {g₁ : t ≤ i} {g₂ : l ≤ p}
    {F₁ : A.Cell t i g₁} {F₂ : B.Cell t i g₁} {F : C.Cell t i g₁}
    {U₁ : A.Cell i j h} {U₂ : B.Cell i j h} {U : C.Cell i j h}
    {V₁ : A.Cell j l h'} {V₂ : B.Cell j l h'} {V : C.Cell j l h'}
    {U₁' : A.Cell i j' k₁} {U₂' : B.Cell i j' k₁} {U' : C.Cell i j' k₁}
    {V₁' : A.Cell j' l k₂} {V₂' : B.Cell j' l k₂} {V' : C.Cell j' l k₂}
    {I₁ : A.Cell l p g₂} {I₂ : B.Cell l p g₂} {I : C.Cell l p g₂}
    (cF : F ⟶ Φ.obj g₁ F₁ F₂) (cU : U ⟶ Φ.obj h U₁ U₂) (cV : V ⟶ Φ.obj h' V₁ V₂)
    (cU' : U' ⟶ Φ.obj k₁ U₁' U₂') (cV' : V' ⟶ Φ.obj k₂ V₁' V₂') (cI : I ⟶ Φ.obj g₂ I₁ I₂)
    {δ : C.mul h h' U V ≅ C.mul k₁ k₂ U' V'} {δ₁ : A.mul h h' U₁ V₁ ≅ A.mul k₁ k₂ U₁' V₁'}
    {δ₂ : B.mul h h' U₂ V₂ ≅ B.mul k₁ k₂ U₂' V₂'}
    (e : ProductLiesOver Φ (productPair Φ h h' cU cV) (productPair Φ k₁ k₂ cU' cV') δ.hom δ₁.hom
      δ₂.hom) :
    ProductLiesOver Φ
      (productPair Φ (g₁.trans h) (h'.trans g₂) (productPair Φ g₁ h cF cU)
        (productPair Φ h' g₂ cV cI))
      (productPair Φ (g₁.trans k₁) (k₂.trans g₂) (productPair Φ g₁ k₁ cF cU')
        (productPair Φ k₂ g₂ cV' cI))
      (BrTensModel.middleIso F δ I).hom (BrTensModel.middleIso F₁ δ₁ I₁).hom
      (BrTensModel.middleIso F₂ δ₂ I₂).hom := by
  simp only [middleIso_hom]
  exact ProductLiesOver.exchange cF cU cV cU' cV' cI e

end ProductLiesOver

end BraidedDualizability.BrTensModel

end
