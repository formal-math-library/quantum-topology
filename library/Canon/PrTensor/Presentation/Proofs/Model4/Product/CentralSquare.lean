import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Product.ProductSquare

/-!
# Squares of a product of central systems

The crossings and constraints of a product of central systems lie over the pairs of those of the
factors; hence the exchanges of the product with cells respect the associators and units of
the actions.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystemProduct.productLiesOver_cross`: crossings;
* `BraidedDualizability.BrTensModel.CentralSystemProduct.productLiesOver_μ`: tensor constraints.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel.CentralSystemProduct

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B B' BB : Collage k Q}
  {A A' AA : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  [Category.{u} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A'] [Category.{u} AA]
  [MonoidalCategory AA] [Preadditive AA] [Linear k AA] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a} {br'' : ∀ a a' : AA, a ⊗ a' ≅ a' ⊗ a}
  {Φ : CollageProduct B B' BB} {T : A × A' ⥤ AA} [T.Monoidal] {S : CentralSystem B A br}
  {S' : CentralSystem B' A' br'} {SS : CentralSystem BB AA br''}
  (θ : CentralSystemProduct Φ T S S' SS)

/-- The crossing lies over the pair of crossings. -/
theorem productLiesOver_cross {p q : Q} (g : p ≤ q) (a : A) (a' : A') {X : B.Cell p q g}
    {Y : B'.Cell p q g} {XY : BB.Cell p q g} (c : XY ⟶ Φ.obj g X Y) :
    ProductLiesOver Φ (productPair Φ le_rfl g (θ.iso p a a').hom c)
      (productPair Φ g le_rfl c (θ.iso q a a').hom)
      (SS.cross g (T.obj (a, a')) XY).hom (S.cross g a X).hom (S'.cross g a' Y).hom := by
  unfold ProductLiesOver productPair
  have h₁ : BB.mulHom le_rfl g (θ.iso p a a').hom c =
      BB.mulLeft le_rfl g _ c ≫ BB.mulRight le_rfl g (θ.iso p a a').hom (Φ.obj g X Y) := by
    rw [← BB.mulHom_id_left, ← BB.mulHom_id_right, BB.mulHom_comp, Category.id_comp,
      Category.comp_id]
  have h₂ : BB.mulHom g le_rfl c (θ.iso q a a').hom =
      BB.mulRight g le_rfl c _ ≫ BB.mulLeft g le_rfl (Φ.obj g X Y) (θ.iso q a a').hom := by
    rw [← BB.mulHom_id_left, ← BB.mulHom_id_right, BB.mulHom_comp, Category.id_comp,
      Category.comp_id]
  simp only [h₁, h₂, Category.assoc]
  rw [θ.iso_cross g a a' X Y, reassoc_of% (SS.cross_naturality_right g (T.obj (a, a')) c)]

/-- The tensor constraint lies over the pair of tensor constraints. -/
theorem productLiesOver_μ (q : Q) (a b : A) (a' b' : A') :
    ProductLiesOver Φ (productPair Φ le_rfl le_rfl (θ.iso q a a').hom (θ.iso q b b').hom)
      ((SS.obj q).map (Functor.LaxMonoidal.μ T (a, a') (b, b')) ≫ (θ.iso q (a ⊗ b) (a' ⊗ b')).hom)
      (SS.μ q (T.obj (a, a')) (T.obj (b, b'))).hom (S.μ q a b).hom (S'.μ q a' b').hom :=
  (θ.iso_μ q a b a' b').symm.trans (Category.assoc _ _ _).symm

/-- The unit constraint lies over the pair of unit constraints. -/
theorem productLiesOver_ε (q : Q) :
    ProductLiesOver Φ (Φ.unitIso q).hom
      ((SS.obj q).map (Functor.LaxMonoidal.ε T) ≫ (θ.iso q (𝟙_ A) (𝟙_ A')).hom)
      (SS.ε q).hom (S.ε q).hom (S'.ε q).hom :=
  θ.iso_ε q

/-- The exchanges with cells respect the associators of the actions from the left. -/
theorem actionAssoc_left {p q : Q} (g : p ≤ q) (a b : A) (a' b' : A') (X : B.Cell p q g)
    (Y : B'.Cell p q g) :
    BB.mulRight le_rfl g ((SS.obj p).map (Functor.LaxMonoidal.μ T (a, a') (b, b'))) (Φ.obj g X Y) ≫
        productPair Φ le_rfl g (θ.iso p (a ⊗ b) (a' ⊗ b')).hom (𝟙 (Φ.obj g X Y)) ≫
          Φ.map g
            (B.mulRight le_rfl g (S.μ p a b).inv X ≫ (B.assoc le_rfl le_rfl g _ _ X).hom)
            (B'.mulRight le_rfl g (S'.μ p a' b').inv Y ≫ (B'.assoc le_rfl le_rfl g _ _ Y).hom) =
      (BB.mulRight le_rfl g (SS.μ p (T.obj (a, a')) (T.obj (b, b'))).inv _ ≫
          (BB.assoc le_rfl le_rfl g _ _ _).hom) ≫
        BB.mulLeft le_rfl g _ (productPair Φ le_rfl g (θ.iso p b b').hom (𝟙 (Φ.obj g X Y))) ≫
          productPair Φ le_rfl g (θ.iso p a a').hom (𝟙 _) := by
  rw [mulLeft_productPair, ← Category.assoc, mulRight_productPair, Category.comp_id]
  exact (((θ.productLiesOver_μ p a b a' b').symm.mulRight (𝟙 _)).comp
    (ProductLiesOver.assoc _ _ _)).eq.symm

/-- The exchanges with cells respect the associators of the actions from the right. -/
theorem actionAssoc_right {p q : Q} (g : p ≤ q) (X : B.Cell p q g) (Y : B'.Cell p q g) (a b : A)
    (a' b' : A') :
    BB.mulRight g le_rfl (productPair Φ g le_rfl (𝟙 (Φ.obj g X Y)) (θ.iso q a a').hom)
          ((SS.obj q).obj (T.obj (b, b'))) ≫
        productPair Φ g le_rfl (𝟙 _) (θ.iso q b b').hom ≫
          Φ.map g
            ((B.assoc g le_rfl le_rfl X _ _).hom ≫ B.mulLeft g le_rfl X (S.μ q a b).hom)
            ((B'.assoc g le_rfl le_rfl Y _ _).hom ≫ B'.mulLeft g le_rfl Y (S'.μ q a' b').hom) =
      ((BB.assoc g le_rfl le_rfl _ _ _).hom ≫
          BB.mulLeft g le_rfl _ (SS.μ q (T.obj (a, a')) (T.obj (b, b'))).hom) ≫
        BB.mulLeft g le_rfl (Φ.obj g X Y)
            ((SS.obj q).map (Functor.LaxMonoidal.μ T (a, a') (b, b'))) ≫
          productPair Φ g le_rfl (𝟙 _) (θ.iso q (a ⊗ b) (a' ⊗ b')).hom := by
  rw [mulLeft_productPair, ← Category.assoc, mulRight_productPair, Category.comp_id]
  exact ((ProductLiesOver.assoc _ _ _).comp
    ((θ.productLiesOver_μ q a b a' b').mulLeft (𝟙 _))).eq.symm

/-- The exchanges with cells respect the units of the actions from the left. -/
theorem actionUnit_left {p q : Q} (g : p ≤ q) (X : B.Cell p q g) (Y : B'.Cell p q g) :
    BB.mulRight le_rfl g ((SS.obj p).map (Functor.LaxMonoidal.ε T)) (Φ.obj g X Y) ≫
        productPair Φ le_rfl g (θ.iso p (𝟙_ A) (𝟙_ A')).hom (𝟙 _) ≫
          Φ.map g (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom)
            (B'.mulRight le_rfl g (S'.ε p).inv Y ≫ (B'.lu g Y).hom) =
      BB.mulRight le_rfl g (SS.ε p).inv _ ≫ (BB.lu g (Φ.obj g X Y)).hom := by
  rw [← Category.assoc, mulRight_productPair]
  exact (((θ.productLiesOver_ε p).symm.mulRight (𝟙 _)).comp
    (ProductLiesOver.leftUnitor (𝟙 _))).eq.symm.trans (Category.comp_id _)

/-- The exchanges with cells respect the units of the actions from the right. -/
theorem actionUnit_right {p q : Q} (g : p ≤ q) (X : B.Cell p q g) (Y : B'.Cell p q g) :
    BB.mulLeft g le_rfl (Φ.obj g X Y) ((SS.obj q).map (Functor.LaxMonoidal.ε T)) ≫
        productPair Φ g le_rfl (𝟙 _) (θ.iso q (𝟙_ A) (𝟙_ A')).hom ≫
          Φ.map g (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom)
            (B'.mulLeft g le_rfl Y (S'.ε q).inv ≫ (B'.ru g Y).hom) =
      BB.mulLeft g le_rfl _ (SS.ε q).inv ≫ (BB.ru g (Φ.obj g X Y)).hom := by
  rw [← Category.assoc, mulLeft_productPair]
  exact (((θ.productLiesOver_ε q).symm.mulLeft (𝟙 _)).comp
    (ProductLiesOver.rightUnitor (𝟙 _))).eq.symm.trans (Category.comp_id _)

end BraidedDualizability.BrTensModel.CentralSystemProduct

end
