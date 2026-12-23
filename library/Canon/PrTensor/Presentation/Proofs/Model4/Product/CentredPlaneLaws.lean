import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentralExchange

/-!
# The laws of a product of planes of centred collages, one box at a time

On the boxes of a product of planes of centred collages where cells occur the laws say that the
interchanges and units of the central systems lie over those of the factors.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystemProduct.leftExchange_cube`,
  `BraidedDualizability.BrTensModel.CentralSystemProduct.rightExchange_cube`: the exchanges of the
  product commute with the interchanges.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentralSystemProduct

variable {B B' BB : Collage k Q}
  {A A' AA : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  [Category.{u} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A'] [Category.{u} AA]
  [MonoidalCategory AA] [Preadditive AA] [Linear k AA] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a} {br'' : ∀ a a' : AA, a ⊗ a' ≅ a' ⊗ a}
  {Φ : CollageProduct B B' BB} {T : A × A' ⥤ AA} [T.Monoidal] {S : CentralSystem B A br}
  {S' : CentralSystem B' A' br'} {SS : CentralSystem BB AA br''}
  (θ : CentralSystemProduct Φ T S S' SS) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The two exchanges and the interchanges of actions from the left commute. -/
theorem leftExchange_cube (a b : A) (a' b' : A') (X : B.Cell p q g) (X' : B'.Cell p q g)
    (Y : B.Cell q r g') (Y' : B'.Cell q r g') :
    (SS.leftExchange g g' (T.obj (a, a')) (T.obj (b, b')) (Φ.obj g X X') (Φ.obj g' Y Y')).hom ≫
        BB.mulHom g g' (productPair Φ le_rfl g (θ.iso p a a').hom (𝟙 (Φ.obj g X X')))
            (productPair Φ le_rfl g' (θ.iso q b b').hom (𝟙 (Φ.obj g' Y Y'))) ≫
          (Φ.interchange g g' _ _ _ _).hom =
      BB.mulHom le_rfl (g.trans g') ((SS.obj p).map (μ T (a, a') (b, b')))
          (Φ.interchange g g' X X' Y Y').hom ≫
        productPair Φ le_rfl (g.trans g') (θ.iso p (a ⊗ b) (a' ⊗ b')).hom (𝟙 _) ≫
          Φ.map (g.trans g') (S.leftExchange g g' a b X Y).hom
            (S'.leftExchange g g' a' b' X' Y').hom := by
  rw [← Category.assoc (BB.mulHom le_rfl (g.trans g') _ _), mulHom_productPair, Category.comp_id,
    ← productPair_id Φ g g' X X' Y Y']
  exact (θ.productLiesOver_leftExchange g g' a b a' b' (𝟙 _) (𝟙 _)).eq

/-- The two exchanges and the interchanges of actions from the right commute. -/
theorem rightExchange_cube (X : B.Cell p q g) (X' : B'.Cell p q g) (Y : B.Cell q r g')
    (Y' : B'.Cell q r g') (a b : A) (a' b' : A') :
    (SS.rightExchange g g' (Φ.obj g X X') (Φ.obj g' Y Y') (T.obj (a, a')) (T.obj (b, b'))).hom ≫
        BB.mulHom g g' (productPair Φ g le_rfl (𝟙 (Φ.obj g X X')) (θ.iso q a a').hom)
            (productPair Φ g' le_rfl (𝟙 (Φ.obj g' Y Y')) (θ.iso r b b').hom) ≫
          (Φ.interchange g g' _ _ _ _).hom =
      BB.mulHom (g.trans g') le_rfl (Φ.interchange g g' X X' Y Y').hom
          ((SS.obj r).map (μ T (a, a') (b, b'))) ≫
        productPair Φ (g.trans g') le_rfl (𝟙 _) (θ.iso r (a ⊗ b) (a' ⊗ b')).hom ≫
          Φ.map (g.trans g') (S.rightExchange g g' X Y a b).hom
            (S'.rightExchange g g' X' Y' a' b').hom := by
  rw [← Category.assoc (BB.mulHom (g.trans g') le_rfl _ _), mulHom_productPair, Category.comp_id,
    ← productPair_id Φ g g' X X' Y Y']
  exact (θ.productLiesOver_rightExchange g g' (𝟙 _) (𝟙 _) a b a' b').eq

/-- The product of units commutes with the actions on the unit cell from the left. -/
theorem unitCell_left (p : Q) :
    (BB.mulRight le_rfl le_rfl (SS.ε p).inv (BB.unit p) ≫ (BB.lu le_rfl (BB.unit p)).hom) ≫
        (Φ.unitIso p).hom =
      BB.mulHom le_rfl le_rfl ((SS.obj p).map (ε T)) (Φ.unitIso p).hom ≫
        productPair Φ le_rfl le_rfl (θ.iso p (𝟙_ A) (𝟙_ A')).hom (𝟙 _) ≫
          Φ.map le_rfl
            (B.mulRight le_rfl le_rfl (S.ε p).inv (B.unit p) ≫ (B.lu le_rfl (B.unit p)).hom)
            (B'.mulRight le_rfl le_rfl (S'.ε p).inv (B'.unit p) ≫
              (B'.lu le_rfl (B'.unit p)).hom) := by
  rw [← Category.assoc (BB.mulHom le_rfl le_rfl _ _), mulHom_productPair, Category.comp_id]
  exact (((θ.productLiesOver_ε p).symm.mulRight (Φ.unitIso p).hom).comp
    (ProductLiesOver.leftUnitor (Φ.unitIso p).hom)).eq

/-- The product of units commutes with the actions on the unit cell from the right. -/
theorem unitCell_right (p : Q) :
    (BB.mulLeft le_rfl le_rfl (BB.unit p) (SS.ε p).inv ≫ (BB.ru le_rfl (BB.unit p)).hom) ≫
        (Φ.unitIso p).hom =
      BB.mulHom le_rfl le_rfl (Φ.unitIso p).hom ((SS.obj p).map (ε T)) ≫
        productPair Φ le_rfl le_rfl (𝟙 _) (θ.iso p (𝟙_ A) (𝟙_ A')).hom ≫
          Φ.map le_rfl
            (B.mulLeft le_rfl le_rfl (B.unit p) (S.ε p).inv ≫ (B.ru le_rfl (B.unit p)).hom)
            (B'.mulLeft le_rfl le_rfl (B'.unit p) (S'.ε p).inv ≫
              (B'.ru le_rfl (B'.unit p)).hom) := by
  rw [← Category.assoc (BB.mulHom le_rfl le_rfl _ _), mulHom_productPair, Category.comp_id]
  exact (((θ.productLiesOver_ε p).symm.mulLeft (Φ.unitIso p).hom).comp
    (ProductLiesOver.rightUnitor (Φ.unitIso p).hom)).eq

end CentralSystemProduct

end BraidedDualizability.BrTensModel

end
