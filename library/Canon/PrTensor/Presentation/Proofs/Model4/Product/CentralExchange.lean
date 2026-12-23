import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentralSquare

/-!
# Interchanges of a product of central systems

The interchanges by which a central system acts on composites of cells, from the left and from the
right, lie over the pairs of those of the factors.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystemProduct.productLiesOver_leftExchange`,
  `BraidedDualizability.BrTensModel.CentralSystemProduct.productLiesOver_rightExchange`.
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
  (θ : CentralSystemProduct Φ T S S' SS) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The interchange of actions from the left lies over the pair of interchanges. -/
theorem productLiesOver_leftExchange (a b : A) (a' b' : A') {X : B.Cell p q g}
    {X' : B'.Cell p q g} {XX : BB.Cell p q g} {Y : B.Cell q r g'} {Y' : B'.Cell q r g'}
    {YY : BB.Cell q r g'} (c : XX ⟶ Φ.obj g X X') (d : YY ⟶ Φ.obj g' Y Y') :
    ProductLiesOver Φ
      (productPair Φ le_rfl (g.trans g')
        ((SS.obj p).map (Functor.LaxMonoidal.μ T (a, a') (b, b')) ≫
          (θ.iso p (a ⊗ b) (a' ⊗ b')).hom)
        (productPair Φ g g' c d))
      (productPair Φ g g' (productPair Φ le_rfl g (θ.iso p a a').hom c)
        (productPair Φ le_rfl g' (θ.iso q b b').hom d))
      (SS.leftExchange g g' (T.obj (a, a')) (T.obj (b, b')) XX YY).hom
      (S.leftExchange g g' a b X Y).hom (S'.leftExchange g g' a' b' X' Y').hom := by
  simp only [CentralSystem.leftExchange, middleIso, Iso.trans_hom, Iso.symm_hom,
    Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_id_left, Collage.mulHom_id_right]
  exact ((θ.productLiesOver_μ p a b a' b').symm.mulRight (productPair Φ g g' c d)).comp
    (ProductLiesOver.exchange (θ.iso p a a').hom (θ.iso p b b').hom c c (θ.iso q b b').hom d
      (θ.productLiesOver_cross g b b' c))

/-- The interchange of actions from the right lies over the pair of interchanges. -/
theorem productLiesOver_rightExchange {X : B.Cell p q g} {X' : B'.Cell p q g}
    {XX : BB.Cell p q g} {Y : B.Cell q r g'} {Y' : B'.Cell q r g'} {YY : BB.Cell q r g'}
    (c : XX ⟶ Φ.obj g X X') (d : YY ⟶ Φ.obj g' Y Y') (a b : A) (a' b' : A') :
    ProductLiesOver Φ
      (productPair Φ (g.trans g') le_rfl (productPair Φ g g' c d)
        ((SS.obj r).map (Functor.LaxMonoidal.μ T (a, a') (b, b')) ≫
          (θ.iso r (a ⊗ b) (a' ⊗ b')).hom))
      (productPair Φ g g' (productPair Φ g le_rfl c (θ.iso q a a').hom)
        (productPair Φ g' le_rfl d (θ.iso r b b').hom))
      (SS.rightExchange g g' XX YY (T.obj (a, a')) (T.obj (b, b'))).hom
      (S.rightExchange g g' X Y a b).hom (S'.rightExchange g g' X' Y' a' b').hom := by
  simp only [CentralSystem.rightExchange, middleIso, Iso.trans_hom, Iso.symm_hom,
    Collage.mulIso_hom, Iso.refl_hom, Collage.mulHom_id_left, Collage.mulHom_id_right]
  exact ((θ.productLiesOver_μ r a b a' b').symm.mulLeft (productPair Φ g g' c d)).comp
    (ProductLiesOver.exchange c d (θ.iso r a a').hom (θ.iso q a a').hom d (θ.iso r b b').hom
      (θ.productLiesOver_cross g' a a' d).symm)

end BraidedDualizability.BrTensModel.CentralSystemProduct

end
