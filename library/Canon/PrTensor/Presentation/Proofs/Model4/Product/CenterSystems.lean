import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CentredProduct

/-!
# Products of the central systems of functors to Drinfeld centres

On a point, let a monoidal bilinear functor `F` multiply coded tensor categories and let `T`
multiply the categories that map to their Drinfeld centres. A natural comparison of the image of
`T (a, a')` with `F` of the images of `a` and `a'` that respects the constraints and carries the
half-braiding to the pair of half-braidings is a product of the central systems of the functors.

## Main definitions

* `BraidedDualizability.BrTensModel.centerSystemProduct`: that product of central systems.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P' PP : PrCode k}
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj] [MonoidalLinear k P.Obj]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory P'.Obj] [MonoidalPreadditive P'.Obj] [MonoidalLinear k P'.Obj]
  [∀ X : P'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory PP.Obj] [MonoidalPreadditive PP.Obj] [MonoidalLinear k PP.Obj]
  [∀ X : PP.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : PP.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (F : P.Obj × P'.Obj ⥤ PP.Obj) [F.Monoidal]
  (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
  {A A' AA : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  [Category.{u} A'] [MonoidalCategory A'] [Preadditive A'] [Linear k A']
  [Category.{u} AA] [MonoidalCategory AA] [Preadditive AA] [Linear k AA]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} {br' : ∀ a a' : A', a ⊗ a' ≅ a' ⊗ a}
  {br'' : ∀ a a' : AA, a ⊗ a' ≅ a' ⊗ a}
  {G : A ⥤ Center P.Obj} [G.Monoidal] {hG : IsCocontinuousLinear k (G ⋙ Center.forget P.Obj)}
  {hbr : ∀ a a' : A, μ G a a' ≫ G.map (br a a').hom =
    (β_ (G.obj a) (G.obj a')).hom ≫ μ G a' a}
  {G' : A' ⥤ Center P'.Obj} [G'.Monoidal]
  {hG' : IsCocontinuousLinear k (G' ⋙ Center.forget P'.Obj)}
  {hbr' : ∀ a a' : A', μ G' a a' ≫ G'.map (br' a a').hom =
    (β_ (G'.obj a) (G'.obj a')).hom ≫ μ G' a' a}
  {GG : AA ⥤ Center PP.Obj} [GG.Monoidal]
  {hGG : IsCocontinuousLinear k (GG ⋙ Center.forget PP.Obj)}
  {hbr'' : ∀ a a' : AA, μ GG a a' ≫ GG.map (br'' a a').hom =
    (β_ (GG.obj a) (GG.obj a')).hom ≫ μ GG a' a}
  {T : A × A' ⥤ AA} [T.Monoidal]

/-- A comparison of functors to centres along a product gives a product of their central
systems. -/
def centerSystemProduct
    (iso : ∀ (a : A) (a' : A'), (GG.obj (T.obj (a, a'))).1 ≅ F.obj ((G.obj a).1, (G'.obj a').1))
    (naturality : ∀ {a b : A} (f : a ⟶ b) {a' b' : A'} (f' : a' ⟶ b'),
      (GG.map (T.map (f ×ₘ f'))).f ≫ (iso b b').hom =
        (iso a a').hom ≫ F.map ((G.map f).f ×ₘ (G'.map f').f))
    (tensor : ∀ (a b : A) (a' b' : A'),
      ((iso a a').hom ⊗ₘ (iso b b').hom) ≫
          μ F ((G.obj a).1, (G'.obj a').1) ((G.obj b).1, (G'.obj b').1) ≫
            F.map ((μ G a b).f ×ₘ (μ G' a' b').f) =
        (μ GG (T.obj (a, a')) (T.obj (b, b'))).f ≫ (GG.map (μ T (a, a') (b, b'))).f ≫
          (iso (a ⊗ b) (a' ⊗ b')).hom)
    (unit : (ε GG).f ≫ (GG.map (ε T)).f ≫ (iso (𝟙_ A) (𝟙_ A')).hom =
      ε F ≫ F.map ((ε G).f ×ₘ (ε G').f))
    (crossing : ∀ (a : A) (a' : A') (X : P.Obj) (Y : P'.Obj),
      (iso a a').hom ▷ F.obj (X, Y) ≫ μ F ((G.obj a).1, (G'.obj a').1) (X, Y) ≫
          F.map (((G.obj a).2.β X).hom ×ₘ ((G'.obj a').2.β Y).hom) =
        ((GG.obj (T.obj (a, a'))).2.β (F.obj (X, Y))).hom ≫ F.obj (X, Y) ◁ (iso a a').hom ≫
          μ F (X, Y) ((G.obj a).1, (G'.obj a').1)) :
    CentralSystemProduct (Collage.pointProduct F hF) T (centralSystemOfCenter P G hG hbr)
      (centralSystemOfCenter P' G' hG' hbr') (centralSystemOfCenter PP GG hGG hbr'') where
  iso _ a a' := iso a a'
  naturality _ a b f a' b' f' := by
    change (GG.map (T.map (f ×ₘ f'))).f ≫ (iso b b').hom =
      (iso a a').hom ≫ bimap (Functor.curry.obj F) (G.map f).f (G'.map f').f
    erw [bimap_curry]
    exact naturality f f'
  iso_μ _ a b a' b' := by
    change ((iso a a').hom ▷ _ ≫ _ ◁ (iso b b').hom) ≫ μ F _ _ ≫
        bimap (Functor.curry.obj F) (μ G a b).f (μ G' a' b').f = _
    erw [bimap_curry, ← tensorHom_def]
    exact tensor a b a' b'
  iso_ε _ := by
    change (ε GG).f ≫ _ ≫ _ = ε F ≫ bimap (Functor.curry.obj F) (ε G).f (ε G').f
    erw [bimap_curry]
    exact unit
  iso_cross _ a a' (X : P.Obj) (Y : P'.Obj) := by
    change (iso a a').hom ▷ F.obj (X, Y) ≫ μ F _ (X, Y) ≫
      bimap (Functor.curry.obj F) ((G.obj a).2.β X).hom ((G'.obj a').2.β Y).hom = _
    erw [bimap_curry]
    exact crossing a a' X Y

end BraidedDualizability.BrTensModel

end
