import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Separating

/-!
# Balanced transformations out of two relative products

Two relative Deligne–Kelly products `X` of `M` and `M'` over `S` and `Y` of `N` and `N'` over
`T` are acted on by a category `E` which receives pairs compatibly. A family on
quadruples which commutes both with the balancings over `S` and `T` and with that over `E`
extends to a transformation of balanced functors on `X` and `Y`.

## Main results

* `BraidedDualizability.BrTensModel.exists_balancedTrans`: extension from quadruples.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Canon (Balancing BaseActions BalancedFunctor IsCocontinuousLinear IsCocontinuousBilinear
  restrictBoth)
open BraidedDualizability.TensModel (balancing quadFunctor quadBalancing quadTrans_ext
  exists_quadTrans)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

universe u v₁ u₁

variable {k : Type u} [Field k] {S T M M' N N' Q X Y L : Type (u + 1)}
  [Category.{u} S] [MonoidalCategory S] [Category.{u} T] [MonoidalCategory T]
  [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction S M]
  [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction T N]
  [Category.{u} M'] [Preadditive M'] [Linear k M'] [MonoidalLeftAction S M']
  [Category.{u} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction T N']
  [Category.{u} X] [Preadditive X] [Linear k X] [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [Category.{u} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [MonoidalRightAction Q X] [MonoidalLeftAction Q Y]
  [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {B : BalancedFunctor k S M M' X} {B' : BalancedFunctor k T N N' Y}
  (hB : B.IsBalancedDeligneKellyProduct) (hB' : B'.IsBalancedDeligneKellyProduct)
include hB hB'

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  [MonoidalRightAction E (M × M')] [MonoidalLeftAction E (N × N')]
  {b : E ⥤ Q} [b.Monoidal]
  (a : BaseActions b (Functor.uncurry.obj B.toFunctor) (Functor.uncurry.obj B'.toFunctor))
  (hb : IsSeparating k b)
  (hX₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W))
include a hb hX₁ hX₂ hY₁ hY₂

attribute [local instance] Canon.prodLeftAction Canon.prodRightAction

/-- A natural family on quadruples which commutes with the balancings over the middle categories
of the two products and with the balancing over the category of pairs extends to a transformation
of balanced functors. -/
theorem exists_balancedTrans {K K' : BalancedFunctor k Q X Y L}
    (hK : IsCocontinuousBilinear k K.toFunctor) (hK' : IsCocontinuousBilinear k K'.toFunctor)
    (t : restrictBoth K.toFunctor (Functor.uncurry.obj B.toFunctor)
        (Functor.uncurry.obj B'.toFunctor) ⟶
      restrictBoth K'.toFunctor (Functor.uncurry.obj B.toFunctor)
        (Functor.uncurry.obj B'.toFunctor))
    (ht : (balancing a K).Commutes (balancing a K') fun x y => (t.app x).app y)
    (ht' : (quadBalancing B B' K.toFunctor).Commutes (quadBalancing B B' K'.toFunctor)
      fun x y => (t.app ((x.1, y.1) : M × M')).app ((x.2, y.2) : N × N')) :
    ∃ θ : K ⟶ K', ∀ (x : M × M') (y : N × N'),
      (θ.toNatTrans.app ((B.toFunctor.obj x.1).obj x.2)).app ((B'.toFunctor.obj y.1).obj y.2) =
        (t.app x).app y := by
  let t' : quadFunctor B B' K.toFunctor ⟶ quadFunctor B B' K'.toFunctor :=
    { app := fun x =>
        { app := fun y => (t.app ((x.1, y.1) : M × M')).app ((x.2, y.2) : N × N')
          naturality := fun y y' g => ?_ }
      naturality := fun x x' f => NatTrans.ext (funext fun y => ?_) }
  · obtain ⟨σ, hσ⟩ := exists_quadTrans hB hB' hK.cocontinuousLinear_left
      hK.cocontinuousLinear_right hK'.cocontinuousLinear_left hK'.cocontinuousLinear_right t' ht'
    refine ⟨⟨σ, (hb.balanced_of_commutes a (isSeparating_pairs hB)
      (isSeparating_pairs hB') hX₁ hX₂ hY₁ hY₂ hK hK' σ ?_)⟩,
      fun x y => hσ (x.1, y.1) (x.2, y.2)⟩
    intro x c y
    exact (congrArg (((balancing a K).balance x c y).hom ≫ ·)
      (hσ (x.1, (c ⊙ₗ y).1) (x.2, (c ⊙ₗ y).2))).trans ((ht x c y).trans
        (congrArg (· ≫ ((balancing a K').balance x c y).hom)
          (hσ ((x ⊙ᵣ c).1, y.1) ((x ⊙ᵣ c).2, y.2)).symm))
  · have e := congr_app (t.naturality (X := (x.1, y.1)) (Y := (x.1, y'.1)) (𝟙 x.1, g.1))
      (x.2, y.2)
    have e' := (t.app ((x.1, y'.1) : M × M')).naturality
      ((𝟙 x.2, g.2) : (x.2, y.2) ⟶ (x.2, y'.2))
    dsimp at e e'
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e e'
    dsimp
    rw [Category.assoc, e', reassoc_of% e]
  · have e := congr_app (t.naturality (X := (x.1, y.1)) (Y := (x'.1, y.1)) (f.1, 𝟙 y.1))
      (x.2, y.2)
    have e' := (t.app ((x'.1, y.1) : M × M')).naturality
      ((f.2, 𝟙 y.2) : (x.2, y.2) ⟶ (x'.2, y.2))
    dsimp at e e'
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at e e'
    dsimp
    rw [Category.assoc, e', reassoc_of% e]

end BraidedDualizability.BrTensModel
