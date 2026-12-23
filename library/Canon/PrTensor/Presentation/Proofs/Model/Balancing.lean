import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Balancing
import Canon.PrTensor.Presentation.Proofs.Model.Base

/-!
# Cocontinuous balanced functors and bases

A cocontinuous balanced functor restricts on bases to a balancing, and transformations of
cocontinuous balanced functors are balanced once they are so on bases.

* `BraidedDualizability.TensModel.balancing`: the balancing on bases of a balanced functor.
* `BraidedDualizability.TensModel.balanced_of_commutes`: balanced transformations are detected
  on bases.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Canon (Balancing BaseActions BalancedFunctor IsCocontinuousLinear IsCocontinuousBilinear
  restrictBoth)

namespace BraidedDualizability.TensModel

universe u v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type u} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type (u + 1)} [Category.{u} Q] [MonoidalCategory Q]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V]
  {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X] [MonoidalRightAction Q X]
  {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction Q Y]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {b : E ⥤ Q} [b.Monoidal] {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions b p p')

/-- The balancing on bases of a balanced functor. -/
def balancing (G : BalancedFunctor k Q X Y L) :
    Balancing E (restrictBoth G.toFunctor p p') where
  balance x c y := ((G.toFunctor.mapIso (a.right x c)).app (p'.obj y)).symm ≪≫
    G.balance (p.obj x) (b.obj c) (p'.obj y) ≪≫ (G.toFunctor.obj (p.obj x)).mapIso (a.left c y)
  naturality_left {x x'} f c y := by
    change (G.toFunctor.map (p.map (f ⊵ᵣ c))).app (p'.obj y) ≫
        (G.toFunctor.map (a.right x' c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x')).map (a.left c y).hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ (G.toFunctor.map (p.map f)).app _
    have e : p.map (f ⊵ᵣ c) ≫ (a.right x' c).inv = (a.right x c).inv ≫ p.map f ⊵ᵣ b.obj c := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← a.right_left, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% G.balance_naturality_left]
    simp only [Category.assoc, NatTrans.naturality]
  naturality_middle x {c c'} g y := by
    change (G.toFunctor.map (p.map (x ⊴ᵣ g))).app (p'.obj y) ≫
        (G.toFunctor.map (a.right x c').inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c' y).hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫
        (G.toFunctor.obj (p.obj x)).map (p'.map (g ⊵ₗ y))
    have e : p.map (x ⊴ᵣ g) ≫ (a.right x c').inv = (a.right x c).inv ≫ p.obj x ⊴ᵣ b.map g := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← a.right_right, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% G.balance_naturality_middle]
    simp only [Category.assoc, ← Functor.map_comp, a.left_left]
  naturality_right x c {y y'} h := by
    change (G.toFunctor.obj (p.obj (x ⊙ᵣ c))).map (p'.map h) ≫
        (G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y').hom =
      ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫
        (G.toFunctor.obj (p.obj x)).map (p'.map (c ⊴ₗ h))
    rw [NatTrans.naturality_assoc, reassoc_of% G.balance_naturality_right]
    simp only [Category.assoc, ← Functor.map_comp, a.left_right]
  pentagon x c c' y := by
    let T := G.toFunctor
    change ((T.map (a.right x (c ⊗ c')).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left (c ⊗ c') y).hom) ≫
        (T.obj (p.obj x)).map (p'.map (αₗ c c' y).hom) =
      (T.map (p.map (αᵣ x c c').hom)).app _ ≫
        ((T.map (a.right (x ⊙ᵣ c) c').inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj (x ⊙ᵣ c))).map (a.left c' y).hom) ≫
        (T.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left c (c' ⊙ₗ y)).hom
    rw [← cancel_epi ((T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.μ b c c' ≫
      (a.right x (c ⊗ c')).hom)).app (p'.obj y))]
    simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
    calc _ = (G.balance (p.obj x) (b.obj c ⊗ b.obj c') (p'.obj y)).hom ≫
          (T.obj (p.obj x)).map (Functor.LaxMonoidal.μ b c c' ⊵ₗ p'.obj y ≫
            (a.left (c ⊗ c') y).hom ≫ p'.map (αₗ c c' y).hom) := by
            rw [Iso.map_hom_inv_id_app_assoc, reassoc_of% G.balance_naturality_middle]
            simp only [Functor.map_comp]
            rfl
      _ = (T.map (αᵣ (p.obj x) (b.obj c) (b.obj c')).hom).app (p'.obj y) ≫
          (G.balance (p.obj x ⊙ᵣ b.obj c) (b.obj c') (p'.obj y)).hom ≫
            (T.obj (p.obj x ⊙ᵣ b.obj c)).map (a.left c' y).hom ≫
              (G.balance (p.obj x) (b.obj c) (p'.obj (c' ⊙ₗ y))).hom ≫
                (T.obj (p.obj x)).map (a.left c (c' ⊙ₗ y)).hom := by
            rw [a.left_assoc, Functor.map_comp, Functor.map_comp, reassoc_of% G.pentagon,
              reassoc_of% G.balance_naturality_right]
      _ = _ := by
            rw [← NatTrans.comp_app_assoc, ← T.map_comp, ← NatTrans.comp_app_assoc, ← T.map_comp,
              Category.assoc, a.right_assoc, T.map_comp, T.map_comp, NatTrans.comp_app,
              NatTrans.comp_app]
            simp only [Category.assoc, Iso.map_hom_inv_id_app_assoc]
            rw [reassoc_of% G.balance_naturality_left, ← NatTrans.naturality_assoc,
              Iso.map_hom_inv_id_app_assoc]
  triangle x y := by
    let T := G.toFunctor
    change ((T.map (a.right x (𝟙_ E)).inv).app _ ≫ (G.balance _ _ _).hom ≫
          (T.obj (p.obj x)).map (a.left (𝟙_ E) y).hom) ≫
        (T.obj (p.obj x)).map (p'.map (λₗ y).hom) = (T.map (p.map (ρᵣ x).hom)).app _
    rw [← cancel_epi ((T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.ε b ≫
      (a.right x (𝟙_ E)).hom)).app (p'.obj y))]
    simp only [Category.assoc, Functor.map_comp, NatTrans.comp_app]
    rw [Iso.map_hom_inv_id_app_assoc, reassoc_of% G.balance_naturality_middle,
      ← Functor.map_comp, ← Functor.map_comp, a.left_unit, G.triangle,
      ← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp, a.right_unit]

variable [Preadditive Q] [Linear k Q] [IsLocallyPresentable.{u} L]
  (hb : IsBase k b) (hp : IsBase k p) (hp' : IsBase k p')
  (hX₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W))
include hb hp hp' hX₁ hX₂ hY₁ hY₂

/-- A transformation of cocontinuous balanced functors is balanced once it is so on bases. -/
theorem balanced_of_commutes {G G' : BalancedFunctor k Q X Y L}
    (hG : IsCocontinuousBilinear k G.toFunctor) (hG' : IsCocontinuousBilinear k G'.toFunctor)
    (α : G.toFunctor ⟶ G'.toFunctor)
    (h : (balancing a G).Commutes (balancing a G')
      fun x y => (α.app (p.obj x)).app (p'.obj y)) (Z : X) (q : Q) (W : Y) :
    (G.balance Z q W).hom ≫ (α.app Z).app (q ⊙ₗ W) =
      (α.app (Z ⊙ᵣ q)).app W ≫ (G'.balance Z q W).hom := by
  refine hb.app_eq ((hX₂ Z).comp (hG.cocontinuousLinear_right W))
    ((hY₂ W).comp (hG'.cocontinuousLinear_left Z))
    (fun q => (G.balance Z q W).hom ≫ (α.app Z).app (q ⊙ₗ W))
    (fun q => (α.app (Z ⊙ᵣ q)).app W ≫ (G'.balance Z q W).hom)
    (fun f => ?_) (fun f => ?_) (fun c => ?_) q
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_middle, (α.app Z).naturality, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← NatTrans.comp_app_assoc, α.naturality, NatTrans.comp_app_assoc,
      G'.balance_naturality_middle, Category.assoc]
  refine hp.app_eq ((hX₁ (b.obj c)).comp (hG.cocontinuousLinear_right W))
    (hG'.cocontinuousLinear_right (b.obj c ⊙ₗ W))
    (fun Z => (G.balance Z (b.obj c) W).hom ≫ (α.app Z).app (b.obj c ⊙ₗ W))
    (fun Z => (α.app (Z ⊙ᵣ b.obj c)).app W ≫ (G'.balance Z (b.obj c) W).hom)
    (fun f => ?_) (fun f => ?_) (fun x => ?_) Z
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_left, ← NatTrans.comp_app, α.naturality,
      NatTrans.comp_app, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [← NatTrans.comp_app_assoc, α.naturality, NatTrans.comp_app_assoc,
      G'.balance_naturality_left, Category.assoc]
  refine hp'.app_eq (hG.cocontinuousLinear_left (p.obj x ⊙ᵣ b.obj c))
    ((hY₁ (b.obj c)).comp (hG'.cocontinuousLinear_left (p.obj x)))
    (fun W => (G.balance (p.obj x) (b.obj c) W).hom ≫ (α.app (p.obj x)).app (b.obj c ⊙ₗ W))
    (fun W => (α.app (p.obj x ⊙ᵣ b.obj c)).app W ≫ (G'.balance (p.obj x) (b.obj c) W).hom)
    (fun f => ?_) (fun f => ?_) (fun y => ?_) W
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [reassoc_of% G.balance_naturality_right, NatTrans.naturality, Category.assoc]
  · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
      MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
      MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
    rw [NatTrans.naturality_assoc, G'.balance_naturality_right, Category.assoc]
  have e := h x c y
  change ((G.toFunctor.map (a.right x c).inv).app _ ≫ (G.balance _ _ _).hom ≫
      (G.toFunctor.obj (p.obj x)).map (a.left c y).hom) ≫ _ =
    _ ≫ (G'.toFunctor.map (a.right x c).inv).app _ ≫ (G'.balance _ _ _).hom ≫
      (G'.toFunctor.obj (p.obj x)).map (a.left c y).hom at e
  simp only [Category.assoc] at e
  rw [NatTrans.naturality] at e
  rw [← NatTrans.comp_app_assoc, ← α.naturality, NatTrans.comp_app_assoc] at e
  change (G.balance (p.obj x) (b.obj c) (p'.obj y)).hom ≫
      (α.app (p.obj x)).app (b.obj c ⊙ₗ p'.obj y) =
    (α.app (p.obj x ⊙ᵣ b.obj c)).app (p'.obj y) ≫
      (G'.balance (p.obj x) (b.obj c) (p'.obj y)).hom
  rw [← cancel_mono ((G'.toFunctor.obj (p.obj x)).map (a.left c y).hom),
    ← cancel_epi ((G.toFunctor.map (a.right x c).inv).app (p'.obj y)), Category.assoc,
    Category.assoc]
  exact e

end BraidedDualizability.TensModel
