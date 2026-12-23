import Canon.PrTensor.Presentation.Proofs.Model.Interchange

/-!
# Functors that separate transformations

A functor into a presentable linear category separates when transformations of cocontinuous
linear functors out of its target agree once they agree on its values. Bases separate, and so do
the pairs of a relative Deligne–Kelly product, which are no base since only balanced
transformations extend from them. Bifunctors and balanced transformations are detected on
separating functors.

## Main definitions and results

* `BraidedDualizability.BrTensModel.IsSeparating`: the property.
* `BraidedDualizability.BrTensModel.isSeparating_pairs`: pairs of a balanced product separate.
* `BraidedDualizability.BrTensModel.IsSeparating.bifunctor_ext`: detection for bifunctors.
* `BraidedDualizability.BrTensModel.IsSeparating.balanced_of_commutes`: detection of balancings.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Canon (Balancing BaseActions BalancedFunctor IsCocontinuousLinear IsCocontinuousBilinear
  restrictBoth)
open BraidedDualizability.TensModel (IsBase balancing)

namespace BraidedDualizability.BrTensModel

universe u v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type u) [Field k] {E : Type u₁} [Category.{v₁} E]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- Transformations of cocontinuous linear functors out of the target that agree on the values of
the functor are equal. -/
structure IsSeparating (b : E ⥤ P) : Prop where
  /-- Restriction along the functor is injective on transformations. -/
  injective : ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] (G G' : P ⥤ L),
    IsCocontinuousLinear k G → IsCocontinuousLinear k G' →
      Function.Injective fun η : G ⟶ G' ↦ Functor.whiskerLeft b η

variable {k}

/-- The pairs of a relative Deligne–Kelly product separate. -/
theorem isSeparating_pairs {A M N : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
    [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M] [Category.{u} N]
    [Preadditive N] [Linear k N] [MonoidalLeftAction A N] {B : BalancedFunctor k A M N P}
    (hB : B.IsBalancedDeligneKellyProduct) :
    IsSeparating k (Functor.uncurry.obj B.toFunctor) where
  injective _ _ _ _ _ _ _ hG hG' _ _ h :=
    hB.natTrans_ext hG hG' fun m n ↦ congr_app h (m, n)

namespace IsSeparating

variable {b : E ⥤ P}
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {G G' : P ⥤ L}

/-- Transformations that agree on the values are equal. -/
theorem natTrans_ext (hb : IsSeparating k b) (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') {η θ : G ⟶ G'}
    (h : ∀ x, η.app (b.obj x) = θ.app (b.obj x)) : η = θ :=
  hb.injective L G G' hG hG' (NatTrans.ext (funext h))

/-- Natural families that agree on the values are equal. -/
theorem app_eq (hb : IsSeparating k b) (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p q} (w : p ⟶ q), G.map w ≫ f q = f p ≫ G'.map w)
    (hg : ∀ {p q} (w : p ⟶ q), G.map w ≫ g q = g p ≫ G'.map w)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p :=
  congr_app (hb.natTrans_ext hG hG' (η := ⟨f, fun _ _ w ↦ hf w⟩) (θ := ⟨g, fun _ _ w ↦ hg w⟩) h) p

/-- Transformations of cocontinuous bifunctors that agree on pairs of values are equal. -/
theorem bifunctor_ext {V : Type u₂} [Category.{v₂} V] {Y : Type (u + 1)} [Category.{u} Y]
    [Preadditive Y] [Linear k Y] {p' : V ⥤ Y} (hb : IsSeparating k b) (hp' : IsSeparating k p')
    {T T' : P ⥤ Y ⥤ L} (hT : IsCocontinuousBilinear k T) (hT' : IsCocontinuousBilinear k T')
    {α α' : T ⟶ T'}
    (h : ∀ x y, (α.app (b.obj x)).app (p'.obj y) = (α'.app (b.obj x)).app (p'.obj y)) :
    α = α' := by
  refine NatTrans.ext (funext fun Z => NatTrans.ext (funext fun W => ?_))
  exact hb.app_eq (hT.cocontinuousLinear_right W) (hT'.cocontinuousLinear_right W)
    (fun Z => (α.app Z).app W) (fun Z => (α'.app Z).app W)
    (fun w => congr_app (α.naturality w) W) (fun w => congr_app (α'.naturality w) W)
    (fun x => congr_app (hp'.natTrans_ext (hT.cocontinuousLinear_left _)
      (hT'.cocontinuousLinear_left _) (h x)) W) Z

section Balanced

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction A U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction A V]
  {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X] [MonoidalRightAction Q X]
  {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction Q Y]
  {c₀ : A ⥤ Q} [c₀.Monoidal] {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions c₀ p p')
  (hb : IsSeparating k c₀) (hp : IsSeparating k p) (hp' : IsSeparating k p')
  (hX₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W))
include hb hp hp' hX₁ hX₂ hY₁ hY₂

/-- A transformation of cocontinuous balanced functors is balanced once it is so on separating
functors. -/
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
  refine hp.app_eq ((hX₁ (c₀.obj c)).comp (hG.cocontinuousLinear_right W))
    (hG'.cocontinuousLinear_right (c₀.obj c ⊙ₗ W))
    (fun Z => (G.balance Z (c₀.obj c) W).hom ≫ (α.app Z).app (c₀.obj c ⊙ₗ W))
    (fun Z => (α.app (Z ⊙ᵣ c₀.obj c)).app W ≫ (G'.balance Z (c₀.obj c) W).hom)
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
  refine hp'.app_eq (hG.cocontinuousLinear_left (p.obj x ⊙ᵣ c₀.obj c))
    ((hY₁ (c₀.obj c)).comp (hG'.cocontinuousLinear_left (p.obj x)))
    (fun W => (G.balance (p.obj x) (c₀.obj c) W).hom ≫ (α.app (p.obj x)).app (c₀.obj c ⊙ₗ W))
    (fun W => (α.app (p.obj x ⊙ᵣ c₀.obj c)).app W ≫ (G'.balance (p.obj x) (c₀.obj c) W).hom)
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
  change (G.balance (p.obj x) (c₀.obj c) (p'.obj y)).hom ≫
      (α.app (p.obj x)).app (c₀.obj c ⊙ₗ p'.obj y) =
    (α.app (p.obj x ⊙ᵣ c₀.obj c)).app (p'.obj y) ≫
      (G'.balance (p.obj x) (c₀.obj c) (p'.obj y)).hom
  rw [← cancel_mono ((G'.toFunctor.obj (p.obj x)).map (a.left c y).hom),
    ← cancel_epi ((G.toFunctor.map (a.right x c).inv).app (p'.obj y)), Category.assoc,
    Category.assoc]
  exact e

end Balanced

end IsSeparating

end BraidedDualizability.BrTensModel
