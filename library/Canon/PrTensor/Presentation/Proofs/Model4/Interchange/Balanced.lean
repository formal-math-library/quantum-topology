import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Separating
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension

/-!
# Balanced functors over a relative product

A balancing on pairs of a cocontinuous bifunctor, over pairs which span a relative Deligne–Kelly
product, comes from a balanced functor over that product as soon as each of its components
extends to the bifunctor and it commutes with the balancing of the product.

## Main results

* `BraidedDualizability.BrTensModel.exists_balancedFunctor_of_middle`: the extension.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Canon (Balancing BaseActions BalancedFunctor IsCocontinuousLinear IsCocontinuousBilinear
  restrictBoth)
open BraidedDualizability.TensModel (balancing)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

universe u v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type u} [Field k]

/-- A balancing moved along an isomorphism of bifunctors. -/
def transportBalancing {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
    {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction E U]
    {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction E V]
    {L : Type (u + 1)} [Category.{u} L] {F F' : U ⥤ V ⥤ L} (β : Balancing E F) (i : F' ≅ F) :
    Balancing E F' where
  balance x c y := (i.app (x ⊙ᵣ c)).app y ≪≫ β.balance x c y ≪≫ ((i.app x).app (c ⊙ₗ y)).symm
  naturality_left {x x'} f c y := by
    change (F'.map (f ⊵ᵣ c)).app y ≫ (i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫
        (i.inv.app x').app _ =
      ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _) ≫ (F'.map f).app _
    have e₁ := congr_app (i.hom.naturality (f ⊵ᵣ c)) y
    have e₂ := congr_app (i.inv.naturality f) (c ⊙ₗ y)
    simp only [NatTrans.comp_app] at e₁ e₂
    rw [reassoc_of% e₁, reassoc_of% β.naturality_left, e₂]
    simp only [Category.assoc]
  naturality_middle x {c c'} g y := by
    change (F'.map (x ⊴ᵣ g)).app y ≫ (i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫
        (i.inv.app x).app _ =
      ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _) ≫
        (F'.obj x).map (g ⊵ₗ y)
    have e₁ := congr_app (i.hom.naturality (x ⊴ᵣ g)) y
    simp only [NatTrans.comp_app] at e₁
    rw [reassoc_of% e₁, reassoc_of% β.naturality_middle]
    simp only [Category.assoc, NatTrans.naturality]
  naturality_right x c {y y'} h := by
    change (F'.obj (x ⊙ᵣ c)).map h ≫ (i.hom.app _).app y' ≫ (β.balance _ _ _).hom ≫
        (i.inv.app x).app _ =
      ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _) ≫
        (F'.obj x).map (c ⊴ₗ h)
    rw [NatTrans.naturality_assoc, reassoc_of% β.naturality_right]
    simp only [Category.assoc, NatTrans.naturality]
  pentagon x c c' y := by
    change ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _) ≫ _ =
      _ ≫ ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app _).app _) ≫
        (i.hom.app _).app _ ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _
    have e₁ := congr_app (i.hom.naturality (αᵣ x c c').hom) y
    simp only [NatTrans.comp_app] at e₁
    simp only [Category.assoc, Iso.inv_hom_id_app_app_assoc]
    rw [reassoc_of% e₁, ← reassoc_of% β.pentagon, NatTrans.naturality]
  triangle x y := by
    change ((i.hom.app _).app y ≫ (β.balance _ _ _).hom ≫ (i.inv.app x).app _) ≫ _ = _
    simp only [Category.assoc]
    rw [← NatTrans.naturality, reassoc_of% β.triangle]
    have e₁ := congr_app (i.hom.naturality (ρᵣ x : x ⊙ᵣ 𝟙_ E ≅ x).hom) y
    simp only [NatTrans.comp_app] at e₁
    rw [← reassoc_of% e₁, Iso.hom_inv_id_app_app]
    exact Category.comp_id _

variable {S S' G₀ Q X Y L : Type (u + 1)}
  [Category.{u} G₀] [MonoidalCategory G₀]
  [Category.{u} S] [Preadditive S] [Linear k S] [MonoidalRightAction G₀ S] [MonoidalCategory S]
  [Category.{u} S'] [Preadditive S'] [Linear k S'] [MonoidalLeftAction G₀ S'] [MonoidalCategory S']
  [Category.{u} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [Category.{u} X] [Preadditive X] [Linear k X] [MonoidalRightAction Q X]
  [Category.{u} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction Q Y]
  [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {U : Type u₂} [Category.{v₂} U] [MonoidalRightAction (S × S') U]
  {V : Type u₃} [Category.{v₃} V] [MonoidalLeftAction (S × S') V]
  {B : BalancedFunctor k G₀ S S' Q} [(Functor.uncurry.obj B.toFunctor).Monoidal]
  {p : U ⥤ X} {p' : V ⥤ Y} (a : BaseActions (Functor.uncurry.obj B.toFunctor) p p')

/-- The value on pairs of a balancing of the restriction of a bifunctor, between the two actions
of the middle category. -/
def middleComponent {T : X ⥤ Y ⥤ L} (β : Balancing (S × S') (restrictBoth T p p')) (x : U)
    (c : S × S') (y : V) :
    (T.obj (p.obj x ⊙ᵣ (B.toFunctor.obj c.1).obj c.2)).obj (p'.obj y) ≅
      (T.obj (p.obj x)).obj ((B.toFunctor.obj c.1).obj c.2 ⊙ₗ p'.obj y) :=
  (T.mapIso (a.right x c)).app _ ≪≫ β.balance x c y ≪≫
    (T.obj (p.obj x)).mapIso (a.left c y).symm

omit [Preadditive X] [Linear k X] [Preadditive Y] [Linear k Y] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L] in
/-- The components of a balancing on pairs are natural in the middle. -/
theorem middleComponent_naturality {T : X ⥤ Y ⥤ L}
    (β : Balancing (S × S') (restrictBoth T p p')) (x : U) {c c' : S × S'} (f : c ⟶ c') (y : V) :
    (T.map (p.obj x ⊴ᵣ (Functor.uncurry.obj B.toFunctor).map f)).app (p'.obj y) ≫
        (middleComponent a β x c' y).hom =
      (middleComponent a β x c y).hom ≫
        (T.obj (p.obj x)).map ((Functor.uncurry.obj B.toFunctor).map f ⊵ₗ p'.obj y) := by
  rw [← cancel_mono ((T.obj (p.obj x)).map (a.left c' y).hom)]
  change (_ ≫ (T.map _).app _ ≫ _ ≫ (T.obj _).map (a.left c' y).inv) ≫ _ =
    (((T.map _).app _ ≫ _ ≫ (T.obj _).map (a.left c y).inv) ≫ _) ≫ _
  simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]
  rw [← NatTrans.comp_app_assoc, ← T.map_comp]
  erw [a.right_right x f]
  rw [T.map_comp, NatTrans.comp_app_assoc]
  have e := β.naturality_middle x f y
  erw [e]
  erw [← Functor.map_comp, a.left_left f y, Functor.map_comp, ← Functor.map_comp_assoc]
  rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

variable (hB : B.IsBalancedDeligneKellyProduct) (hp : IsSeparating k p) (hp' : IsSeparating k p')
  (hX₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight X q))
  (hX₂ : ∀ Z : X, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z))
  (hY₁ : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y q))
  (hY₂ : ∀ W : Y, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W))
  (hQl : ∀ q : Q, IsCocontinuousLinear k (tensorLeft q))
  (hQr : ∀ q : Q, IsCocontinuousLinear k (tensorRight q))
include hB hp hp' hX₁ hX₂ hY₁ hY₂ hQl hQr

/-- A balancing on pairs, whose components extend to the bifunctor and which commutes with the
balancing of the middle product, comes from a balanced functor over the middle product. -/
theorem exists_balancedFunctor_of_middle {T : X ⥤ Y ⥤ L} (hT : IsCocontinuousBilinear k T)
    (β : Balancing (S × S') (restrictBoth T p p'))
    (hν : ∀ c : S × S', ∃ ν :
      MonoidalRightAction.actionRight X ((B.toFunctor.obj c.1).obj c.2) ⋙ T ≅
        T ⋙ (Functor.whiskeringLeft Y Y L).obj
          (MonoidalLeftAction.actionLeft Y ((B.toFunctor.obj c.1).obj c.2)),
      ∀ x y, (ν.hom.app (p.obj x)).app (p'.obj y) = (middleComponent a β x c y).hom)
    (hβ : ∀ (x : U) (s : S) (g : G₀) (s' : S') (y : V),
      (T.map (p.obj x ⊴ᵣ (B.balance s g s').hom)).app (p'.obj y) ≫
          (middleComponent a β x (s, g ⊙ₗ s') y).hom =
        (middleComponent a β x (s ⊙ᵣ g, s') y).hom ≫
          (T.obj (p.obj x)).map ((B.balance s g s').hom ⊵ₗ p'.obj y)) :
    ∃ G : BalancedFunctor k Q X Y L, IsCocontinuousBilinear k G.toFunctor ∧
      ∃ i : G.toFunctor ≅ T, (balancing a G).Commutes β
        fun x y ↦ (i.hom.app (p.obj x)).app (p'.obj y) := by
  choose ν hν using hν
  have hr := hT.cocontinuousLinear_right
  have hl := hT.cocontinuousLinear_left
  let b : S → S' → Q := fun s s' ↦ (B.toFunctor.obj s).obj s'
  have hP : ∀ q, IsCocontinuousBilinear k (MonoidalRightAction.actionRight X q ⋙ T) := fun q ↦
    ⟨fun Z ↦ hl _, fun W ↦ (hX₁ q).comp (hr W)⟩
  have hP' : ∀ q, IsCocontinuousBilinear k (T ⋙ (Functor.whiskeringLeft Y Y L).obj
      (MonoidalLeftAction.actionLeft Y q)) := fun q ↦
    ⟨fun Z ↦ (hY₁ q).comp (hl Z), fun W ↦ hr _⟩
  -- the components are natural in the middle and commute with its balancing
  have hnat : ∀ {c c' : S × S'} (f : c ⟶ c') Z W,
      (T.map (Z ⊴ᵣ (Functor.uncurry.obj B.toFunctor).map f)).app W ≫ ((ν c').hom.app Z).app W =
        ((ν c).hom.app Z).app W ≫
          (T.obj Z).map ((Functor.uncurry.obj B.toFunctor).map f ⊵ₗ W) := by
    intro c c' f Z W
    refine congr_app (congr_app (IsSeparating.bifunctor_ext hp hp' (hP (b c.1 c.2))
      (hP' (b c'.1 c'.2))
      (α := Functor.whiskerRight ((MonoidalRightAction.curriedAction Q X).map
        ((Functor.uncurry.obj B.toFunctor).map f)) T ≫ (ν c').hom)
      (α' := (ν c).hom ≫ Functor.whiskerLeft T ((Functor.whiskeringLeft Y Y L).map
        ((MonoidalLeftAction.curriedAction Q Y).map ((Functor.uncurry.obj B.toFunctor).map f))))
      fun x y ↦ ?_) Z) W
    change _ ≫ ((ν c').hom.app _).app _ = ((ν c).hom.app _).app _ ≫ _
    rw [hν, hν]
    exact middleComponent_naturality a β x f y
  have hbal : ∀ s g s' Z W,
      (T.map (Z ⊴ᵣ (B.balance s g s').hom)).app W ≫ ((ν (s, g ⊙ₗ s')).hom.app Z).app W =
        ((ν (s ⊙ᵣ g, s')).hom.app Z).app W ≫ (T.obj Z).map ((B.balance s g s').hom ⊵ₗ W) := by
    intro s g s' Z W
    refine congr_app (congr_app (IsSeparating.bifunctor_ext hp hp' (hP (b (s ⊙ᵣ g) s'))
      (hP' (b s (g ⊙ₗ s')))
      (α := Functor.whiskerRight ((MonoidalRightAction.curriedAction Q X).map
        (B.balance s g s').hom) T ≫ (ν (s, g ⊙ₗ s')).hom)
      (α' := (ν (s ⊙ᵣ g, s')).hom ≫ Functor.whiskerLeft T ((Functor.whiskeringLeft Y Y L).map
        ((MonoidalLeftAction.curriedAction Q Y).map (B.balance s g s').hom)))
      fun x y ↦ ?_) Z) W
    change _ ≫ ((ν (s, g ⊙ₗ s')).hom.app _).app _ = ((ν (s ⊙ᵣ g, s')).hom.app _).app _ ≫ _
    rw [hν, hν]
    exact hβ x s g s' y
  have hQ₁ : ∀ Z W, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q Z ⋙ T.flip.obj W) :=
    fun Z W ↦ (hX₂ Z).comp (hr W)
  have hQ₂ : ∀ Z W, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q W ⋙ T.obj Z) :=
    fun Z W ↦ (hY₂ W).comp (hl Z)
  choose m hm using fun Z W ↦ hB.exists_natIso (hQ₁ Z W) (hQ₂ Z W)
    (fun s s' ↦ ((ν (s, s')).hom.app Z).app W)
    (fun {s t} f s' ↦ by
      have e := hnat ((f, 𝟙 s') : (s, s') ⟶ (t, s')) Z W
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id] at e
      exact e)
    (fun s {s' t'} f ↦ by
      have e := hnat ((𝟙 s, f) : (s, s') ⟶ (s, t')) Z W
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at e
      exact e)
    (fun s g s' ↦ hbal s g s' Z W)
    (fun s s' ↦ inferInstance)
  let μ : ∀ Z q W, (T.obj (Z ⊙ᵣ q)).obj W ≅ (T.obj Z).obj (q ⊙ₗ W) := fun Z q W ↦ (m Z W).app q
  have hμ : ∀ Z s s' W, (μ Z (b s s') W).hom = ((ν (s, s')).hom.app Z).app W :=
    fun Z s s' W ↦ hm Z W s s'
  have n₂ : ∀ Z {q q' : Q} (f : q ⟶ q') W, (T.map (Z ⊴ᵣ f)).app W ≫ (μ Z q' W).hom =
      (μ Z q W).hom ≫ (T.obj Z).map (f ⊵ₗ W) := fun Z _ _ f W ↦ (m Z W).hom.naturality f
  have n₁ : ∀ {Z Z' : X} (f : Z ⟶ Z') q W, (T.map (f ⊵ᵣ q)).app W ≫ (μ Z' q W).hom =
      (μ Z q W).hom ≫ (T.map f).app (q ⊙ₗ W) := fun {Z Z'} f q W ↦
    congr_app (hB.natTrans_ext (hQ₁ Z W) (hQ₂ Z' W)
      (α := Functor.whiskerRight ((MonoidalRightAction.curriedAction Q X).flip.map f)
        (T.flip.obj W) ≫ (m Z' W).hom)
      (β := (m Z W).hom ≫ Functor.whiskerLeft (MonoidalLeftAction.actionRight Q W) (T.map f))
      fun s s' ↦ by
        change _ ≫ (μ Z' (b s s') W).hom = (μ Z (b s s') W).hom ≫ _
        rw [hμ, hμ]
        exact congr_app ((ν (s, s')).hom.naturality f) W) q
  have n₃ : ∀ Z q {W W' : Y} (f : W ⟶ W'), (T.obj (Z ⊙ᵣ q)).map f ≫ (μ Z q W').hom =
      (μ Z q W).hom ≫ (T.obj Z).map (q ⊴ₗ f) := fun Z q {W W'} f ↦
    congr_app (hB.natTrans_ext (hQ₁ Z W) (hQ₂ Z W')
      (α := Functor.whiskerLeft (MonoidalRightAction.actionLeft Q Z) (T.flip.map f) ≫ (m Z W').hom)
      (β := (m Z W).hom ≫ Functor.whiskerRight
        ((MonoidalLeftAction.curriedAction Q Y).flip.map f) (T.obj Z))
      fun s s' ↦ by
        change _ ≫ (μ Z (b s s') W').hom = (μ Z (b s s') W).hom ≫ _
        rw [hμ, hμ]
        exact ((ν (s, s')).hom.app Z).naturality f) q
  have key : ∀ x c y, (μ (p.obj x) ((Functor.uncurry.obj B.toFunctor).obj c) (p'.obj y)).hom ≫
      (T.obj (p.obj x)).map (a.left c y).hom =
        (T.map (a.right x c).hom).app _ ≫ (β.balance x c y).hom := fun x c y ↦ by
    erw [hμ, hν]
    change ((T.map (a.right x c).hom).app _ ≫ _ ≫ (T.obj _).map (a.left c y).inv) ≫ _ = _
    simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]
  have hbQ := isSeparating_pairs hB
  let G : BalancedFunctor k Q X Y L :=
    { toFunctor := T
      rightExactLinear_left := fun Z ↦ (hl Z).isRightExactLinear k
      rightExactLinear_right := fun W ↦ (hr W).isRightExactLinear k
      balance := μ
      balance_naturality_left := n₁
      balance_naturality_middle := fun Z _ _ f W ↦ n₂ Z f W
      balance_naturality_right := n₃
      pentagon := fun Z q q' W ↦ by
        refine hbQ.app_eq (((hQr q').comp (hX₂ Z)).comp (hr W))
          ((hY₂ (q' ⊙ₗ W)).comp (hl Z))
          (fun q ↦ (μ Z (q ⊗ q') W).hom ≫ (T.obj Z).map (αₗ q q' W).hom)
          (fun q ↦ (T.map (αᵣ Z q q').hom).app W ≫ (μ (Z ⊙ᵣ q) q' W).hom ≫
            (μ Z q (q' ⊙ₗ W)).hom)
          (fun f ↦ ?_) (fun f ↦ ?_) (fun c ↦ ?_) q
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₂, ← Functor.map_comp, MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp,
            MonoidalRightAction.actionHomRight_whiskerRight]
          simp [reassoc_of% n₁, n₂]
        let d : Q := (Functor.uncurry.obj B.toFunctor).obj c
        change (μ Z (d ⊗ q') W).hom ≫ _ = (T.map (αᵣ Z d q').hom).app W ≫ _
        refine hbQ.app_eq (((hQl d).comp (hX₂ Z)).comp (hr W))
          (((hY₂ W).comp (hY₁ d)).comp (hl Z))
          (fun q' ↦ (μ Z (d ⊗ q') W).hom ≫ (T.obj Z).map (αₗ _ q' W).hom)
          (fun q' ↦ (T.map (αᵣ Z d q').hom).app W ≫ (μ (Z ⊙ᵣ d) q' W).hom ≫
            (μ Z d (q' ⊙ₗ W)).hom)
          (fun f ↦ ?_) (fun f ↦ ?_) (fun c' ↦ ?_) q'
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₂, ← Functor.map_comp, MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp,
            MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, T.map_comp, NatTrans.comp_app_assoc,
            reassoc_of% n₂, n₃]
          simp
        let d' : Q := (Functor.uncurry.obj B.toFunctor).obj c'
        change (μ Z (d ⊗ d') W).hom ≫ _ = (T.map (αᵣ Z d d').hom).app W ≫ _
        refine hp.app_eq ((hX₁ (d ⊗ d')).comp (hr W))
          (hr (d ⊙ₗ d' ⊙ₗ W))
          (fun Z ↦ (μ Z (d ⊗ d') W).hom ≫ (T.obj Z).map (αₗ _ _ W).hom)
          (fun Z ↦ (T.map (αᵣ Z d d').hom).app W ≫
            (μ (Z ⊙ᵣ d) d' W).hom ≫ (μ Z d (d' ⊙ₗ W)).hom)
          (fun g ↦ ?_) (fun g ↦ ?_) (fun x ↦ ?_) Z
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₁]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app_assoc, ← T.map_comp]
          simp [reassoc_of% n₁, n₁]
        refine hp'.app_eq (hl (p.obj x ⊙ᵣ (d ⊗ d')))
          (((hY₁ d').comp (hY₁ d)).comp (hl (p.obj x)))
          (fun W ↦ (μ (p.obj x) (d ⊗ d') W).hom ≫ (T.obj _).map (αₗ _ _ W).hom)
          (fun W ↦ (T.map (αᵣ (p.obj x) d d').hom).app W ≫
            (μ (p.obj x ⊙ᵣ d) d' W).hom ≫
              (μ (p.obj x) d (d' ⊙ₗ W)).hom)
          (fun g ↦ ?_) (fun g ↦ ?_) (fun y ↦ ?_) W
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₃]
          simp [← Functor.map_comp]
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          simp [reassoc_of% n₃, n₃]
        change (μ (p.obj x) (d ⊗ d') (p'.obj y)).hom ≫
            (T.obj (p.obj x)).map (αₗ d d' (p'.obj y)).hom =
          (T.map (αᵣ (p.obj x) d d').hom).app (p'.obj y) ≫
            (μ (p.obj x ⊙ᵣ d) d' (p'.obj y)).hom ≫ (μ (p.obj x) d (d' ⊙ₗ p'.obj y)).hom
        rw [← cancel_mono ((T.obj (p.obj x)).map (d ⊴ₗ (a.left c' y).hom ≫
          (a.left c (c' ⊙ₗ y)).hom))]
        simp only [Category.assoc, Functor.map_comp]
        calc _ = (T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.μ (Functor.uncurry.obj B.toFunctor) c c')
              ).app _ ≫
              (μ (p.obj x) ((Functor.uncurry.obj B.toFunctor).obj (c ⊗ c')) (p'.obj y)).hom ≫
                (T.obj (p.obj x)).map (a.left (c ⊗ c') y).hom ≫
                  (T.obj (p.obj x)).map (p'.map (αₗ c c' y).hom) := by
                rw [reassoc_of% n₂]
                simp only [← Functor.map_comp, a.left_assoc]
                rfl
          _ = (T.map (αᵣ (p.obj x) d d').hom).app _ ≫
              (T.map ((a.right x c).hom ⊵ᵣ d')).app _ ≫
              (T.map (a.right (x ⊙ᵣ c) c').hom).app _ ≫
                (β.balance (x ⊙ᵣ c) c' y).hom ≫ (β.balance x c (c' ⊙ₗ y)).hom := by
                erw [reassoc_of% key]
                rw [show (T.obj (p.obj x)).map (p'.map (αₗ c c' y).hom) =
                  ((restrictBoth T p p').obj x).map (αₗ c c' y).hom from rfl, β.pentagon]
                simp only [← Category.assoc]
                congr 2
                change _ ≫ (T.map (p.map (αᵣ x c c').hom)).app _ = _
                simp only [Category.assoc]
                simp only [← NatTrans.comp_app, ← T.map_comp, a.right_assoc]
                rfl
          _ = _ := by
                rw [← reassoc_of% key, reassoc_of% n₁, ← NatTrans.naturality_assoc, ← key,
                  reassoc_of% n₃]
      triangle := fun Z W ↦ by
        refine hp.app_eq ((hX₁ (𝟙_ Q)).comp (hr W)) (hr W)
          (fun Z ↦ (μ Z (𝟙_ Q) W).hom ≫ (T.obj Z).map (λₗ W).hom)
          (fun Z ↦ (T.map (ρᵣ Z).hom).app W) (fun g ↦ ?_) (fun g ↦ ?_) (fun x ↦ ?_) Z
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [reassoc_of% n₁]
          simp
        · dsimp [MonoidalLeftAction.actionLeft, MonoidalLeftAction.actionRight,
            MonoidalRightAction.actionLeft, MonoidalRightAction.actionRight,
            MonoidalLeftAction.curriedAction, MonoidalRightAction.curriedAction]
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
            MonoidalRightAction.actionUnitIso_hom_naturality]
        refine hp'.app_eq (hl (p.obj x ⊙ᵣ 𝟙_ Q)) (hl (p.obj x))
          (fun W ↦ (μ (p.obj x) (𝟙_ Q) W).hom ≫ (T.obj _).map (λₗ W).hom)
          (fun W ↦ (T.map (ρᵣ (p.obj x)).hom).app W) (fun g ↦ ?_) (fun g ↦ ?_) (fun y ↦ ?_) W
        · rw [reassoc_of% n₃]
          simp [← Functor.map_comp]
        · simp
        calc _ = (T.map (p.obj x ⊴ᵣ Functor.LaxMonoidal.ε (Functor.uncurry.obj B.toFunctor))
              ).app _ ≫
              (μ (p.obj x) ((Functor.uncurry.obj B.toFunctor).obj (𝟙_ (S × S'))) (p'.obj y)).hom ≫
                (T.obj (p.obj x)).map (a.left (𝟙_ (S × S')) y).hom ≫
                  (T.obj (p.obj x)).map (p'.map (λₗ y).hom) := by
                rw [reassoc_of% n₂]
                simp only [← Functor.map_comp, a.left_unit]
          _ = _ := by
                erw [reassoc_of% key]
                rw [show (T.obj (p.obj x)).map (p'.map (λₗ y).hom) =
                  ((restrictBoth T p p').obj x).map (λₗ y).hom from rfl, β.triangle]
                change _ ≫ _ ≫ (T.map (p.map (ρᵣ x).hom)).app _ = _
                simp only [← NatTrans.comp_app, ← T.map_comp, a.right_unit] }
  refine ⟨G, ⟨hl, hr⟩, Iso.refl _, fun x c y ↦ ?_⟩
  change ((T.map (a.right x c).inv).app _ ≫ (μ _ _ _).hom ≫
    (T.obj (p.obj x)).map (a.left c y).hom) ≫ 𝟙 _ = 𝟙 _ ≫ (β.balance x c y).hom
  rw [Category.comp_id, Category.id_comp]
  erw [key]
  rw [← NatTrans.comp_app_assoc, ← T.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]

end BraidedDualizability.BrTensModel
