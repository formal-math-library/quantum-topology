/-
Left modules over a composite as bimodules, for a pairing by an equivalence.
-/
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.PairingInverse
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction

/-!
# Left modules over a composite restricted to bimodules

Let `C` be paired with `G` by an equivalence and let `K` be a composite of `G` and `D`. A left
module category over `K` becomes a centred bimodule from `D` to `C`, `D` acting through `K` and `C`
through `G` by the inverse of the pairing, and it is a restriction of the module category, when the
outer braided category is symmetric and its two central functors to `K` agree.

* `BraidedDualizability.AdjointOne.exists_restriction`: every left module has a restriction.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] monoidalOppositeRightAction monoidalOppositeLeftAction
  monoidalOppositePreadditive monoidalOppositeLinear pairingInvMonoidal

section Act

variable {W : Type*} [Category W] [MonoidalCategory W] {K : Type*} [Category K]
  [MonoidalCategory K] (P : W ⥤ K) [P.Monoidal] {M : Type*} [Category M] [MonoidalLeftAction K M]

omit [P.Monoidal] [MonoidalCategory W] in
/-- The action of a square of acting objects. -/
theorem act_map_square {X Y Y' Z : W} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (he : a ≫ b = c ≫ d) (x : M) :
    P.map a ⊵ₗ x ≫ P.map b ⊵ₗ x = P.map c ⊵ₗ x ≫ P.map d ⊵ₗ x := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    ← P.map_comp, ← P.map_comp, he]

/-- The action of comparisons at a tensor product. -/
theorem act_map_tensor {X X' p q a b : W} {τ : X ⟶ X'} {s : X' ⟶ p ⊗ q} {t : X ⟶ a ⊗ b}
    {τ₁ : a ⟶ p} {τ₂ : b ⟶ q} (he : τ ≫ s = t ≫ (τ₁ ⊗ₘ τ₂)) (x : M) :
    P.map τ ⊵ₗ x ≫ (P.map s ≫ δ P p q) ⊵ₗ x ≫ (αₗ _ _ x).hom =
      ((P.map t ≫ δ P a b) ⊵ₗ x ≫ (αₗ _ _ x).hom) ≫ P.obj a ⊴ₗ (P.map τ₂ ⊵ₗ x) ≫
        P.map τ₁ ⊵ₗ (P.obj q ⊙ₗ x) := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← P.map_comp_assoc, he, P.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural, tensorHom_def']
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The action of comparisons at the unit. -/
theorem act_map_unit {X X' : W} {τ : X ⟶ X'} {s : X' ⟶ 𝟙_ W} {t : X ⟶ 𝟙_ W}
    (he : τ ≫ s = t) (x : M) :
    (P.map t ≫ η P) ⊵ₗ x ≫ (λₗ x).hom =
      P.map τ ⊵ₗ x ≫ (P.map s ≫ η P) ⊵ₗ x ≫ (λₗ x).hom := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← P.map_comp_assoc, he]

omit [MonoidalCategory W] [P.Monoidal] in
/-- Two acting maps and one more are a single one. -/
theorem act_map_merge {X Y Z : W} {T : K} {o : M} (a : X ⟶ Y) (b : Y ⟶ Z) (c : P.obj Z ⟶ T)
    (x : M) (r : T ⊙ₗ x ⟶ o) :
    P.map a ⊵ₗ x ≫ (P.map b ≫ c) ⊵ₗ x ≫ r = (P.map (a ≫ b) ≫ c) ⊵ₗ x ≫ r := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, P.map_comp_assoc]

/-- Exchanges of acting objects are carried along comparisons. -/
theorem act_map_exchange {p q p' q' : W} {a : p ⟶ p'} {b : q ⟶ q'} {σ : p ⊗ q ⟶ q ⊗ p}
    {σ' : p' ⊗ q' ⟶ q' ⊗ p'} (he : (a ⊗ₘ b) ≫ σ' = σ ≫ (b ⊗ₘ a)) (x : M) :
    P.obj p ⊴ₗ (P.map b ⊵ₗ x) ≫ P.map a ⊵ₗ (P.obj q' ⊙ₗ x) ≫
        (αₗ _ _ x).inv ≫ conj P σ' ⊵ₗ x ≫ (αₗ _ _ x).hom =
      (αₗ _ _ x).inv ≫ conj P σ ⊵ₗ x ≫ (αₗ _ _ x).hom ≫
        P.obj q ⊴ₗ (P.map a ⊵ₗ x) ≫ P.map b ⊵ₗ (P.obj p' ⊙ₗ x) := by
  have e : (P.map a ⊗ₘ P.map b) ≫ conj P σ' = conj P σ ≫ (P.map b ⊗ₘ P.map a) := by
    simp only [conj, Category.assoc]
    rw [μ_natural_assoc, ← P.map_comp_assoc, he, P.map_comp_assoc,
      ← Functor.OplaxMonoidal.δ_natural]
  have e' := congrArg (fun t ↦ (αₗ _ _ x).inv ≫ t ⊵ₗ x ≫ (αₗ _ _ x).hom) e
  simp only [tensorHom_def', MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at e'
  exact e'

omit [MonoidalCategory K] in
/-- Exchanging with the unit, read through a monoidal functor. -/
theorem unit_exchange {V : Type*} [Category V] [MonoidalCategory V] (F : V ⥤ W) [F.Monoidal]
    {X : W} {Y : V} (f : X ⟶ F.obj Y) :
    (f ⊗ₘ ε F) ≫ μ F Y (𝟙_ V) ≫ F.map ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ δ F (𝟙_ V) Y =
      ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (ε F ⊗ₘ f) := by
  simp only [tensorHom_def', F.map_comp, Category.assoc]
  rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.right_unitality_assoc,
    rightUnitor_naturality_assoc, Functor.Monoidal.map_leftUnitor_inv]
  simp

end Act

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}
  (h : CentralAlgebra.MopPairing C G) [h.functor.IsEquivalence]
  (γ : CentralAlgebraComposition G D K)
  {N : PresentableLinearCategory.{w, v, u} k} [MonoidalLeftAction K.carrier N.carrier]

/-- Pairs in the opposite of `D` and in `C`, sent to the opposite of the composite. -/
abbrev backFunctor : D.carrierᴹᵒᵖ × C.carrier ⥤ K.carrierᴹᵒᵖ :=
  backProj (pairingInv h) γ.proj

/-- Every left module category over the composite has a restriction, when the outer category is
symmetric and its two images in the composite agree. -/
theorem exists_restriction (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (e : K.central.left ≅ K.central.right) [NatTrans.IsMonoidal e.hom]
    (hN : ∀ t : K.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N.carrier t))
    (hN' : ∀ n : N.carrier,
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight K.carrier n)) :
    ∃ J : CenteredBimodule D C, Nonempty (Restriction h γ J N.carrier) := by
  let u := (mopMopEquivalence D.carrier).inverse
  let _ := restrictRightAction (backFunctor h γ) N.carrier
  let _ := pairLeftAction (D := C.carrier) u N.carrier
  let _ := pairRightAction (C := D.carrierᴹᵒᵖ) (D := C.carrier) N.carrier
  have hl (n : N.carrier) : IsCocontinuousLinear k (u ⋙ unmopFunctor D.carrierᴹᵒᵖ ⋙
      inclLeft D.carrierᴹᵒᵖ C.carrier ⋙
        MonoidalRightAction.actionLeft (D.carrierᴹᵒᵖ × C.carrier) n) :=
    (γ.isCocontinuousLinear_inclRight.comp (hN' n)).of_iso
      (NatIso.ofComponents
        (fun d ↦ (MonoidalLeftAction.actionRight K.carrier n).mapIso
          (γ.proj.mapIso (Iso.prod (Functor.Monoidal.εIso (pairingInv h)) (Iso.refl d))))
        fun {d d'} f ↦ by
          change (γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ f) ⊵ₗ n) ≫
              γ.proj.map (ε (pairingInv h) ×ₘ 𝟙 d') ⊵ₗ n =
            γ.proj.map (ε (pairingInv h) ×ₘ 𝟙 d) ⊵ₗ n ≫
              γ.proj.map ((pairingInv h).map (𝟙 (𝟙_ C.carrierᴹᵒᵖ)) ×ₘ f) ⊵ₗ n
          rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
            ← γ.proj.map_comp, ← γ.proj.map_comp]
          congr 2
          ext <;> simp)
  have hr (n : N.carrier) : IsCocontinuousLinear k (inclRight D.carrierᴹᵒᵖ C.carrier ⋙
      MonoidalRightAction.actionLeft (D.carrierᴹᵒᵖ × C.carrier) n) :=
    (((isCocontinuousLinear_pairingInv h).comp γ.isCocontinuousLinear_inclLeft).comp (hN' n)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  have hM : ∀ p : D.carrierᴹᵒᵖ × C.carrier,
      IsRightExactLinear k (MonoidalRightAction.actionRight N.carrier p) :=
    fun p ↦ (hN (γ.proj.obj ((pairingInv h).obj (mop p.2), p.1.unmop))).isRightExactLinear
  have h₁ := fun n ↦ (hl n).isRightExactLinear
  have h₂ := fun n ↦ (hr n).isRightExactLinear
  let _ := pairBimodule (D := C.carrier) u k hM h₁ h₂
  have := γ.middle_isMonoidal
  have := γ.leftIso_isMonoidal
  have := γ.rightIso_isMonoidal
  let mid : (G.central.left ⋙ DrinfeldCenter.forget G.carrier) ⋙
      inclLeft G.carrier D.carrier ⋙ γ.proj ≅
        (D.central.right ⋙ DrinfeldCenter.forget D.carrier) ⋙
          inclRight G.carrier D.carrier ⋙ γ.proj :=
    γ.leftIso.symm ≪≫ Functor.isoWhiskerRight e (DrinfeldCenter.forget K.carrier) ≪≫ γ.rightIso
  have : NatTrans.IsMonoidal mid.hom := by
    dsimp only [mid, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have hsym : ∀ x y : B.carrier, (β_ x y).inv = (β_ y x).hom := fun x y ↦
    Iso.inv_ext (hB x y)
  have hFA : ∀ a b : A.carrier, ((D.central.left.obj b).2.β (D.central.left.obj a).1).hom ≫
      (μ D.central.left a b).f = (μ D.central.left b a).f ≫ (D.central.left.map (β_ b a).hom).f :=
    fun a b ↦ (congrArg Center.Hom.f
      (Functor.LaxBraided.braided (F := D.central.left) b a)).symm
  have hFB : ∀ a b : B.carrier, ((D.central.right.obj b).2.β (D.central.right.obj a).1).hom ≫
      (μ D.central.right a b).f =
        (μ D.central.right b a).f ≫ (D.central.right.map (β_ b a).hom).f :=
    fun a b ↦ (congrArg Center.Hom.f (hsym a b ▸ D.central.right_braided b a)).symm
  let J : CenteredBimodule D C :=
    { toPresentableLinearCategory := N
      leftAction := inferInstance
      rightAction := inferInstance
      bimodule := inferInstance
      preservesColimits_left := fun d ↦ (hN _).preservesColimits
      preservesColimits_left' := fun n ↦ (hl n).preservesColimits
      preservesColimits_right := fun c ↦ (hN _).preservesColimits
      preservesColimits_right' := fun n ↦ (hr n).preservesColimits
      centeredLeft := pairCentred u (backFunctor h γ) D.central.left C.central.left
        (D.central.left ⋙ DrinfeldCenter.mopFunctor) (doubleOppositeIso _)
        (backIso (pairingInv h) γ.proj γ.middle (pairingBackRight h)) hM h₁ h₂
        (doubleOppositeIso_crossing _) (doubleOppositeIso_tensor _)
        (backIso_crossing _ _ γ.middle_crossing (pairingBackRight_crossing h))
        (backIso_isMonoidal _ _ hFA (pairingBackRight_unit h) (pairingBackRight_tensor h))
      centeredRight := pairCentred u (backFunctor h γ) D.central.right C.central.right
        (D.central.right ⋙ DrinfeldCenter.mopFunctor) (doubleOppositeIso _)
        (backIso (pairingInv h) γ.proj mid (pairingBackLeft h)) hM h₁ h₂
        (doubleOppositeIso_crossing _) (doubleOppositeIso_tensor _)
        (backIso_crossing _ _ (outer_crossing γ e) (pairingBackLeft_crossing h))
        (backIso_isMonoidal _ _ hFB (pairingBackLeft_unit h) (pairingBackLeft_tensor h)) }
  let aG : MonoidalLeftAction G.carrier J.carrier := restrictLeftAction h.functor J.carrier
  let aG' : MonoidalLeftAction G.carrier N.carrier :=
    restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N.carrier
  let aD' : MonoidalLeftAction D.carrier N.carrier :=
    restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N.carrier
  let fst : @Functor.LeftLinear J.carrier N.carrier _ _ (𝟭 N.carrier) G.carrier _ _ aG aG' :=
    @leftLinearOfIso G.carrier J.carrier N.carrier _ _ _ _ aG aG' (𝟭 N.carrier)
      (fun g x ↦ (MonoidalLeftAction.actionRight K.carrier x).mapIso
        (γ.proj.mapIso (Iso.prod ((pairingUnit h).app g) (Iso.refl (𝟙_ D.carrier)))))
      (fun {g g'} f x ↦ by
        refine act_map_square γ.proj ?_ x
        exact Prod.ext ((pairingUnit h).hom.naturality f) rfl)
      (fun g {x x'} f ↦ MonoidalLeftAction.action_exchange (C := K.carrier) (D := N.carrier)
        (γ.proj.map ((pairingUnit h).hom.app g ×ₘ 𝟙 (𝟙_ D.carrier))) f)
      (fun g g' x ↦ by
        refine Eq.trans ?_ (act_map_tensor γ.proj (X' := ((pairingInv h).obj
            (h.functor.obj (g ⊗ g')), 𝟙_ D.carrier))
          (τ := (pairingUnit h).hom.app (g ⊗ g') ×ₘ 𝟙 (𝟙_ D.carrier))
          (t := δ (inclLeft G.carrier D.carrier) g g')
          (τ₁ := (pairingUnit h).hom.app g ×ₘ 𝟙 (𝟙_ D.carrier))
          (τ₂ := (pairingUnit h).hom.app g' ×ₘ 𝟙 (𝟙_ D.carrier))
          (s := ((pairingInv h).map (δ h.functor g g') ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
            (((pairBack (pairingInv h)).map (δ (inclRight D.carrierᴹᵒᵖ C.carrier) _ _)).unmop ≫
              (δ (pairBack (pairingInv h)) _ _).unmop)) ?_ x)
        · refine congrArg (_ ≫ ·) ?_
          refine Eq.trans ?_ (act_map_merge γ.proj _ _ _ x _)
          refine congrArg (_ ≫ ·) ?_
          exact act_map_merge γ.proj _ _ _ x _
        · rw [(incl_δ (C := D.carrierᴹᵒᵖ) (D := C.carrier) (𝟙_ _) (𝟙_ _) _ _).2,
            (incl_δ (C := G.carrier) (D := D.carrier) g g' (𝟙_ _) (𝟙_ _)).1]
          refine Prod.ext ?_ ?_
          · change (pairingUnit h).hom.app (g ⊗ g') ≫ (pairingInv h).map (δ h.functor g g') ≫
              (pairingInv h).map (𝟙 _) ≫ δ (pairingInv h) _ _ =
              𝟙 _ ≫ ((pairingUnit h).hom.app g ⊗ₘ (pairingUnit h).hom.app g')
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
            exact ((Category.id_comp _).trans (tensor_unit_app (pairingUnit h) g g')).symm
          · change 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (𝟙_ D.carrier)).inv ≫ 𝟙 _ =
              (λ_ (𝟙_ D.carrier)).inv ≫ (𝟙 (𝟙_ D.carrier) ⊗ₘ 𝟙 (𝟙_ D.carrier))
            simp [unitors_inv_equal])
      (fun x ↦ by
        refine Eq.trans (act_map_unit γ.proj (X' := ((pairingInv h).obj
            (h.functor.obj (𝟙_ G.carrier)), 𝟙_ D.carrier))
          (τ := (pairingUnit h).hom.app (𝟙_ G.carrier) ×ₘ 𝟙 (𝟙_ D.carrier))
          (t := η (inclLeft G.carrier D.carrier))
          (s := ((pairingInv h).map (η h.functor) ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
            (((pairBack (pairingInv h)).map (η (inclRight D.carrierᴹᵒᵖ C.carrier))).unmop ≫
              (η (pairBack (pairingInv h))).unmop)) ?_ x) ?_
        · rw [(incl_η (C := D.carrierᴹᵒᵖ) (D := C.carrier)).2,
            (incl_η (C := G.carrier) (D := D.carrier)).1]
          refine Prod.ext ?_ ?_
          · change (pairingUnit h).hom.app (𝟙_ G.carrier) ≫ (pairingInv h).map (η h.functor) ≫
              (pairingInv h).map (𝟙 (𝟙_ C.carrierᴹᵒᵖ)) ≫ η (pairingInv h) = 𝟙 (𝟙_ G.carrier)
            have e₁ := NatTrans.IsMonoidal.unit (τ := (pairingUnit h).hom)
            simp only [Functor.LaxMonoidal.id_ε, comp_ε, Category.id_comp] at e₁
            simp [e₁, ← Functor.map_comp_assoc]
          · change 𝟙 (𝟙_ D.carrier) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 (𝟙_ D.carrier)
            simp
        · refine congrArg (_ ≫ ·) ?_
          refine Eq.trans (act_map_merge γ.proj _ _ _ x _).symm ?_
          refine congrArg (_ ≫ ·) ?_
          exact (act_map_merge γ.proj _ _ _ x _).symm)
  let snd : @Functor.LeftLinear J.carrier N.carrier _ _ (𝟭 N.carrier) D.carrier _ _
      J.leftAction aD' :=
    @leftLinearOfIso D.carrier J.carrier N.carrier _ _ _ _ J.leftAction aD' (𝟭 N.carrier)
      (fun d x ↦ (MonoidalLeftAction.actionRight K.carrier x).mapIso
        (γ.proj.mapIso (Iso.prod (Functor.Monoidal.εIso (pairingInv h)) (Iso.refl d))))
      (fun {d d'} f x ↦ by
        refine act_map_square γ.proj (Prod.ext ?_ ?_) x
        · change 𝟙 (𝟙_ G.carrier) ≫ ε (pairingInv h) =
            ε (pairingInv h) ≫ (pairingInv h).map (𝟙 (𝟙_ C.carrierᴹᵒᵖ))
          simp
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun d {x x'} f ↦ MonoidalLeftAction.action_exchange (C := K.carrier) (D := N.carrier)
        (γ.proj.map (ε (pairingInv h) ×ₘ 𝟙 d)) f)
      (fun d d' x ↦ by
        refine Eq.trans ?_ (act_map_tensor γ.proj (X' := ((pairingInv h).obj
            (𝟙_ C.carrierᴹᵒᵖ), d ⊗ d'))
          (τ := ε (pairingInv h) ×ₘ 𝟙 (d ⊗ d'))
          (t := δ (inclRight G.carrier D.carrier) d d')
          (τ₁ := ε (pairingInv h) ×ₘ 𝟙 d) (τ₂ := ε (pairingInv h) ×ₘ 𝟙 d')
          (s := ((pairBack (pairingInv h)).map
              (δ (u ⋙ mopMap (inclLeft D.carrierᴹᵒᵖ C.carrier)) d d').unmop).unmop ≫
            (δ (pairBack (pairingInv h)) _ _).unmop) ?_ x)
        · refine congrArg (_ ≫ ·) ?_
          exact act_map_merge γ.proj _ _ _ x _
        · rw [comp_δ, show δ (mopMap (inclLeft D.carrierᴹᵒᵖ C.carrier)) (u.obj d) (u.obj d') =
              (δ (inclLeft D.carrierᴹᵒᵖ C.carrier) (u.obj d').unmop (u.obj d).unmop).mop from rfl,
            (incl_δ (C := D.carrierᴹᵒᵖ) (D := C.carrier) _ _ (𝟙_ _) (𝟙_ _)).1,
            (incl_δ (C := G.carrier) (D := D.carrier) (𝟙_ _) (𝟙_ _) d d').2]
          refine Prod.ext ?_ ?_
          · change ε (pairingInv h) ≫
              (pairingInv h).map (𝟙 (𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).inv).mop ≫
                δ (pairingInv h) (𝟙_ _) (𝟙_ _) =
              (λ_ (𝟙_ G.carrier)).inv ≫ (ε (pairingInv h) ⊗ₘ ε (pairingInv h))
            rw [Category.id_comp, show (λ_ (𝟙_ C.carrier)).inv.mop =
              (ρ_ (𝟙_ C.carrierᴹᵒᵖ)).inv from rfl, ← unitors_inv_equal]
            rw [Functor.Monoidal.map_leftUnitor_inv]
            simp [tensorHom_def']
          · change 𝟙 (d ⊗ d') ≫ (𝟙 (d ⊗ d') ≫ 𝟙 _) ≫ 𝟙 _ =
              𝟙 (d ⊗ d') ≫ (𝟙 d ⊗ₘ 𝟙 d')
            simp)
      (fun x ↦ by
        refine Eq.trans (act_map_unit γ.proj (X' := ((pairingInv h).obj
            (𝟙_ C.carrierᴹᵒᵖ), 𝟙_ D.carrier))
          (τ := ε (pairingInv h) ×ₘ 𝟙 (𝟙_ D.carrier))
          (t := η (inclRight G.carrier D.carrier))
          (s := ((pairBack (pairingInv h)).map
              (η (u ⋙ mopMap (inclLeft D.carrierᴹᵒᵖ C.carrier))).unmop).unmop ≫
            (η (pairBack (pairingInv h))).unmop) ?_ x) ?_
        · rw [comp_η, show η (mopMap (inclLeft D.carrierᴹᵒᵖ C.carrier)) =
              (η (inclLeft D.carrierᴹᵒᵖ C.carrier)).mop from rfl,
            (incl_η (C := D.carrierᴹᵒᵖ) (D := C.carrier)).1,
            (incl_η (C := G.carrier) (D := D.carrier)).2]
          refine Prod.ext ?_ ?_
          · change ε (pairingInv h) ≫
              (pairingInv h).map (𝟙 (𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier)).mop ≫ η (pairingInv h) =
                𝟙 (𝟙_ G.carrier)
            simp
          · change 𝟙 (𝟙_ D.carrier) ≫ (𝟙 (𝟙_ D.carrier) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ D.carrier)
            simp
        · refine congrArg (_ ≫ ·) ?_
          exact (act_map_merge γ.proj _ _ _ x _).symm)
  refine ⟨J, ⟨{
    functor := 𝟭 N.carrier
    cocontinuous := ⟨inferInstance, inferInstance, inferInstance⟩
    fstLinear := fst
    sndLinear := snd
    exchange := fun g d x ↦ ?_
    middle := fun a x ↦ ?_ }⟩⟩
  · let σ : ((mop d, 𝟙_ C.carrier) : D.carrierᴹᵒᵖ × C.carrier) ⊗
        (𝟙_ D.carrierᴹᵒᵖ, (h.functor.obj g).unmop) ≅
          (𝟙_ D.carrierᴹᵒᵖ, (h.functor.obj g).unmop) ⊗ (mop d, 𝟙_ C.carrier) :=
      (pairSwap (mop d) (h.functor.obj g).unmop).symm
    refine Eq.trans ?_ (act_map_exchange γ.proj (a := (pairingUnit h).hom.app g ×ₘ 𝟙 (𝟙_ D.carrier))
      (b := ε (pairingInv h) ×ₘ 𝟙 d) (σ := (pairSwap g d).inv)
      (σ' := backMap (pairingInv h) σ.hom) ?_ x)
    · refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (restrict_conj (backFunctor h γ) x σ.hom).trans
        (congrArg (fun t ↦ _ ≫ t ⊵ₗ x ≫ _) (conj_backProj_unmop _ _ σ.hom))
    · refine Prod.ext ?_ ?_
      · change ((pairingUnit h).hom.app g ⊗ₘ ε (pairingInv h)) ≫
          μ (pairingInv h) (h.functor.obj g) (𝟙_ _) ≫
            (pairingInv h).map ((ρ_ (h.functor.obj g)).hom ≫ (λ_ (h.functor.obj g)).inv) ≫
              δ (pairingInv h) (𝟙_ _) (h.functor.obj g) =
          ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (ε (pairingInv h) ⊗ₘ (pairingUnit h).hom.app g)
        exact unit_exchange (pairingInv h) _
      · change (𝟙 (𝟙_ D.carrier) ⊗ₘ 𝟙 d) ≫ ((λ_ d).hom ≫ (ρ_ d).inv) =
          ((λ_ d).hom ≫ (ρ_ d).inv) ≫ (𝟙 d ⊗ₘ 𝟙 (𝟙_ D.carrier))
        simp
  · refine Eq.trans ((MonoidalLeftAction.comp_actionHomLeft (γ.middle.hom.app a)
      (γ.proj.map (ε (pairingInv h) ×ₘ 𝟙 (D.leftFunctor.obj a))) x).symm.trans ?_)
      ((MonoidalLeftAction.comp_actionHomLeft
        (γ.proj.map ((pairingUnit h).hom.app (G.rightFunctor.obj a) ×ₘ 𝟙 (𝟙_ D.carrier)))
        (γ.proj.map ((pairingInv h).map (h.rightIso.hom.app a) ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
          ((γ.proj.map ((pairingBackRight h).inv.app a ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
            γ.middle.hom.app a) ≫
              γ.proj.map (ε (pairingInv h) ×ₘ 𝟙 (D.leftFunctor.obj a))) ≫
            γ.proj.map ((pairingInv h).map (𝟙 (𝟙_ C.carrierᴹᵒᵖ)) ×ₘ 𝟙 _)) x).trans ?_)
    · refine congrArg (· ⊵ₗ x) ?_
      have hψ : ((pairingUnit h).hom.app (G.rightFunctor.obj a) ≫
          (pairingInv h).map (h.rightIso.hom.app a)) ≫ (pairingBackRight h).inv.app a = 𝟙 _ :=
        (pairingBackRight h).hom_inv_id_app a
      have hP : γ.proj.map ((pairingUnit h).hom.app (G.rightFunctor.obj a) ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
          γ.proj.map ((pairingInv h).map (h.rightIso.hom.app a) ×ₘ 𝟙 (𝟙_ D.carrier)) ≫
            γ.proj.map ((pairingBackRight h).inv.app a ×ₘ 𝟙 (𝟙_ D.carrier)) = 𝟙 _ := by
        rw [← γ.proj.map_comp, ← γ.proj.map_comp, ← γ.proj.map_id]
        exact congrArg γ.proj.map (Prod.ext ((Category.assoc _ _ _).symm.trans hψ)
          ((Category.id_comp _).trans (Category.id_comp _)))
      have hI : γ.proj.map ((pairingInv h).map (𝟙 (𝟙_ C.carrierᴹᵒᵖ)) ×ₘ
          𝟙 (D.leftFunctor.obj a)) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id]
        exact γ.proj.map_id _
      have key : ∀ {X₀ X₁ X₂ X₃ X₄ : K.carrier} {p : X₀ ⟶ X₁} {q : X₁ ⟶ X₂} {r : X₂ ⟶ X₀}
          {m : X₀ ⟶ X₃} {t : X₃ ⟶ X₄} {i : X₄ ⟶ X₄}, p ≫ q ≫ r = 𝟙 X₀ → i = 𝟙 X₄ →
            m ≫ t = p ≫ q ≫ ((r ≫ m) ≫ t) ≫ i := by
        intro X₀ X₁ X₂ X₃ X₄ p q r m t i hp hi
        simp [hi, reassoc_of% hp]
      exact key hP hI
    · exact congrArg (_ ≫ ·) (MonoidalLeftAction.comp_actionHomLeft _ _ x)

end BraidedDualizability.AdjointOne

end
