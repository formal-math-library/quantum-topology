/-
Right modules over a composite as bimodules through a pairing.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Induced
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairCentering

/-!
# Right modules over a composite restricted to bimodules

Let `G` be paired with `C`, so that `G` acts from the left wherever `C` acts from the right, and
let `K` be a composite of `C` and `D`. A centred bimodule `J` from `G` to `D` is a restriction of a
right module category `N` over `K` when an equivalence from `J` to `N` is linear over `G` and over
`D`, acting on `N` through `K`, carries the commutation of the actions to the exchange of the
factors and the centred structure to the middle isomorphism. Every right module category over `K`
has a restriction when the outer braided category is symmetric and its two central functors to `K`
agree.

* `BraidedDualizability.AdjointOne.RightRestriction`: the equivalence and its comparisons.
* `BraidedDualizability.AdjointOne.exists_rightRestriction`: every module has a restriction.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G D : CentralAlgebra B A} {K : CentralAlgebra A A}

/-- A centred bimodule from `G` to `D` as a restriction of a right module category over a composite
of `C` and `D`, for a pairing of `C` with `G`. -/
structure RightRestriction (h : CentralAlgebra.MopPairing C G)
    (γ : CentralAlgebraComposition C D K) (J : CenteredBimodule G D)
    (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalRightAction K.carrier N] where
  /-- The underlying equivalence. -/
  functor : J.carrier ⥤ N
  [isEquivalence : functor.IsEquivalence]
  cocontinuous : IsCocontinuousLinear k functor
  /-- It commutes with `G`, acting on the module through the pairing. -/
  fstLinear :
    letI := restrictRightAction γ.proj N
    letI := pairLeftAction (D := D.carrier) h.functor N
    functor.LeftLinear G.carrier
  /-- It commutes with `D`. -/
  sndLinear :
    letI := restrictRightAction γ.proj N
    letI := pairRightAction (C := C.carrier) (D := D.carrier) N
    functor.RightLinear D.carrier
  /-- The two factors are exchanged as the actions on the bimodule commute. -/
  exchange (g : G.carrier) (x : J.carrier) (d : D.carrier) :
    letI := restrictRightAction γ.proj N
    letI := pairLeftAction (D := D.carrier) h.functor N
    letI := pairRightAction (C := C.carrier) (D := D.carrier) N
    letI := fstLinear
    letI := sndLinear
    μₗ functor g x ⊵ᵣ d ≫ μᵣ functor (g ⊙ₗ x) d ≫
        functor.map (BimoduleCategory.middle k g x d).hom =
      (pairMiddle h.functor g (functor.obj x) d).hom ≫ g ⊴ₗ μᵣ functor x d ≫
        μₗ functor g (x ⊙ᵣ d)
  /-- The middle isomorphism is read as the centred structure. -/
  middle (b : B.carrier) (x : J.carrier) :
    letI := restrictRightAction γ.proj N
    letI := pairLeftAction (D := D.carrier) h.functor N
    letI := pairRightAction (C := C.carrier) (D := D.carrier) N
    letI := fstLinear
    letI := sndLinear
    μₗ functor (G.leftFunctor.obj b) x ≫ functor.map (J.centeredLeft.iso b x).hom =
      MonoidalRightAction.actionHomRight (C := K.carrier) (functor.obj x)
          (γ.proj.map ((inclLeft C.carrier D.carrier).map (h.leftIso.hom.app b).unmop) ≫
            γ.middle.hom.app b) ≫
        μᵣ functor x (D.leftFunctor.obj b)

instance RightRestriction.instIsEquivalence {h : CentralAlgebra.MopPairing C G}
    {γ : CentralAlgebraComposition C D K} {J : CenteredBimodule G D} {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalRightAction K.carrier N]
    (r : RightRestriction h γ J N) : r.functor.IsEquivalence :=
  r.isEquivalence

section Existence

variable (h : CentralAlgebra.MopPairing C G) (γ : CentralAlgebraComposition C D K)

/-- The crossing of a comparison to the centre of the opposite, read in the category itself. -/
theorem crossing_unmop {b : DrinfeldCenter C.carrier} {X g : G.carrier}
    (β : X ⊗ g ≅ g ⊗ X) (θ : h.functor.obj X ⟶ mop b.1)
    (hb : h.functor.map β.hom ≫ δ h.functor g X ≫ h.functor.obj g ◁ θ =
      δ h.functor X g ≫ θ ▷ h.functor.obj g ≫
        ((DrinfeldCenter.mopFunctor.obj b).2.β (h.functor.obj g)).hom) :
    (μ h.functor X g).unmop ≫ (h.functor.map β.hom).unmop ≫ (δ h.functor g X).unmop ≫
      θ.unmop ▷ (h.functor.obj g).unmop ≫ (b.2.β (h.functor.obj g).unmop).hom =
        (h.functor.obj g).unmop ◁ θ.unmop := by
  have e : (h.functor.map β.hom).unmop ≫ (δ h.functor g X).unmop ≫
      θ.unmop ▷ (h.functor.obj g).unmop =
    (δ h.functor X g).unmop ≫ (h.functor.obj g).unmop ◁ θ.unmop ≫
      (b.2.β (h.functor.obj g).unmop).inv := congrArg Quiver.Hom.unmop hb
  rw [reassoc_of% e, Iso.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congrArg Quiver.Hom.unmop
    (Functor.Monoidal.μ_δ h.functor X g))).trans (Category.id_comp _))

/-- The pairing on the images of `B`, read in `C`. -/
def pairingLeft :
    (G.central.left ⋙ DrinfeldCenter.forget G.carrier) ⋙ h.functor ⋙ unmopFunctor C.carrier ≅
      C.central.right ⋙ DrinfeldCenter.forget C.carrier :=
  NatIso.ofComponents (fun b ↦ (h.leftIso.app b).unmop) fun f ↦
    congrArg Quiver.Hom.unmop (h.leftIso.hom.naturality f)

/-- The pairing on the images of `A`, read in `C`. -/
def pairingRight :
    (G.central.right ⋙ DrinfeldCenter.forget G.carrier) ⋙ h.functor ⋙ unmopFunctor C.carrier ≅
      C.central.left ⋙ DrinfeldCenter.forget C.carrier :=
  NatIso.ofComponents (fun a ↦ (h.rightIso.app a).unmop) fun f ↦
    congrArg Quiver.Hom.unmop (h.rightIso.hom.naturality f)

/-- Monoidality of a comparison to a monoidal functor, read on the inverse comparisons. -/
theorem isMonoidal_δ {X Y : Type*} [Category X] [Category Y] [MonoidalCategory X]
    [MonoidalCategory Y] {F F' : X ⥤ Y} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F')
    [NatTrans.IsMonoidal τ] (a b : X) :
    δ F a b ≫ (τ.app a ⊗ₘ τ.app b) = τ.app (a ⊗ b) ≫ δ F' a b := by
  rw [← cancel_mono (μ F' a b), Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, ← NatTrans.IsMonoidal.tensor a b, Functor.Monoidal.δ_μ_assoc]

/-- A last map cancelled by its inverse. -/
theorem cancel_crossing {Z : Type*} [Category Z] {A₀ A₁ A₂ A₃ T R : Z} (a : A₀ ⟶ A₁)
    (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃) (t : A₀ ⟶ T) (d : T ⟶ R) (x : R ⟶ A₃) (y : A₃ ⟶ R)
    (e : (a ≫ b) ≫ c = t ≫ d ≫ x) (hxy : x ≫ y = 𝟙 R) :
    a ≫ b ≫ c ≫ y = t ≫ d := by
  simp only [Category.assoc] at e
  rw [reassoc_of% e, hxy, Category.comp_id]

/-- The inverse comparisons of the two passages to the centre of the opposite. -/
theorem mopFunctor_δ {Z : Type u} [Category.{v} Z] [MonoidalCategory Z] (X Y : DrinfeldCenter Z) :
    Quiver.Hom.unmop (Center.Hom.f (δ (DrinfeldCenter.mopFunctor (C := Z)) X Y)) =
        (Y.2.β X.1).inv ∧
      Quiver.Hom.unmop (Center.Hom.f (δ (DrinfeldCenter.mopFunctorInv (C := Z)) X Y)) =
        (X.2.β Y.1).hom := by
  refine ⟨(Iso.comp_hom_eq_id _).1 ?_, (Iso.comp_inv_eq_id _).1 ?_⟩
  · exact congrArg (fun e ↦ (Center.Hom.f e).unmop)
      (Functor.Monoidal.δ_μ (DrinfeldCenter.mopFunctor (C := Z)) X Y)
  · rw [← DrinfeldCenter.mopμInvIso_hom]
    exact congrArg (fun e ↦ (Center.Hom.f e).unmop)
      (DrinfeldCenter.mopμInvIso X Y).inv_hom_id

/-- The pairing on the images of `B` is monoidal, reversing by the half-braiding. -/
theorem pairingLeft_tensor (a b : B.carrier) :
    (h.functor.map (δ G.central.left a b).f).unmop ≫
      (δ h.functor (G.central.left.obj a).1 (G.central.left.obj b).1).unmop ≫
        ((pairingLeft h).hom.app b ⊗ₘ (pairingLeft h).hom.app a) ≫
          ((C.central.right.obj b).2.β (C.central.right.obj a).1).hom =
      (pairingLeft h).hom.app (a ⊗ b) ≫ (δ C.central.right a b).f := by
  have e := congrArg Quiver.Hom.unmop (isMonoidal_δ h.leftIso.hom a b)
  have eL : (δ (G.leftFunctor ⋙ h.functor) a b).unmop =
      (h.functor.map (δ G.central.left a b).f).unmop ≫
        (δ h.functor (G.central.left.obj a).1 (G.central.left.obj b).1).unmop := by
    rw [comp_δ, unmop_comp]
    exact congrArg (fun e ↦ (h.functor.map e).unmop ≫ _) (Category.comp_id _)
  have eR : (δ ((C.central.right ⋙ DrinfeldCenter.mopFunctor) ⋙
      DrinfeldCenter.forget C.carrierᴹᵒᵖ) a b).unmop =
        (δ C.central.right a b).f ≫
          ((C.central.right.obj b).2.β (C.central.right.obj a).1).inv :=
    (Category.comp_id _).trans (congrArg (_ ≫ ·) (mopFunctor_δ _ _).1)
  rw [unmop_comp, unmop_comp, eL, eR] at e
  exact cancel_crossing (Z := C.carrier) _ _ _ _ _ _ _ e (Iso.inv_hom_id _)

/-- The two images of a symmetric category cross each other trivially. -/
theorem left_double_braiding (hA : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (a b : A.carrier) :
    ((C.central.left.obj a).2.β (C.central.left.obj b).1).hom ≫
      ((C.central.left.obj b).2.β (C.central.left.obj a).1).hom = 𝟙 _ := by
  let L := C.central.left
  have e : (β_ (L.obj a) (L.obj b)).hom ≫ (β_ (L.obj b) (L.obj a)).hom = 𝟙 _ := by
    rw [← cancel_mono (μ L a b), Category.assoc,
      ← Functor.LaxBraided.braided (F := L) b a,
      ← reassoc_of% Functor.LaxBraided.braided (F := L) a b,
      ← L.map_comp, hA, L.map_id, Category.comp_id, Category.id_comp]
  exact congrArg Center.Hom.f e

/-- The pairing on the images of a symmetric category is monoidal, reversing by the
half-braiding. -/
theorem pairingRight_tensor (hA : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (a b : A.carrier) :
    (h.functor.map (δ G.central.right a b).f).unmop ≫
      (δ h.functor (G.central.right.obj a).1 (G.central.right.obj b).1).unmop ≫
        ((pairingRight h).hom.app b ⊗ₘ (pairingRight h).hom.app a) ≫
          ((C.central.left.obj b).2.β (C.central.left.obj a).1).hom =
      (pairingRight h).hom.app (a ⊗ b) ≫ (δ C.central.left a b).f := by
  have e := congrArg Quiver.Hom.unmop (isMonoidal_δ h.rightIso.hom a b)
  have eL : (δ (G.rightFunctor ⋙ h.functor) a b).unmop =
      (h.functor.map (δ G.central.right a b).f).unmop ≫
        (δ h.functor (G.central.right.obj a).1 (G.central.right.obj b).1).unmop := by
    rw [comp_δ, unmop_comp]
    exact congrArg (fun e ↦ (h.functor.map e).unmop ≫ _) (Category.comp_id _)
  have eR : (δ ((C.central.left ⋙ DrinfeldCenter.mopFunctorInv) ⋙
      DrinfeldCenter.forget C.carrierᴹᵒᵖ) a b).unmop =
        (δ C.central.left a b).f ≫
          ((C.central.left.obj a).2.β (C.central.left.obj b).1).hom := by
    exact (Category.comp_id _).trans (congrArg (_ ≫ ·) (mopFunctor_δ _ _).2)
  rw [unmop_comp, unmop_comp, eL, eR] at e
  exact cancel_crossing (Z := C.carrier) _ _ _ _ _ _ _ e (left_double_braiding hA a b)

/-- Crossings are carried along comparisons of crossing objects. -/
theorem transport_crossing {Z : Type*} [Category Z] [MonoidalCategory Z] {L R P Q X : Z}
    (l : L ≅ P) {ε : L ⟶ R} {ρ : R ⟶ Q} (β : L ⊗ X ⟶ X ⊗ L) (β' : R ⊗ X ⟶ X ⊗ R)
    (c : P ⊗ X ⟶ X ⊗ P) (c' : Q ⊗ X ⟶ X ⊗ Q) (h₁ : β ≫ X ◁ l.hom = l.hom ▷ X ≫ c)
    (h₂ : β' ≫ X ◁ ρ = ρ ▷ X ≫ c') (h₃ : ε ▷ X ≫ β' = β ≫ X ◁ ε) :
    c ≫ X ◁ (l.inv ≫ ε ≫ ρ) = (l.inv ≫ ε ≫ ρ) ▷ X ≫ c' := by
  rw [← cancel_epi (l.hom ▷ X), ← reassoc_of% h₁]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h₂, reassoc_of% h₃, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]

/-- The two images of the symmetric category agree in the composite, crossing pairs by the
half-braidings. -/
theorem outer_crossing (e : K.central.left ≅ K.central.right) (a : A.carrier)
    (p : C.carrier × D.carrier) :
    letI φ := γ.leftIso.inv.app a ≫ (e.hom.app a).f ≫ γ.rightIso.hom.app a
    pairCrossing γ.proj (C.central.left.obj a) (𝟙_ _) p ≫ γ.proj.obj p ◁ φ =
      φ ▷ γ.proj.obj p ≫ pairCrossing γ.proj (𝟙_ _) (D.central.right.obj a) p := by
  exact transport_crossing (γ.leftIso.app a) _ _ _ _ (γ.leftIso_crossing a p)
    (γ.rightIso_crossing a p) ((e.hom.app a).comm (γ.proj.obj p))

variable {N : PresentableLinearCategory.{w, v, u} k} [MonoidalRightAction K.carrier N.carrier]

/-- Every right module category over the composite has a restriction, when the outer category is
symmetric and its two images in the composite agree. -/
theorem exists_rightRestriction (hA : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (e : K.central.left ≅ K.central.right) [NatTrans.IsMonoidal e.hom]
    (hN : ∀ t : K.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight N.carrier t))
    (hN' : ∀ n : N.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft K.carrier n)) :
    ∃ J : CenteredBimodule G D, Nonempty (RightRestriction h γ J N.carrier) := by
  let _ := restrictRightAction γ.proj N.carrier
  let _ := pairLeftAction (D := D.carrier) h.functor N.carrier
  let _ := pairRightAction (C := C.carrier) (D := D.carrier) N.carrier
  have hl (n : N.carrier) := (h.cocontinuous.comp γ.isCocontinuousLinear_inclLeft).comp (hN' n)
  have hr (n : N.carrier) := γ.isCocontinuousLinear_inclRight.comp (hN' n)
  have hM : ∀ w : C.carrier × D.carrier,
      IsRightExactLinear k (MonoidalRightAction.actionRight N.carrier w) :=
    fun w ↦ (hN (γ.proj.obj w)).isRightExactLinear
  have h₁ : ∀ n : N.carrier, IsRightExactLinear k (h.functor ⋙ unmopFunctor C.carrier ⋙
      inclLeft C.carrier D.carrier ⋙ MonoidalRightAction.actionLeft (C.carrier × D.carrier) n) :=
    fun n ↦ (hl n).isRightExactLinear
  have h₂ : ∀ n : N.carrier, IsRightExactLinear k
      (inclRight C.carrier D.carrier ⋙
        MonoidalRightAction.actionLeft (C.carrier × D.carrier) n) :=
    fun n ↦ (hr n).isRightExactLinear
  let _ := pairBimodule h.functor k hM h₁ h₂
  have := γ.leftIso_isMonoidal
  have := γ.rightIso_isMonoidal
  let φ : (C.central.left ⋙ DrinfeldCenter.forget C.carrier) ⋙
      inclLeft C.carrier D.carrier ⋙ γ.proj ≅
        (D.central.right ⋙ DrinfeldCenter.forget D.carrier) ⋙
          inclRight C.carrier D.carrier ⋙ γ.proj :=
    γ.leftIso.symm ≪≫ Functor.isoWhiskerRight e (DrinfeldCenter.forget K.carrier) ≪≫ γ.rightIso
  let J : CenteredBimodule G D :=
    { toPresentableLinearCategory := N
      leftAction := inferInstance
      rightAction := inferInstance
      bimodule := inferInstance
      preservesColimits_left := fun g ↦ (hN _).preservesColimits
      preservesColimits_left' := fun n ↦ (hl n).preservesColimits
      preservesColimits_right := fun d ↦ (hN _).preservesColimits
      preservesColimits_right' := fun n ↦ (hr n).preservesColimits
      centeredLeft := pairCentred h.functor γ.proj _ _ C.central.right (pairingLeft h) γ.middle
        hM h₁ h₂ (fun b g ↦ crossing_unmop h ((G.central.left.obj b).2.β g) _
          (h.leftIso_crossing b g)) (pairingLeft_tensor h) γ.middle_crossing γ.middle_isMonoidal
      centeredRight := pairCentred h.functor γ.proj _ _ C.central.left (pairingRight h) φ
        hM h₁ h₂ (fun a g ↦ crossing_unmop h ((G.central.right.obj a).2.β g) _
          (h.rightIso_crossing a g)) (pairingRight_tensor h hA) (outer_crossing γ e)
        (by
          dsimp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
          infer_instance) }
  refine ⟨J, ⟨{
    functor := 𝟭 N.carrier
    cocontinuous := ⟨inferInstance, inferInstance, inferInstance⟩
    fstLinear := TensorCat.leftLinearId
    sndLinear := TensorCat.rightLinearId
    exchange := fun g x d ↦ ?_
    middle := fun b x ↦ ?_ }⟩⟩
  · change 𝟙 _ ⊵ᵣ d ≫ 𝟙 _ ≫ _ = _ ≫ g ⊴ₗ 𝟙 _ ≫ 𝟙 _
    simp
    rfl
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end Existence

end BraidedDualizability.AdjointOne

end
