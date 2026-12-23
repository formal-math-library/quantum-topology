/-
Labelled cells read as loops of the vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusion
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.FreeInclusion
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UnitSurjectiveSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.MateComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CompositeRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreInverse
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Labels

/-!
# Labelled cells read as loops of the vector spaces

In a space presented as `BrTens` the loops of the vector spaces are the tensor categories with
their bimodule categories. Forgetting the central structures is therefore a functor from every
category of parallel labelled 1-morphisms to the category of loops, which preserves and reflects
generators. Along a 1-morphism on which the middle object acts freely it turns whiskering into
conjugation by the inclusion of the factor, an invertible loop with both generators.

* `BraidedDualizability.RigidField.forgetFunctor`: the functor.
* `BraidedDualizability.RigidField.fstIso`, `fstIso_naturality`: whiskering on the right.
* `BraidedDualizability.RigidField.sndIso`, `sndIso_naturality`: whiskering on the left.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

/-- A bimodule category with a cocontinuous equivalence to another, linear along monoidal
functors on both sides, is the restriction of that one. -/
theorem nonempty_equivalence_restrict_of_linearOver {k : Type u} [Field k]
    {C C' D D' : TensCat k} {M : BimodCatB C D} {Q : BimodCatB C' D'}
    {U : C.carrier ⥤ C'.carrier} [U.Monoidal] (hU : IsCocontinuousLinear k U)
    {V : D.carrier ⥤ D'.carrier} [V.Monoidal] (hV : IsCocontinuousLinear k V)
    (G : M.carrier ⥤ Q.carrier) [G.IsEquivalence] (hG : IsCocontinuousLinear k G)
    (l : LeftLinearOver U G) (r : RightLinearOver V G) (hlr : IsBilinearOver l r) :
    Nonempty (Bicategory.Equivalence M
      (TensBridge.restrictRight V hV (TensBridge.restrictLeft U hU Q))) := by
  let := Canon.restrictLeftAction U Q.carrier
  let := Canon.restrictRightAction V Q.carrier
  let H : M ⟶ TensBridge.restrictRight V hV (TensBridge.restrictLeft U hU Q) :=
    { toBimoduleFunctor :=
        { toFunctor := G
          leftLinear := TensorCat.leftLinearOfLineator G l.iso
            (fun f m => l.naturality_left f m) (fun c _ _ g => l.naturality_right c g)
            (fun c c' m => l.associativity c c' m) (fun m => l.unitality m)
          rightLinear := TensorCat.rightLinearOfLineator G r.iso
            (fun m _ _ f => r.naturality_right m f) (fun g x => r.naturality_left g x)
            (fun m x x' => r.associativity m x x') (fun m => r.unitality m)
          isRightExactLinear := hG.isRightExactLinear k
          middle := hlr }
      preservesColimits := hG.2.2 }
  have : H.toBimoduleFunctor.toFunctor.IsEquivalence := inferInstanceAs G.IsEquivalence
  exact nonempty_equivalence_of_isEquivalence H

namespace RigidField

open Reading LevelOne AdjointOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j l : (oneLabels P).Bicat C₀} {f g h : i ⟶ j}

/-- The loop of the tensor category of a labelled 1-morphism. -/
abbrev forgetObj (f : i ⟶ j) : vectObj P C₀ ⟶ vectObj P C₀ :=
  loopObj P C₀ (fun _ => trivial) ((oneLabels P).label C₀ f).1.toTensCat

/-- The loop 2-morphism of a bimodule category between the tensor categories of two labels. -/
abbrev forgetTwo {i' j' : (oneLabels P).Bicat C₀} {f : i ⟶ j} {f' : i' ⟶ j'}
    (M : BimodCatB ((oneLabels P).label C₀ f).1.toTensCat
      ((oneLabels P).label C₀ f').1.toTensCat) : forgetObj f ⟶ forgetObj f' :=
  loopHom (fun _ => trivial) (f := forgetObj f) (g := forgetObj f') M

/-- Forgetting the central structures of a labelled 2-morphism. -/
def forgetMap (φ : f ⟶ g) : forgetObj f ⟶ forgetObj g :=
  forgetTwo (exists_twoMor_eq P φ).choose.1.toBimodCatB

/-- Equivalent bimodule categories give one loop. -/
theorem forgetTwo_congr {M N : BimodCatB ((oneLabels P).label C₀ f).1.toTensCat
    ((oneLabels P).label C₀ g).1.toTensCat} (e : Nonempty (Bicategory.Equivalence M N)) :
    forgetTwo M = forgetTwo N :=
  (loopHom_eq_iff _ (fun _ => trivial) (f := forgetObj f) (g := forgetObj g) M N).2 e

/-- Forgetting reads a centred bimodule category as its bimodule category. -/
theorem forgetMap_twoMor (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val)
    ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) :
    forgetMap (twoMor P C₀ M) = forgetTwo M.1.toBimodCatB := by
  refine forgetTwo_congr ?_
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P
    (congrArg ((oneLabels P).cellHom C₀) (exists_twoMor_eq P (twoMor P C₀ M)).choose_spec)
  have := isEquivalence_toFunctor e
  exact nonempty_equivalence_of_isEquivalence e.hom.toHom

/-- Forgetting preserves identities. -/
theorem forgetMap_id (f : i ⟶ j) : forgetMap (𝟙 f) = 𝟙 (forgetObj f) := by
  rw [← twoMor_regular P (f := f), forgetMap_twoMor]
  exact loopHom_regular (fun _ => trivial) (forgetObj f)

/-- Forgetting preserves composites. -/
theorem forgetMap_comp (φ : f ⟶ g) (ψ : g ⟶ h) :
    forgetMap (φ ≫ ψ) = forgetMap φ ≫ forgetMap ψ := by
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  rw [twoMor_comp P (M := M) (N := N) (twoComposite M N).2, forgetMap_twoMor, forgetMap_twoMor,
    forgetMap_twoMor]
  exact (loopHom_composite (fun _ => trivial) (f := forgetObj f) (g := forgetObj g)
    (h := forgetObj h) (twoComposite M N).2.toComposite).symm

variable (i j) in
/-- Parallel labelled 1-morphisms as loops of the vector spaces. -/
def forgetFunctor : (i ⟶ j) ⥤ (vectObj P C₀ ⟶ vectObj P C₀) where
  obj f := forgetObj f
  map φ := forgetMap φ
  map_id := forgetMap_id
  map_comp := forgetMap_comp

/-- Forgetting preserves and reflects right generators. -/
theorem hasRightGenerator_forgetMap_iff {φ : f ⟶ g} :
    HasRightGenerator P (forgetMap φ) ↔ HasRightGenerator P φ := by
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  rw [forgetMap_twoMor]
  refine ⟨fun h => ⟨M, rfl, ?_⟩, fun h => ⟨_, rfl, h.generator rfl⟩⟩
  exact h.generator (M := ⟨centre M.1.toBimodCatB, trivial⟩) rfl

/-- Forgetting preserves and reflects left generators. -/
theorem hasLeftGenerator_forgetMap_iff {φ : f ⟶ g} :
    HasLeftGenerator P (forgetMap φ) ↔ HasLeftGenerator P φ := by
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  rw [forgetMap_twoMor]
  refine ⟨fun h => ⟨M, rfl, ?_⟩, fun h => ⟨_, rfl, h.generator rfl⟩⟩
  exact h.generator (M := ⟨centre M.1.toBimodCatB, trivial⟩) rfl

/-- A bimodule category free of rank one on both sides on one object is an invertible loop. -/
theorem isIso_forgetTwo_of_generators {i' j' : (oneLabels P).Bicat C₀} {f' : i' ⟶ j'}
    (M : BimodCatB ((oneLabels P).label C₀ f).1.toTensCat
      ((oneLabels P).label C₀ f').1.toTensCat) (m : M.carrier)
    [((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ f').1.toTensCat.carrier
      M.carrier).flip.obj m).IsEquivalence]
    [((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.toTensCat.carrier
      M.carrier).flip.obj m).IsEquivalence] : IsIso (forgetTwo M) := by
  obtain ⟨M', N, Q, Q', e, ⟨c⟩, ⟨c'⟩, eQ, eQ'⟩ := TensBridge.exists_inverse_of_generators M m
  let a := forgetObj f
  let b := forgetObj f'
  have hM : forgetTwo M = forgetTwo M' :=
    ((loopHom_eq_iff _ (fun _ => trivial) (f := a) (g := b) M' M).2 e).symm
  rw [hM]
  refine ⟨⟨forgetTwo N, ?_, ?_⟩⟩
  · exact (loopHom_composite _ (f := a) (g := b) (h := a) c).trans
      (((loopHom_eq_iff _ (fun _ => trivial) (f := a) (g := a) Q _).2 eQ).trans
        (loopHom_regular _ a))
  · exact (loopHom_composite _ (f := b) (g := a) (h := b) c').trans
      (((loopHom_eq_iff _ (fun _ => trivial) (f := b) (g := b) Q' _).2 eQ').trans
        (loopHom_regular _ b))

section Restrict

variable {i' j' : (oneLabels P).Bicat C₀} {f' g' : i' ⟶ j'}
  (U : ((oneLabels P).label C₀ f).1.carrier ⥤ ((oneLabels P).label C₀ f').1.carrier) [U.Monoidal]
  (hU : IsCocontinuousLinear k U)
  (V : ((oneLabels P).label C₀ g).1.carrier ⥤ ((oneLabels P).label C₀ g').1.carrier) [V.Monoidal]
  (hV : IsCocontinuousLinear k V)

/-- The loop of the regular bimodule category restricted on the left along a monoidal functor. -/
def leftLoop : forgetObj f ⟶ forgetObj f' :=
  forgetTwo (f := f) (f' := f')
    (TensBridge.restrictLeft U hU (BimodCatB.regular ((oneLabels P).label C₀ f').1.toTensCat))

/-- The loop of the regular bimodule category restricted on the right along a monoidal functor. -/
def rightLoop : forgetObj g' ⟶ forgetObj g :=
  forgetTwo (f := g') (f' := g)
    (TensBridge.restrictRight V hV (BimodCatB.regular ((oneLabels P).label C₀ g').1.toTensCat))

/-- The loop of a restricted regular bimodule category has a right generator. -/
theorem hasRightGenerator_leftLoop : HasRightGenerator P (leftLoop U hU) :=
  ⟨_, rfl, (𝟙_ ((oneLabels P).label C₀ f').1.carrier :),
    (isFreeOfType_regular ((oneLabels P).label C₀ f').1.toTensCat).generator⟩

/-- Along an equivalence the unit generates the restricted regular bimodule category on the
left. -/
theorem isEquivalence_leftAction_restrict [U.IsEquivalence] :
    letI := Canon.restrictLeftAction U ((oneLabels P).label C₀ f').1.carrier
    ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      ((oneLabels P).label C₀ f').1.carrier).flip.obj
      (𝟙_ ((oneLabels P).label C₀ f').1.carrier)).IsEquivalence := by
  let := Canon.restrictLeftAction U ((oneLabels P).label C₀ f').1.carrier
  have := @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (rightUnitorNatIso ((oneLabels P).label C₀ f').1.carrier).symm
    CategoryTheory.Equivalence.refl.isEquivalence_functor
  exact Functor.isEquivalence_of_iso
    (F := U ⋙ tensorUnitRight ((oneLabels P).label C₀ f').1.carrier) (Iso.refl _)

/-- Along an equivalence it has a left generator. -/
theorem hasLeftGenerator_leftLoop [U.IsEquivalence] : HasLeftGenerator P (leftLoop U hU) :=
  ⟨_, rfl, (𝟙_ ((oneLabels P).label C₀ f').1.carrier :), isEquivalence_leftAction_restrict U⟩

/-- Along an equivalence it is invertible. -/
theorem isIso_leftLoop [U.IsEquivalence] : IsIso (leftLoop U hU) :=
  @isIso_forgetTwo_of_generators k _ A P B _ C₀ i j f i' j' f'
    (TensBridge.restrictLeft U hU (BimodCatB.regular ((oneLabels P).label C₀ f').1.toTensCat))
    (𝟙_ ((oneLabels P).label C₀ f').1.carrier :)
    (isFreeOfType_regular ((oneLabels P).label C₀ f').1.toTensCat).generator
    (isEquivalence_leftAction_restrict U)

/-- A bimodule category restricted on both sides is composed with the two loops. -/
theorem loopHom_restrict (Q : BimodCatB ((oneLabels P).label C₀ f').1.toTensCat
    ((oneLabels P).label C₀ g').1.toTensCat) :
    forgetTwo (f := f) (f' := g)
        (TensBridge.restrictRight V hV (TensBridge.restrictLeft U hU Q)) =
      leftLoop U hU ≫ forgetTwo (f := f') (f' := g') Q ≫ rightLoop V hV := by
  obtain ⟨c⟩ := TensBridge.nonempty_composite_restrictLeft_regular (F := U) (hF := hU) Q
  obtain ⟨c'⟩ := TensBridge.nonempty_composite_restrictRight_regular V hV
    (TensBridge.restrictLeft U hU Q)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (loopHom_composite (fun _ => trivial) (f := forgetObj f) (g := forgetObj g')
    (h := forgetObj g) c').symm.trans (congrArg (· ≫ rightLoop V hV) ?_)
  exact (loopHom_composite (fun _ => trivial) (f := forgetObj f) (g := forgetObj f')
    (h := forgetObj g') c).symm

end Restrict

section Fst

/-- The inclusion of the first factor into the label of a composite. -/
abbrev fstIncl (f : i ⟶ j) (t : j ⟶ l) :
    ((oneLabels P).label C₀ f).1.carrier ⥤ ((oneLabels P).label C₀ (f ≫ t)).1.carrier :=
  fstInclusion (labelComposite f t)

/-- The inclusion of the first factor is monoidal. -/
instance fstInclMonoidal (f : i ⟶ j) (t : j ⟶ l) : (fstIncl f t).Monoidal :=
  inferInstanceAs (fstInclusion (labelComposite f t)).Monoidal

variable {t : j ⟶ l} (ht : (((oneLabels P).label C₀ t).1.left ⋙
  Center.forget ((oneLabels P).label C₀ t).1.carrier).IsEquivalence)

include ht

/-- The inclusion of the first factor is an invertible loop. -/
theorem isIso_fstLoop (f : i ⟶ j) :
    IsIso (leftLoop (fstIncl f t) (isCocontinuousLinear_fstInclusion _)) :=
  haveI : (fstIncl f t).IsEquivalence := isEquivalence_fstInclusion ht (labelComposite f t)
  isIso_leftLoop _ _

/-- The loop of a 1-morphism and of its composite with one on which the middle object acts
freely. -/
def fstIso (f : i ⟶ j) : forgetObj f ≅ forgetObj (f ≫ t) :=
  haveI := isIso_fstLoop ht f
  asIso (leftLoop (fstIncl f t) (isCocontinuousLinear_fstInclusion _))

/-- It has a right generator. -/
theorem hasRightGenerator_fstIso (f : i ⟶ j) : HasRightGenerator P (fstIso ht f).hom :=
  hasRightGenerator_leftLoop _ _

/-- It has a left generator. -/
theorem hasLeftGenerator_fstIso (f : i ⟶ j) : HasLeftGenerator P (fstIso ht f).hom :=
  haveI : (fstIncl f t).IsEquivalence := isEquivalence_fstInclusion ht (labelComposite f t)
  hasLeftGenerator_leftLoop _ _

/-- Whiskering along a free 1-morphism is conjugation by the inclusions. -/
theorem fstIso_naturality (φ : f ⟶ g) :
    forgetMap φ ≫ (fstIso ht g).hom = (fstIso ht f).hom ≫ forgetMap (φ ▷ t) := by
  let R := fun g : i ⟶ j => rightLoop (fstIncl g t) (isCocontinuousLinear_fstInclusion _)
  have key : ∀ {f g : i ⟶ j} (φ : f ⟶ g),
      forgetMap φ = (fstIso ht f).hom ≫ forgetMap (φ ▷ t) ≫ R g := by
    intro f g φ
    obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
    obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerRight P C₀ M t
    rw [hQ, forgetMap_twoMor, forgetMap_twoMor]
    refine Eq.trans ?_ (loopHom_restrict (fstIncl f t)
      (isCocontinuousLinear_fstInclusion _) (fstIncl g t)
      (isCocontinuousLinear_fstInclusion _) Q.1.toBimodCatB)
    refine forgetTwo_congr ?_
    have := M.1.toBimodCatB.isLocallyPresentable
    have := ((oneLabels P).label C₀ t).1.toTensCat.isPrTensor.locallyPresentable
    have := (regularTwo P C₀ t).1.toBimodCatB.isLocallyPresentable
    let C₂ := ((oneLabels P).label C₀ t).1
    let one : (CenteredBimod.regular C₂).carrier := 𝟙_ C₂.carrier
    have : ((MonoidalLeftAction.curriedAction j.val.1.carrier
        (CenteredBimod.regular C₂).carrier).flip.obj one).IsEquivalence :=
      isEquivalence_leftAction_unit ht
    have : (c.functor.functor.flip.obj one).IsEquivalence :=
      isEquivalence_flip_obj_generator c.isRelativeDeligneKellyProduct
        ⟨fun x => M.1.toBimodCatB.rightAction_bilinear.1 _,
          fun m => (CentralAlg.isCocontinuousLinear_right_forget
            ((oneLabels P).label C₀ g).1).comp k (M.1.toBimodCatB.rightAction_bilinear.2 m)⟩
        ⟨fun x => C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 _,
          fun x => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
            (C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x)⟩ one
    exact nonempty_equivalence_restrict_of_linearOver _ _ _
      (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 one)
      (hcompositeLeftLinearOver c one) (hcompositeRightLinearOver c one)
      (isBilinearOver_hcomposite c one)
  have hR : R g = (fstIso ht g).inv := by
    have h := key (𝟙 g)
    rw [forgetMap_id, Bicategory.id_whiskerRight, forgetMap_id, Category.id_comp] at h
    exact ((Iso.inv_comp_eq _).2 h).symm.trans (Category.comp_id _)
  rw [key φ, hR]
  simp

end Fst

section Snd

/-- The inclusion of the second factor into the label of a composite. -/
abbrev sndIncl (t : i ⟶ j) (f : j ⟶ l) :
    ((oneLabels P).label C₀ f).1.carrier ⥤ ((oneLabels P).label C₀ (t ≫ f)).1.carrier :=
  sndInclusion (labelComposite t f)

/-- The inclusion of the second factor is monoidal. -/
instance sndInclMonoidal (t : i ⟶ j) (f : j ⟶ l) : (sndIncl t f).Monoidal :=
  inferInstanceAs (sndInclusion (labelComposite t f)).Monoidal

variable {t : i ⟶ j} (ht : (((oneLabels P).label C₀ t).1.right ⋙
  Center.forget ((oneLabels P).label C₀ t).1.carrier).IsEquivalence)

include ht

/-- The inclusion of the second factor is an invertible loop. -/
theorem isIso_sndLoop (f : j ⟶ l) :
    IsIso (leftLoop (sndIncl t f) (isCocontinuousLinear_sndInclusion _)) :=
  haveI : (sndIncl t f).IsEquivalence := isEquivalence_sndInclusion ht (labelComposite t f)
  isIso_leftLoop _ _

/-- The loop of a 1-morphism and of its composite with one before it on which the middle object
acts freely. -/
def sndIso (f : j ⟶ l) : forgetObj f ≅ forgetObj (t ≫ f) :=
  haveI := isIso_sndLoop ht f
  asIso (leftLoop (sndIncl t f) (isCocontinuousLinear_sndInclusion _))

/-- It has a right generator. -/
theorem hasRightGenerator_sndIso (f : j ⟶ l) : HasRightGenerator P (sndIso ht f).hom :=
  hasRightGenerator_leftLoop _ _

/-- It has a left generator. -/
theorem hasLeftGenerator_sndIso (f : j ⟶ l) : HasLeftGenerator P (sndIso ht f).hom :=
  haveI : (sndIncl t f).IsEquivalence := isEquivalence_sndInclusion ht (labelComposite t f)
  hasLeftGenerator_leftLoop _ _

/-- Whiskering by a free 1-morphism is conjugation by the inclusions. -/
theorem sndIso_naturality {f g : j ⟶ l} (φ : f ⟶ g) :
    forgetMap φ ≫ (sndIso ht g).hom = (sndIso ht f).hom ≫ forgetMap (t ◁ φ) := by
  let R := fun g : j ⟶ l => rightLoop (sndIncl t g) (isCocontinuousLinear_sndInclusion _)
  have key : ∀ {f g : j ⟶ l} (φ : f ⟶ g),
      forgetMap φ = (sndIso ht f).hom ≫ forgetMap (t ◁ φ) ≫ R g := by
    intro f g φ
    obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
    obtain ⟨Q, ⟨c⟩, hQ⟩ := exists_whiskerLeft P C₀ t M
    rw [hQ, forgetMap_twoMor, forgetMap_twoMor]
    refine Eq.trans ?_ (loopHom_restrict (sndIncl t f)
      (isCocontinuousLinear_sndInclusion _) (sndIncl t g)
      (isCocontinuousLinear_sndInclusion _) Q.1.toBimodCatB)
    refine forgetTwo_congr ?_
    let one : (regularTwo P C₀ t).1.carrier := 𝟙_ ((oneLabels P).label C₀ t).1.carrier
    have : (c.functor.functor.obj one).IsEquivalence := isEquivalence_hcomposite_snd ht c
    exact nonempty_equivalence_restrict_of_linearOver _ _ _
      (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 one)
      (hcompositeSndLeftLinearOver c one) (hcompositeSndRightLinearOver c one)
      (isBilinearOver_hcomposite_snd c one)
  have hR : R g = (sndIso ht g).inv := by
    have h := key (𝟙 g)
    rw [forgetMap_id, Bicategory.whiskerLeft_id, forgetMap_id, Category.id_comp] at h
    exact ((Iso.inv_comp_eq _).2 h).symm.trans (Category.comp_id _)
  rw [key φ, hR]
  simp

end Snd

end RigidField

end BraidedDualizability

end
