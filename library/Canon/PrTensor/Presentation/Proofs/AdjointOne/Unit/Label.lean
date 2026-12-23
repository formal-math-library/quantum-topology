/-
The unit of a pairing out of the vector spaces is universal.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitRestrictions
import Canon.BraidedDualizability.RigidBrTens.Proofs.HCompositeForward
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Composite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Universal

/-!
# The universal unit at labels

A vertical composite out of a centred bimodule whose source has its central structure replaced by
an isomorphic one is a composite out of the original one. With this, the composite of the unit of
a pairing with a whiskering restricts to the whiskered cell in every presented space, so the unit
of a pairing out of the vector spaces is universal.

* `BraidedDualizability.CentralStructureIso.nonempty_verticalComposition_source`: the transport.
* `BraidedDualizability.AdjointOne.exists_unit_universal_free`: it is free on the second factor.
* `BraidedDualizability.AdjointOne.exists_unit_universal`: the universal unit.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.CentralStructureIso

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- A composite out of a bimodule moved along an isomorphism of the central structures of its
source is one out of the bimodule itself, moved back. -/
theorem nonempty_verticalComposition_source (e : CentralStructureIso s t)
    {D E : Canon.CentralAlgebra A B}
    {M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) D}
    {N : Canon.CenteredBimodule D E}
    {Z : Canon.CenteredBimodule (⟨T, t⟩ : Canon.CentralAlgebra A B) E}
    (h : (e.source M).IsComposite N Z) :
    Nonempty (Canon.VerticalComposition M N (e.symm.source Z)) := by
  obtain ⟨F, hF, hl, hr⟩ := h
  refine ⟨{ toBimoduleBalancedFunctor := F, universal := hF,
            centeredLeft := fun a m n => ?_, centeredRight := fun b m n => ?_ }⟩
  · have hi : (e.leftIso.hom.app a).f ≫ (e.leftIso.inv.app a).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)
    change ((e.leftIso.hom.app a).f ⊵ₗ _ ≫ (Z.centeredLeft.iso a _).hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans ?_
    refine ((congrArg (_ ≫ ·) (hl a m n)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (F.leftIso_naturality_left (e.leftIso.hom.app a).f m n))).trans ?_))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (NatTrans.comp_app _ _ n).symm.trans (congrArg (fun q => NatTrans.app q n) ?_)
    refine (F.toFunctor.map_comp _ _).symm.trans (congrArg F.toFunctor.map ?_)
    change (e.leftIso.hom.app a).f ⊵ₗ m ≫ (e.leftIso.inv.app a).f ⊵ₗ m ≫
      (M.centeredLeft.iso a m).hom = _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((MonoidalLeftAction.comp_actionHomLeft (C := T.carrier) _ _ m).symm.trans
        ((congrArg (· ⊵ₗ m) hi).trans (MonoidalLeftAction.id_actionHomLeft _ _))))).trans ?_
    exact Category.id_comp _
  · have hi : (e.rightIso.hom.app b).f ≫ (e.rightIso.inv.app b).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.rightIso.hom_inv_id_app b)
    change ((e.rightIso.hom.app b).f ⊵ₗ _ ≫ (Z.centeredRight.iso b _).hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans ?_
    refine ((congrArg (_ ≫ ·) (hr b m n)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (F.leftIso_naturality_left (e.rightIso.hom.app b).f m n))).trans ?_))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (NatTrans.comp_app _ _ n).symm.trans (congrArg (fun q => NatTrans.app q n) ?_)
    refine (F.toFunctor.map_comp _ _).symm.trans (congrArg F.toFunctor.map ?_)
    change (e.rightIso.hom.app b).f ⊵ₗ m ≫ (e.rightIso.inv.app b).f ⊵ₗ m ≫
      (M.centeredRight.iso b m).hom = _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((MonoidalLeftAction.comp_actionHomLeft (C := T.carrier) _ _ m).symm.trans
        ((congrArg (· ⊵ₗ m) hi).trans (MonoidalLeftAction.id_actionHomLeft _ _))))).trans ?_
    exact Category.id_comp _

end BraidedDualizability.CentralStructureIso

namespace BraidedDualizability.AdjointOne

open Reading LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (f : M ⟶ N),
    S.three f)
  {j : (oneLabels P).Bicat C₀} {f : vectObj P C₀ ⟶ j} {g : j ⟶ vectObj P C₀}

include h₂ h₃

/-- Paired 1-morphisms out of the vector spaces have a universal unit, free along the second
factor. -/
theorem exists_unit_universal_free
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    ∃ η : 𝟙 (vectObj P C₀) ⟶ f ≫ g, FreeIntoSnd η ∧
      (∀ g', Function.Surjective fun t : g ⟶ g' => η ≫ f ◁ t) ∧
        ∀ t : g ⟶ g, η ≫ f ◁ t = η → t = 𝟙 g := by
  obtain ⟨E, _, α, _, hE, hmid⟩ := h.exists_rightExtension (algComposition (labelComposite f g))
  let eX := regularIso (BrTensCat.vect k)
  let V : S.Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
      ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))) ((oneLabels P).label C₀ (f ≫ g)) :=
    ⟨centeredBack (C := CentralAlg.regular (BrTensCat.vect k)) (D := (labelProduct f g).1)
      (eX.source (h.unit E α hE)), h₂ _⟩
  let F := alg ((oneLabels P).label C₀ f).1
  let a := (algComposition (labelComposite f g)).proj ⋙ E ⋙ ObjectProperty.ι _ ⋙
    (evaluation F.carrier F.carrier).obj (𝟙_ F.carrier)
  let i : a ≅ pairValue h := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _
  have := (MonoidalOpposite.unmopEquiv F.carrier).isEquivalence_functor
  have hsnd : (h.functor ⋙ unmopFunctor F.carrier).IsEquivalence :=
    inferInstanceAs (h.functor ⋙ (MonoidalOpposite.unmopEquiv F.carrier).functor).IsEquivalence
  refine ⟨twoMor P C₀ (g := f ≫ g) V, ⟨V, 𝟙_ F.carrier, rfl, @Functor.isEquivalence_of_iso _ _ _ _
      _ _ ((pairValueSnd h).symm ≪≫ Functor.isoWhiskerLeft _ i.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (sectRUncurryIso (labelComposite f g).balanced.functor _) _)
      hsnd⟩,
    universal_unit_of_restrictions h₂ h₃ h V
      (exists_rightRestriction_label h) fun g' T Q N c d => ?_⟩
  have hQ : (eX.source (h.unit E α hE)).IsComposite (centered Q.1) (centered N.1) :=
    (congrArg (fun U => Canon.CenteredBimodule.IsComposite U (centered Q.1) (centered N.1))
      (centered_centeredBack _)).mp (isComposite_centered d)
  obtain ⟨W⟩ := eX.nonempty_verticalComposition_source (M := h.unit E α hE) hQ
  exact nonempty_rightRestriction_unitComposite h E α hE (hcompositeForward c) W hmid

/-- Paired 1-morphisms out of the vector spaces have a universal unit. -/
theorem exists_unit_universal
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    ∃ η : 𝟙 (vectObj P C₀) ⟶ f ≫ g,
      (∀ g', Function.Surjective fun t : g ⟶ g' => η ≫ f ◁ t) ∧
        ∀ t : g ⟶ g, η ≫ f ◁ t = η → t = 𝟙 g :=
  let ⟨η, _, hη⟩ := exists_unit_universal_free h₂ h₃ h
  ⟨η, hη⟩

end BraidedDualizability.AdjointOne

end
