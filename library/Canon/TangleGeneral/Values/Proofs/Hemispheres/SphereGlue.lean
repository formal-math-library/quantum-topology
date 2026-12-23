import Canon.TangleGeneral.Slices.Proofs.RegularStrict
import Canon.TangleGeneral.Targets.Proofs.Locality
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereValue

/-!
# Theories on the sphere are pairs of theories on the halves

Maps out of a diagram which are constant at an object on a base turn pushouts into pullbacks, and
restriction along a local map containing the base is a weak equivalence of them when the target is
one of local maps.  So theories on the boundary sphere, constant on empty tangles, are the pairs of
those on the two halves with the same restriction to the band, when the union of the halves is
local.

## Main results

* `TangleGeneral.Values.isPullback_strictRestrict`: pushouts give pullbacks.
* `TangleGeneral.Values.isWeakEquivalence_strictRestrict`: local maps give weak equivalences.
* `TangleGeneral.Values.isWeakEquivalence_pullback_lift_restrictToHalf`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Strict

variable {N : ℕ} {A₀ A A' : Local.Diagram N} {i : A₀ ⟶ A} {i' : A₀ ⟶ A'} (h : A' ⟶ A)
  (hi : i' ≫ h = i) (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X)

/-- Restriction is a base change of restriction of all maps. -/
theorem isPullback_strictRestrict_fst :
    IsPullback (strictRestrict h hi X x) (pullback.fst _ _) (pullback.fst _ _)
      (mapSpace.precomp h X) := by
  have outer : IsPullback (strictRestrict h hi X x ≫ pullback.snd _ _) (pullback.fst _ _)
      (SSet.const (constVertex A₀ x) : Δ[0] ⟶ _)
      (mapSpace.precomp h X ≫ mapSpace.precomp i' X) := by
    rw [← mapSpace.precomp_comp, hi, show strictRestrict h hi X x ≫ pullback.snd _ _ =
      pullback.snd _ _ from (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
    exact (IsPullback.of_hasPullback _ _).flip
  exact outer.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip

/-- Successive restrictions are one restriction. -/
theorem strictRestrict_comp {B : Local.Diagram N} {j : A₀ ⟶ B} (k : B ⟶ A') (hj : j ≫ k = i')
    (l : B ⟶ A) (hl : j ≫ l = i) (e : k ≫ h = l) :
    strictRestrict h hi X x ≫ strictRestrict k hj X x = strictRestrict l hl X x := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [strictRestrict, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc]
  rw [← mapSpace.precomp_comp, e]

/-- **Restriction along a local map of maps constant on a base is a weak equivalence.** -/
theorem isWeakEquivalence_strictRestrict [Mono i] [Mono i'] (hX : IsTarget X)
    (hloc : Local.IsLocal h) : Canon.IsWeakEquivalence (strictRestrict h hi X x) := by
  have := mapSpace.fibration_precomp i hX.fibrant
  have := mapSpace.fibration_precomp i' hX.fibrant
  have := mapSpace.kanComplex (X := A₀) hX.fibrant
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact Canon.IsWeakEquivalence.pullback_map _ _ (hloc X hX) (.of_isIso (𝟙 Δ[0]))
    (.of_isIso (𝟙 (Canon.mapSpace A₀ X)))

/-- **Maps constant on a base turn pushouts into pullbacks.** -/
theorem isPullback_strictRestrict {C B₁ B₂ P : Local.Diagram N} {k₁ : C ⟶ B₁} {k₂ : C ⟶ B₂}
    {h₁ : B₁ ⟶ P} {h₂ : B₂ ⟶ P} (sq : IsPushout k₁ k₂ h₁ h₂) {iC : A₀ ⟶ C} {i₁ : A₀ ⟶ B₁}
    {i₂ : A₀ ⟶ B₂} {iP : A₀ ⟶ P} (v₁ : iC ≫ k₁ = i₁) (v₂ : iC ≫ k₂ = i₂) (w₁ : i₁ ≫ h₁ = iP)
    (w₂ : i₂ ≫ h₂ = iP) :
    IsPullback (strictRestrict h₁ w₁ X x) (strictRestrict h₂ w₂ X x) (strictRestrict k₁ v₁ X x)
      (strictRestrict k₂ v₂ X x) := by
  have houter := (isPullback_strictRestrict_fst h₁ w₁ X x).paste_vert
    (mapSpace.isPullback_precomp sq X)
  rw [← (isPullback_strictRestrict_fst h₂ w₂ X x).w,
    ← (isPullback_strictRestrict_fst k₁ v₁ X x).w] at houter
  exact houter.of_bot (strictRestrict_comp_congr w₁ w₂ v₁ v₂ sq.w X x)
    (isPullback_strictRestrict_fst k₂ v₂ X x)

/-- Restriction along a monomorphism is a fibration. -/
theorem fibration_strictRestrict [Mono h] (hX : Canon.IsInjectivelyFibrant X) :
    Fibration (strictRestrict h hi X x) :=
  have := mapSpace.fibration_precomp h hX
  HigherCat.fibration_of_isPullback (isPullback_strictRestrict_fst h hi X x).flip

/-- The maps constant on the image of a monomorphism form a Kan complex. -/
theorem kanComplex_strictBased [Mono i] (hX : Canon.IsInjectivelyFibrant X) :
    SSet.KanComplex (strictBased i X x) :=
  have := mapSpace.fibration_precomp i hX
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : Fibration (pullback.snd (mapSpace.precomp i X)
      (SSet.const (constVertex A₀ x) : Δ[0] ⟶ _)) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  isFibrant_of_fibration (pullback.snd (mapSpace.precomp i X)
    (SSet.const (constVertex A₀ x) : Δ[0] ⟶ _))

end Strict

variable (c m : ℕ) (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- Restriction from a half to the band is a fibration. -/
theorem fibration_restrictToBand (hX : Canon.IsInjectivelyFibrant X) (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) : Fibration (restrictToBand c m X x v h) :=
  have : Mono (Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (Sub.homOfLE h)) :=
    Canon.mono_whiskerLeft _ inferInstance
  fibration_strictRestrict _ _ X x hX

/-- **Theories on the sphere are pairs of theories on the halves over the band**, when the union
of the halves is local and the target is one of local maps. -/
theorem isWeakEquivalence_pullback_lift_restrictToHalf (hX : IsTarget X)
    (hloc : Local.IsLocal (Sub.union (halfSub c (m + 1) (southPole (m + 1)))
      (halfSub c (m + 1) (northPole (m + 1)))).ι) :
    Canon.IsWeakEquivalence (pullback.lift (f := restrictToBand c m X x _ _)
      (g := restrictToBand c m X x _ _)
      (restrictToHalf c m X x _ (bandSub_le_south c (m + 1)))
      (restrictToHalf c m X x _ (bandSub_le_north c (m + 1))) (restrictToHalf_band c m X x)) := by
  let F := (Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime (c + 1) (m + 1))
  let a := halfSub c (m + 1) (southPole (m + 1))
  let b := halfSub c (m + 1) (northPole (m + 1))
  let ju : forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1)) ⟶
      forgetTime (c + 1) (m + 1) ⋙ (Sub.union a b).toDiagram :=
    emptyHalfSlices c m _ (bandSub_le_south c (m + 1)) ≫ F.map (Sub.homOfLE (Sub.le_union_left a b))
  have sq := (Sub.isPushout_union (bandSub_le_south c (m + 1)) (bandSub_le_north c (m + 1))
    fun _ ha hb q => ⟨ha q, hb q⟩).map F
  have eS : emptyBandSlices c m ≫ F.map (Sub.homOfLE (bandSub_le_south c (m + 1))) =
      emptyHalfSlices c m _ (bandSub_le_south c (m + 1)) := (Functor.whiskerLeft_comp _ _ _).symm
  have eN : emptyBandSlices c m ≫ F.map (Sub.homOfLE (bandSub_le_north c (m + 1))) =
      emptyHalfSlices c m _ (bandSub_le_north c (m + 1)) := (Functor.whiskerLeft_comp _ _ _).symm
  have hju : emptyHalfSlices c m _ (bandSub_le_north c (m + 1)) ≫
      F.map (Sub.homOfLE (Sub.le_union_right a b)) = ju :=
    (congrArg (· ≫ F.map _) eN.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (emptyBandSlices c m ≫ ·) sq.w.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map _) eS))))
  have hjw : ju ≫ Functor.whiskerLeft _ (Sub.union a b).ι = emptySphereSlices c m := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
      (emptyHalfSlices_ι c m _ (bandSub_le_south c (m + 1))))
    exact (Functor.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerLeft _) (Sub.homOfLE_ι _))
  have : Mono (emptySphereSlices c m) :=
    Canon.mono_whiskerLeft (emptyLabelled (pathStart (spherePlane c (m + 1)))) inferInstance
  have : Mono (ju ≫ Functor.whiskerLeft _ (Sub.union a b).ι) := by rw [hjw]; exact this
  have : Mono ju := mono_of_mono ju (Functor.whiskerLeft _ (Sub.union a b).ι)
  have pb := isPullback_strictRestrict (iC := emptyBandSlices c m) X x sq eS eN (iP := ju) rfl hju
  refine (congrArg Canon.IsWeakEquivalence ?_).mpr
    ((isWeakEquivalence_strictRestrict _ hjw X x hX hloc.forgetLast).comp
      (Canon.IsWeakEquivalence.of_isIso pb.isoPullback.hom))
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) pb.isoPullback_hom_fst).symm.trans
      (Category.assoc _ _ _).symm)
    exact (strictRestrict_comp _ _ X x _ _ _ _ ((Functor.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerLeft _) (Sub.homOfLE_ι _)))).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) pb.isoPullback_hom_snd).symm.trans
      (Category.assoc _ _ _).symm)
    exact (strictRestrict_comp _ _ X x _ _ _ _ ((Functor.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerLeft _) (Sub.homOfLE_ι _)))).symm

end TangleGeneral.Values
