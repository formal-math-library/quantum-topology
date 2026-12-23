import Canon.Lemmas.HigherCat.SegalComposition
import Canon.TangleGeneral.Assembly.Proofs.StepRegular
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations
import Canon.TangleGeneral.Glued.Proofs.SlicesAlongIso

/-!
# Values over an object when the boundary values of configurations move along homotopies

The boundaries of caps are configurations only up to homotopy.  So configurations are enlarged by
paths from their values: sections with a homotopy of their values are sections of these, and
forgetting the paths keeps the values on the band.  The values over an object which the base of a
step needs are therefore given by configurations, sections and universal caps at the values before
the homotopy.

## Main definitions

* `TangleGeneral.RegularValues.ofPathConfigurations`

## Main results

* `TangleGeneral.RegularValues.rlp_capConf_withPaths`: the boundary values of universal caps.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open Canon (mapSpace componentsSubcomplex componentsLift)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued
open TangleGeneral.DimensionOne (constFibre constFibreι capped universalFamily familyLabel)
open TangleGeneral.Local (Diagram)

noncomputable section

namespace TangleGeneral.RegularValues

section Caps

variable {T B K Conf₀ E V ConfBand₀ CapBand₀ : SSet.{0}} [SSet.KanComplex T] [SSet.KanComplex B]
  [SSet.KanComplex E] {label : Conf₀ ⟶ T} [Fibration label] {g : E ⟶ T} {β : Conf₀ ⟶ B}
  {β' : withPaths β ⟶ B} {κ : K ⟶ B} [Fibration κ]

/-- **The boundary values of universal caps with paths** are a trivial fibration when those of
the caps on the values before the paths are one. -/
theorem rlp_capConf_withPaths (hβ' : β' = pathEndValue β) (P' : Set (SSet.π₀ (capped β' κ)))
    {P : Set (SSet.π₀ (capped β κ))}
    (hP : P = SSet.mapπ₀ (pullback.map β κ β' κ (withConstPaths β) (𝟙 K) (𝟙 B)
      (by simp [hβ']) (by simp)) ⁻¹' P')
    {labelBand₀ : ConfBand₀ ⟶ E} {bConf₀ : ConfBand₀ ⟶ Conf₀}
    (sqConf₀ : IsPullback labelBand₀ bConf₀ g label) (toBand₀ : ConfBand₀ ⟶ V) [Fibration toBand₀]
    {capLabel₀ : CapBand₀ ⟶ E} {bCap₀ : CapBand₀ ⟶ universalFamily β κ P}
    (sqCap₀ : IsPullback capLabel₀ bCap₀ g (familyLabel label β κ P))
    (capConf₀ : CapBand₀ ⟶ ConfBand₀) (h₀ : capConf₀ ≫ labelBand₀ = capLabel₀)
    (h₀' : capConf₀ ≫ bConf₀ = bCap₀ ≫ (componentsSubcomplex _ P).ι ≫ pullback.fst _ _)
    (hcaps₀ : (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf₀ ≫ toBand₀))
    {CapBand : SSet.{0}} {capLabel : CapBand ⟶ E} {bCap : CapBand ⟶ universalFamily β' κ P'}
    (sqCap : IsPullback capLabel bCap g (familyLabel (withPathsFst β ≫ label) β' κ P'))
    (capBase : CapBand ⟶ ConfBand₀) (h₁ : capBase ≫ labelBand₀ = capLabel)
    (h₁' : capBase ≫ bConf₀ =
      bCap ≫ (componentsSubcomplex _ P').ι ≫ pullback.fst _ _ ≫ withPathsFst β) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (capBase ≫ toBand₀) := by
  subst hβ'
  subst hP
  have : SSet.KanComplex Conf₀ := isFibrant_of_fibration label
  have : Fibration labelBand₀ := HigherCat.fibration_of_isPullback sqConf₀.flip
  have : SSet.KanComplex ConfBand₀ := isFibrant_of_fibration labelBand₀
  have := kanComplex_withPaths β
  have := fibration_withPaths_fst β
  have := Canon.fibration_pullback_fst (pathEndValue β) κ
  have := Canon.fibration_pullback_fst β κ
  have : SSet.KanComplex (pullback β κ : SSet.{0}) := isFibrant_of_fibration (pullback.fst β κ)
  have : SSet.KanComplex (pullback (pathEndValue β) κ : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst (pathEndValue β) κ)
  let P₀ := SSet.mapπ₀ (constPathCaps β κ) ⁻¹' P'
  have := Canon.fibration_componentsSubcomplex_ι (pullback β κ : SSet.{0}) P₀
  have := Canon.fibration_componentsSubcomplex_ι (pullback (pathEndValue β) κ : SSet.{0}) P'
  let q₀ : universalFamily β κ P₀ ⟶ Conf₀ := (componentsSubcomplex _ P₀).ι ≫ pullback.fst _ _
  let q : universalFamily (pathEndValue β) κ P' ⟶ Conf₀ :=
    (componentsSubcomplex _ P').ι ≫ pullback.fst _ _ ≫ withPathsFst β
  have : SSet.KanComplex (universalFamily β κ P₀) :=
    isFibrant_of_fibration (componentsSubcomplex _ P₀).ι
  have : SSet.KanComplex (universalFamily (pathEndValue β) κ P') :=
    isFibrant_of_fibration (componentsSubcomplex _ P').ι
  have : Fibration q₀ := inferInstanceAs (Fibration (_ ≫ _))
  have : Fibration q := inferInstanceAs (Fibration (_ ≫ _ ≫ _))
  let k := componentsLift P' ((componentsSubcomplex _ P₀).ι ≫ constPathCaps β κ) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex P₀ z
  have hk : HigherCat.IsWeakEquivalence k := (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.isWeakEquivalence_componentsLift (isWeakEquivalence_constPathCaps β κ)
      (fun _ ↦ Iff.rfl) rfl)
  have hkq : k ≫ q = q₀ := by
    simp only [k, q, q₀, Canon.componentsLift_ι_assoc, Category.assoc]
    rw [constPathCaps_fst]
  have sq₀ : IsPullback bCap₀ capConf₀ q₀ bConf₀ := by
    refine IsPullback.of_bot ?_ h₀'.symm sqConf₀.flip
    rw [h₀]
    simpa only [q₀, P₀, constPathCaps, Category.assoc, familyLabel] using sqCap₀.flip
  have sq₁ : IsPullback bCap capBase q bConf₀ := by
    refine IsPullback.of_bot ?_ h₁'.symm sqConf₀.flip
    rw [h₁]
    simpa only [q, Category.assoc, familyLabel] using sqCap.flip
  let ψ : CapBand₀ ⟶ CapBand :=
    sq₁.lift (bCap₀ ≫ k) capConf₀
      ((Category.assoc _ _ _).trans ((congrArg (bCap₀ ≫ ·) hkq).trans sq₀.w))
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    isWeakEquivalence_of_isPullback_of_isPullback hk hkq sq₁ sq₀ (sq₁.lift_fst _ _ _)
      (sq₁.lift_snd _ _ _)
  have : Fibration capBase := HigherCat.fibration_of_isPullback sq₁
  refine rlp_monomorphisms_of_isWeakEquivalence (hψ.of_comp_left ?_)
  rw [← Category.assoc, sq₁.lift_snd]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1 (.of_rlp hcaps₀)

end Caps

/-- Caps at constant paths, before and after including configurations. -/
theorem constPathCaps_withPathsMap {Y₀ Conf₀ M K : SSet.{0}} (incl₀ : Conf₀ ⟶ Y₀)
    (β₀ : Y₀ ⟶ M) (κ : K ⟶ M) :
    pullback.map (incl₀ ≫ β₀) κ β₀ κ incl₀ (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ constPathCaps β₀ κ =
      pullback.map (incl₀ ≫ β₀) κ (withPathsMap incl₀ β₀ ≫ pathEndValue β₀) κ
          (withConstPaths (incl₀ ≫ β₀)) (𝟙 _) (𝟙 _)
          (by rw [withPathsMap_pathEndValue, withConstPaths_pathEndValue, Category.comp_id])
          (by simp) ≫
        pullback.map (withPathsMap incl₀ β₀ ≫ pathEndValue β₀) κ (pathEndValue β₀) κ
          (withPathsMap incl₀ β₀) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  have h : incl₀ ≫ withConstPaths β₀ = withConstPaths (incl₀ ≫ β₀) ≫ withPathsMap incl₀ β₀ := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp [withConstPaths, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [constPathCaps, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, pullback.lift_snd, Category.comp_id, h]

/-- The universal caps with paths over the object, at constant paths. -/
theorem universalOver_constPathCaps {N : ℕ} {C : NUpleSimplicialSpace.{0} N} {Q L : Diagram N}
    {Y₀ Conf₀ : SSet.{0}} {i : Q ⟶ L}
    {β₀ : Y₀ ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)} (incl₀ : Conf₀ ⟶ Y₀)
    (P : Set (SSet.π₀ (capped (pathEndValue β₀)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))) :
    universalOver incl₀ (SSet.mapπ₀ (constPathCaps β₀ (mapSpace.precomp i _)) ⁻¹' P) =
      SSet.mapπ₀ (pullback.map (incl₀ ≫ β₀) (mapSpace.precomp i _)
        (withPathsMap incl₀ β₀ ≫ pathEndValue β₀) (mapSpace.precomp i _)
        (withConstPaths (incl₀ ≫ β₀)) (𝟙 _) (𝟙 _)
        (by rw [withPathsMap_pathEndValue, withConstPaths_pathEndValue, Category.comp_id])
        (by simp)) ⁻¹' universalOver (withPathsMap incl₀ β₀) P := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [universalOver, Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
  exact iff_of_eq (congrArg (fun z ↦ SSet.π₀.mk z ∈ P) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (constPathCaps_withPathsMap incl₀ β₀ (mapSpace.precomp i _)) _) y))

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + (n + 1))} (w : Higher.Mark k n)
  {Q L : Diagram (k + (n + 1))} {T Y₀ : SSet.{0}} {i : Q ⟶ L} [Mono i] {ρ₀ : Y₀ ⟶ T}
  {β₀ : Y₀ ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)}
  {P : Set (SSet.π₀ (capped (pathEndValue β₀)
    (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))} {x : C.Obj}
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} {VBand Conf₀ ConfBand₀ : SSet.{0}}

/-- **Values from configurations with paths from their values.**  The configurations `Conf₀` over
the object, their values on the band and the universal caps are given at the values `β₀`; the
sections `v₀` have homotopies `h` from these values, and the configurations of the step are those
with paths. -/
def ofPathConfigurations [SSet.KanComplex T] [SSet.KanComplex (Band : SSet.{0})]
    (hC : IsTangleTarget k C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hevOrigin : EvOriginEquivalence k n)
    (v₀ : mapSpace (Higher.markedPart k n 0).toDiagram (Canon.InjectiveReplacement.obj C) ⟶
      sectionSpace ρ₀)
    (h : mapSpace (Higher.markedPart k n 0).toDiagram (Canon.InjectiveReplacement.obj C) ⟶
      (ihom T).obj (pathSpace (mapSpace Q (Canon.InjectiveReplacement.obj C))))
    (hw : v₀ ≫ sectionSpaceι ρ₀ ≫ (ihom T).map β₀ = h ≫ (ihom T).map (pathSpace.ev _ 0))
    {label₀ : Conf₀ ⟶ T} [Fibration label₀] (incl₀ : Conf₀ ⟶ Y₀) (hincl₀ : incl₀ ≫ ρ₀ = label₀)
    (sections₀ : constFibre (C := C) (pushout.inl _ _ ≫ Higher.regularAttachedPoint k n w) x ⟶
      sectionSpace label₀)
    (hsections₀ : sections₀ ≫ sectionSpaceMap incl₀ hincl₀ =
      constFibreι (pushout.inl _ _ ≫ Higher.regularAttachedPoint k n w) x ≫ v₀)
    (hBL : Band ≤ Lab) (hBD : Band ≤ Disc) (hcover : Lab ⊔ Disc = ⊤) (hinf : Lab ⊓ Disc ≤ Band)
    (hM : HigherCat.IsWeakEquivalence (toUnit M)) (proj : (Disc : SSet.{0}) ⟶ T)
    (hproj : Canon.IsWeakEquivalence proj)
    (labelRead : (Lab : SSet.{0}) ⟶ Descent.singularSpace (SlicedLabel 0 k n))
    (hlabelRead : Canon.IsWeakEquivalence labelRead)
    (origin : (Lab : SSet.{0}) _⦋0⦌) (hpos : labelRead.app _ origin = originVertex k n)
    {εBand : VBand ⟶ (Band : SSet.{0})}
    {bV : VBand ⟶ pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := k) (n := n) C x))
      (Descent.singPlanes (labelPlane 0 k n))) labelRead}
    (sqV : IsPullback εBand bV (SSet.Subcomplex.homOfLE hBL)
      (partValues (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead))
    {labelBand₀ : ConfBand₀ ⟶ (Band : SSet.{0})} {bConf₀ : ConfBand₀ ⟶ Conf₀}
    (sqConf₀ : IsPullback labelBand₀ bConf₀ (SSet.Subcomplex.homOfLE hBD ≫ proj) label₀)
    (toBand₀ : ConfBand₀ ⟶ VBand) [Fibration toBand₀] (hband₀ : toBand₀ ≫ εBand = labelBand₀)
    (hF₀ : Canon.IsWeakEquivalence
      (sectionSpaceRestrict sqConf₀ ≫ sectionSpaceMap toBand₀ hband₀))
    (hrestrict₀ : sections₀ ≫ sectionSpaceRestrict sqConf₀ ≫ sectionSpaceMap toBand₀ hband₀ =
      Higher.bottomLabelled w C x ≫
        partReading (truncatedBase (e := k) (n := n) C x) (labelPlane 0 k n) labelRead ≫
          sectionSpaceRestrict sqV)
    {CapBand₀ : SSet.{0}} {capLabel₀ : CapBand₀ ⟶ (Band : SSet.{0})}
    {bCap₀ : CapBand₀ ⟶ universalFamily (incl₀ ≫ β₀)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))
      (universalOver incl₀ (SSet.mapπ₀ (constPathCaps β₀ (mapSpace.precomp i _)) ⁻¹' P))}
    (sqCap₀ : IsPullback capLabel₀ bCap₀ (SSet.Subcomplex.homOfLE hBD ≫ proj)
      (familyLabel label₀ (incl₀ ≫ β₀) (mapSpace.precomp i _)
        (universalOver incl₀ (SSet.mapπ₀ (constPathCaps β₀ (mapSpace.precomp i _)) ⁻¹' P))))
    (capConf₀ : CapBand₀ ⟶ ConfBand₀) (hcapConf₀ : capConf₀ ≫ labelBand₀ = capLabel₀)
    (hcapConf₀' : capConf₀ ≫ bConf₀ = bCap₀ ≫ (componentsSubcomplex (capped (incl₀ ≫ β₀)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))
        (universalOver incl₀ (SSet.mapπ₀ (constPathCaps β₀ (mapSpace.precomp i _)) ⁻¹' P))).ι ≫
          pullback.fst _ _)
    (hcaps₀ : (MorphismProperty.monomorphisms SSet.{0}).rlp (capConf₀ ≫ toBand₀)) :
    RegularValues (Higher.regularAttachedPoint k n w) i (pathEndValue β₀) P
      (pathSection v₀ h hw) x := by
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 hK
  have := Canon.mapSpace.kanComplex (X := Q) hT.fibrant
  have := Canon.mapSpace.fibration_precomp i hT.fibrant
  let β₁ := incl₀ ≫ β₀
  let label := withPathsFst β₁ ≫ label₀
  let incl := withPathsMap incl₀ β₀
  have : SSet.KanComplex Conf₀ := isFibrant_of_fibration label₀
  have := fibration_withPaths_fst β₁
  have : Fibration label := inferInstanceAs (Fibration (_ ≫ _))
  have hincl : incl ≫ withPathsFst β₀ ≫ ρ₀ = label := by
    rw [withPathsMap_fst_assoc, hincl₀]
  let h₁ := constFibreι (pushout.inl _ _ ≫ Higher.regularAttachedPoint k n w) x ≫ h
  have hw₁ : sections₀ ≫ sectionSpaceι label₀ ≫ (ihom T).map β₁ =
      h₁ ≫ (ihom T).map (pathSpace.ev _ 0) := by
    rw [Functor.map_comp, ← sectionSpaceMap_ι_assoc incl₀ hincl₀, reassoc_of% hsections₀, hw,
      Category.assoc]
  let g := SSet.Subcomplex.homOfLE hBD ≫ proj
  let sqConf := IsPullback.of_hasPullback g label
  let bandFst : pullback g label ⟶ ConfBand₀ :=
    sqConf₀.lift (pullback.fst _ _) (pullback.snd _ _ ≫ withPathsFst β₁)
      (by rw [Category.assoc]; exact sqConf.w)
  have sqFst : IsPullback (pullback.snd g label) bandFst (withPathsFst β₁) bConf₀ := by
    refine IsPullback.of_bot ?_ (sqConf₀.lift_snd _ _ _).symm sqConf₀.flip
    rw [sqConf₀.lift_fst]
    exact sqConf.flip
  have hfst := MorphismProperty.of_isPullback sqFst (rlp_withPaths_fst β₁)
  have hbandFst : bandFst ≫ labelBand₀ = pullback.fst g label := sqConf₀.lift_fst _ _ _
  have hband : (bandFst ≫ toBand₀) ≫ εBand = pullback.fst g label := by
    rw [Category.assoc, hband₀, hbandFst]
  have hval : sectionSpaceRestrict sqConf ≫ sectionSpaceMap (bandFst ≫ toBand₀) hband =
      sectionSpaceMap (withPathsFst β₁) rfl ≫
        sectionSpaceRestrict sqConf₀ ≫ sectionSpaceMap toBand₀ hband₀ := by
    rw [← sectionSpaceMap_comp bandFst hbandFst toBand₀ hband₀, ← Category.assoc,
      ← Category.assoc, sectionSpaceMap_restrict sqConf sqConf₀ (withPathsFst β₁) rfl bandFst
        hbandFst (sqConf₀.lift_snd _ _ _)]
  let κ := mapSpace.precomp i (Canon.InjectiveReplacement.obj C)
  let P' := universalOver incl P
  let capG : pullback g (familyLabel label (incl ≫ pathEndValue β₀) κ P') ⟶ pullback g label :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ (componentsSubcomplex _ P').ι ≫ pullback.fst _ _)
      (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm))
  refine ofRegularTheories w hC hK hevOrigin incl hincl (pathSection sections₀ h₁ hw₁)
    (pathSection_withPathsMap v₀ h hw hincl₀ hsections₀ rfl hw₁) hBL hBD hcover hinf hM proj hproj
    labelRead hlabelRead origin hpos sqV sqConf (bandFst ≫ toBand₀) hband ?_ ?_
    (IsPullback.of_hasPullback g _) capG ?_ ?_ ?_
  · exact (congrArg Canon.IsWeakEquivalence hval).mpr ((Canon.IsWeakEquivalence.of_rlp
      (rlp_sectionSpaceMap _ rfl (rlp_withPaths_fst β₁))).comp hF₀)
  · exact (congrArg (pathSection sections₀ h₁ hw₁ ≫ ·) hval).trans
      ((pathSection_map_assoc sections₀ h₁ hw₁ _).trans hrestrict₀)
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _
  · refine (congrArg (fun φ ↦ (MorphismProperty.monomorphisms SSet.{0}).rlp φ)
      (Category.assoc capG bandFst toBand₀)).mp ?_
    refine rlp_capConf_withPaths (β := β₁) (β' := incl ≫ pathEndValue β₀) (κ := κ) (g := g)
      (label := label₀) (withPathsMap_pathEndValue incl₀ β₀) P'
      (universalOver_constPathCaps incl₀ P) sqConf₀ toBand₀
      sqCap₀ capConf₀ hcapConf₀ hcapConf₀' hcaps₀ (IsPullback.of_hasPullback g _)
      (capG ≫ bandFst) ?_ ?_
    · rw [Category.assoc, hbandFst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, sqConf₀.lift_snd]
      exact (pullback.lift_snd_assoc _ _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end TangleGeneral.RegularValues
