import Canon.TangleGeneral.DimensionOne.Proofs.Base
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFamily
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalSections

/-!
# The value at a label on theories with caps in the universal components

A theory without critical points and a family of caps on the boundary that it prescribes at the
labels of the extrema give a section of capped configurations.  On the components of such pairs
whose sections take their values in the universal components the value at a label is a weak
equivalence, when the glued values are.

## Main definitions

* `TangleGeneral.DimensionOne.cappedTheories`, `cappedSection`: the pairs and their sections.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_value_of_values_components`: for values of
  sections of any kind, as in every dimension.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)
open TangleGeneral.Glued

noncomputable section

namespace TangleGeneral.DimensionOne

variable {T Y B K X : SSet.{0}} {ρ : Y ⟶ T}

/-- The theories with a family of caps on the boundary which they prescribe. -/
abbrev cappedTheories (v : X ⟶ sectionSpace ρ) (β : Y ⟶ B) (κ : K ⟶ B) : SSet.{0} :=
  pullback (v ≫ sectionSpaceι ρ ≫ (ihom T).map β) ((ihom T).map κ)

/-- The section of capped configurations of a theory with caps. -/
def cappedSection (v : X ⟶ sectionSpace ρ) (β : Y ⟶ B) (κ : K ⟶ B) :
    cappedTheories v β κ ⟶ sectionSpace (pullback.fst β κ ≫ ρ) :=
  (isPullback_sectionSpace (IsPullback.of_hasPullback β κ)
      (ρ := ρ) (π := pullback.fst β κ ≫ ρ) rfl).lift
    (pullback.fst _ _ ≫ v) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])

/-- The section of a theory with caps, as configurations. -/
@[reassoc]
theorem cappedSection_map (v : X ⟶ sectionSpace ρ) (β : Y ⟶ B) (κ : K ⟶ B) :
    cappedSection v β κ ≫ sectionSpaceMap (pullback.fst β κ) rfl = pullback.fst _ _ ≫ v :=
  IsPullback.lift_fst _ _ _ _

/-- The section of a theory with caps, as caps. -/
@[reassoc]
theorem cappedSection_caps (v : X ⟶ sectionSpace ρ) (β : Y ⟶ B) (κ : K ⟶ B) :
    cappedSection v β κ ≫ sectionSpaceι _ ≫ (ihom T).map (pullback.snd β κ) = pullback.snd _ _ :=
  IsPullback.lift_snd _ _ _ _

variable {E M : SSet.{0}} {p q : Y ⟶ E} {β : Y ⟶ B} {κ : K ⟶ B}

/-- **The value at a label on the universal components, for values of sections of any kind.**
Let the values of theories at the labels be a weak equivalence onto `M`, compatibly with values
`F` of their sections which are a trivial fibration, and let `g` be a weak equivalence on the pairs
of a point of `M` and a section of the universal family with the same values.  Then `g` is a weak
equivalence on the theories with caps whose sections are in the components `P`. -/
theorem isWeakEquivalence_value_of_values_components {N : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex M] [SSet.KanComplex N] [Fibration κ] (P : Set (SSet.π₀ (capped β κ)))
    {F : sectionSpace ρ ⟶ N} (hF : (MorphismProperty.monomorphisms SSet.{0}).rlp F)
    (v : X ⟶ sectionSpace ρ) (ev : X ⟶ M) (r : M ⟶ N) (w : v ≫ F = ev ≫ r)
    (hev : Canon.IsWeakEquivalence ev) {g : M ⟶ E}
    (hglue : Canon.IsWeakEquivalence (pullback.fst r
      (sectionSpaceMap (π := familyLabel ρ β κ P) (ρ := ρ)
        ((componentsSubcomplex (capped β κ) P).ι ≫ pullback.fst β κ) (Category.assoc _ _ _) ≫
          F) ≫ g)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex (cappedTheories v β κ)
      (SSet.mapπ₀ (cappedSection v β κ) ⁻¹' sectionClasses (pullback.fst β κ ≫ ρ) P)).ι ≫
        pullback.fst _ _ ≫ ev ≫ g) := by
  let ρQ := pullback.fst β κ ≫ ρ
  let ι := (componentsSubcomplex (capped β κ) P).ι
  let a : universalFamily β κ P ⟶ Y := ι ≫ pullback.fst β κ
  have := Canon.fibration_pullback_fst β κ
  have : Fibration ι := Canon.fibration_componentsSubcomplex_ι _ P
  have hW := isWeakEquivalence_value_of_values (a := a) (π := familyLabel ρ β κ P)
    (Category.assoc _ _ _) hF v ev r w hev (g := g) hglue
  let S := sectionClasses ρQ P
  let ψ := cappedSection v β κ
  let U := SSet.mapπ₀ ψ ⁻¹' S
  let ιU := (componentsSubcomplex (cappedTheories v β κ) U).ι
  obtain ⟨e, he⟩ := exists_iso_sectionSpace_components ρQ P
  let s := componentsLift S (ιU ≫ ψ) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex U z
  have hs : (s ≫ e.hom) ≫ sectionSpaceMap ι rfl = ιU ≫ ψ := by
    rw [Category.assoc, he, Canon.componentsLift_ι]
  have hm : sectionSpaceMap ι (ρ := ρQ) (π := familyLabel ρ β κ P) rfl ≫
      sectionSpaceMap (pullback.fst β κ) (ρ := ρ) rfl =
        sectionSpaceMap a (Category.assoc _ _ _) := by
    refine pullback.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc]
    change _ ≫ sectionSpaceMap _ _ ≫ sectionSpaceι ρ = _ ≫ sectionSpaceι ρ
    rw [sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, sectionSpaceMap_ι, ← Functor.map_comp]
  let φ : (componentsSubcomplex (cappedTheories v β κ) U : SSet.{0}) ⟶
      pullback (sectionSpaceMap a (Category.assoc _ _ _)) v :=
    pullback.lift (s ≫ e.hom) (ιU ≫ pullback.fst _ _) (by
      rw [← hm, ← Category.assoc (s ≫ e.hom), hs, Category.assoc, cappedSection_map,
        Category.assoc])
  let j : pullback (sectionSpaceMap a (Category.assoc _ _ _)) v ⟶ cappedTheories v β κ :=
    pullback.lift (pullback.snd _ _)
      (pullback.fst _ _ ≫ sectionSpaceMap ι rfl ≫ sectionSpaceι ρQ ≫
        (ihom T).map (pullback.snd β κ)) (by
      rw [← pullback.condition_assoc, ← hm]
      simp only [Category.assoc]
      refine congrArg (pullback.fst _ _ ≫ sectionSpaceMap ι rfl ≫ ·) ?_
      exact (isPullback_sectionSpace (IsPullback.of_hasPullback β κ) (ρ := ρ) rfl).w)
  have hj : j ≫ ψ = (pullback.fst _ _ ≫ e.inv) ≫ (componentsSubcomplex _ S).ι := by
    rw [← he, Category.assoc, e.inv_hom_id_assoc]
    refine (isPullback_sectionSpace (IsPullback.of_hasPullback β κ) (ρ := ρ) rfl).hom_ext ?_ ?_
    · rw [Category.assoc, cappedSection_map, pullback.lift_fst_assoc, Category.assoc, hm,
        pullback.condition]
    · rw [Category.assoc, Category.assoc, cappedSection_caps, pullback.lift_snd]
  let inv := componentsLift U j fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hj, NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex S _
  have hinv : inv ≫ ιU = j := Canon.componentsLift_ι _ _ _
  have hφι : φ ≫ j = ιU := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
        ← Category.assoc (s ≫ e.hom), hs, Category.assoc, cappedSection_caps]
  have : Mono (sectionSpaceMap ι (ρ := ρQ) (π := familyLabel ρ β κ P) rfl) := by
    rw [show sectionSpaceMap ι (ρ := ρQ) (π := familyLabel ρ β κ P) rfl =
      e.inv ≫ (componentsSubcomplex _ S).ι by rw [← he, e.inv_hom_id_assoc]]
    infer_instance
  have : IsIso φ := by
    refine ⟨inv, (cancel_mono ιU).1 ?_, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hinv, hφι, Category.id_comp]
    · refine (cancel_mono (sectionSpaceMap ι (ρ := ρQ) (π := familyLabel ρ β κ P) rfl)).1 ?_
      rw [Category.assoc inv, pullback.lift_fst, Category.assoc inv, hs, ← Category.assoc inv, hinv,
        hj, Category.assoc, ← he, e.inv_hom_id_assoc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hinv, pullback.lift_fst,
        Category.id_comp]
  have h := (Canon.IsWeakEquivalence.of_isIso φ).comp hW
  rwa [pullback.lift_snd_assoc, Category.assoc] at h

end TangleGeneral.DimensionOne
