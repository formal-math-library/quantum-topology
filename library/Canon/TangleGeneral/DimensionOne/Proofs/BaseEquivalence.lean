import Canon.TangleGeneral.DimensionOne.Proofs.BasePairs
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ColourValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.LabelSides
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.RegularValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.SectionValues
import Canon.TangleGeneral.Glued.Proofs.Discs

/-!
# The base of the tangles of dimension one

Curves without horizontal points prescribe sections of configurations over the turns, and their
values at the labels glue with the two sides.  So restriction to the framed point is a weak
equivalence on the pairs of such a curve and a family of minima whose capped configurations lie in
chosen components, as soon as over each object these components have either value as a trivial
fibration.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_pairs_configurations`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherBord HigherTangle
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (Diagram)
open TangleGeneral.Glued
open TangleGeneral.Generation (regularCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))}

/-- The boundary of the cell of the framed point. -/
abbrev pointCellι (k : ℕ) :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) k) ⟶
      HigherCat.representable.{0} (HigherCat.cellIndex (k + (0 + 1)) k) :=
  HigherCat.representableBoundaryι (HigherCat.cellIndex (k + (0 + 1)) k)

/-- The empty tangles include in those with the framed point attached. -/
instance mono_regularAttachedPoint_inl :
    Mono (pushout.inl (HigherCat.representableBoundaryι (HigherCat.cellIndex (k + 1) k) ≫
        HigherCat.representable.desc (Tang.pointIntervals k 1))
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (k + 1) k))) :=
  mono_of_mono_fac (pushout.inl_desc (Tang.empty 0 k 1)
    (HigherCat.representable.desc (Tang.point 0 k 1)) (Tang.cellBoundary_point 0 k 1).symm)

/-- The configurations with caps over an object, among all. -/
abbrev cappedConfigurationsι {A L : Diagram (k + (0 + 1))} (i : A ⟶ L)
    (β : turns k ⊗ configurations k (Canon.InjectiveReplacement.obj C) ⟶
      mapSpace A (Canon.InjectiveReplacement.obj C)) (x : C.Obj) :
    capped (turns k ◁ pullback.fst _ (Pointed.constPoint _ C x) ≫ β :
        turns k ⊗ pointedConfigurations (timedEmpty (basePlanes k Bool)) x ⟶ _)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ⟶
    capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) :=
  pullback.map _ _ _ _ (turns k ◁ pullback.fst _ _) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The chosen components, among the configurations with caps over an object. -/
abbrev componentsOver {A L : Diagram (k + (0 + 1))} (i : A ⟶ L)
    (β : turns k ⊗ configurations k (Canon.InjectiveReplacement.obj C) ⟶
      mapSpace A (Canon.InjectiveReplacement.obj C)) (x : C.Obj)
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))))) :=
  SSet.mapπ₀ (cappedConfigurationsι i β x) ⁻¹' P

/-- The value of a configuration over an object in one colour. -/
abbrev configValue (x : C.Obj) (b : Bool) :
    turns k ⊗ pointedConfigurations (timedEmpty (basePlanes k Bool)) x ⟶
      constFibre (pointCellι k) x :=
  snd _ _ ≫ configToColours (timedEmpty (basePlanes k Bool)) x ≫
    colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b

variable (hS : HigherCat.IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))

include hS hK in
/-- **The base.** -/
theorem isWeakEquivalence_pairs_configurations {A L : Diagram (k + (0 + 1))} (i : A ⟶ L) [Mono i]
    (vR : A ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram)
    {β : turns k ⊗ configurations k (Canon.InjectiveReplacement.obj C) ⟶
      mapSpace A (Canon.InjectiveReplacement.obj C)}
    (hv : configSection (markedSlices k) (Canon.InjectiveReplacement.obj C) ≫
        sectionSpaceι _ ≫ (ihom (turns k)).map β =
      mapSpace.precomp vR _ ≫ (Local.tensorMapIso A _ (turns k)).hom)
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))
    (hp : ∀ x : C.Obj, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel (fst _ _) _ _ (componentsOver i β x P))
        (familyFst (configValue x true) _ _ (componentsOver i β x P))))
    (hq : ∀ x : C.Obj, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel (fst _ _) _ _ (componentsOver i β x P))
        (familySnd (configValue x false) _ _ (componentsOver i β x P)))) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
        sectionClasses (pullback.fst β (mapSpace.precomp i _) ≫ fst _ _) P)).ι ≫
      pullback.fst _ _ ≫ mapSpace.precomp (regularAttachedPoint k)
        (Canon.InjectiveReplacement.obj C)) := by
  have hT := Local.isTarget_replacement hS hK
  have : Mono (Functor.whiskerRight i (tensorRight (turns k))) := Local.mono_whiskerRight _ _
  have hε : KeepsBase (markedSlices k) (timedEmpty (basePlanes k Bool)) (curveBase k) := by
    have h := keepsBase_timedEmpty (markedSlices k)
    rwa [timedEmpty_markedSlices, Category.id_comp] at h
  refine isWeakEquivalence_pairs_of_strictFibres vR (Functor.whiskerRight i (tensorRight (turns k)))
    hK (fun d ↦ IntN.isWeakEquivalence_toUnit _ d) (regularAttachedPoint k) _ fun x ↦ ?_
  have := kanComplex_constFibre x hK (pointCellι k)
  have : ∀ X : SSet.{0}, SSet.KanComplex ((ihom X).obj (constFibre (pointCellι k) x)) :=
    fun X ↦ inferInstance
  let M := (ihom (endSidePart (k := k) true : SSet.{0})).obj (constFibre (pointCellι k) x) ⊗
    (ihom (endSidePart (k := k) false : SSet.{0})).obj (constFibre (pointCellι k) x)
  have : SSet.KanComplex M := HigherCat.kanComplex_tensor _ _
  have := fibration_of_rlp (hp x)
  have := fibration_of_rlp (hq x)
  refine isWeakEquivalence_strictPairs hK hv P x _ (whiskerLeft_fst _ _)
    (pointedConfigSection_map x hε) (rlp_configurations_values x hT (rlp_timedColours C x hS hK))
    (curveValues C x ≫ sideValues k _) (turnValues k _) ?_
    ((isWeakEquivalence_curveValues C x hS hK).comp (isWeakEquivalence_lift_pre_sideLabel _))
    (g := fst _ _ ≫ SSet.evalAt _ (Sides.baseVertex (Generation.upward 0 k))) ?_
    (isWeakEquivalence_pullback_turnValues _ _ _
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (.of_rlp (hp x)))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (.of_rlp (hq x))) _)
  · rw [Category.assoc, sideValues_turnValues]
    exact pointedConfigSection_values x hε timedEmpty_markedSlices
  · rw [Category.assoc, sideValues_evalAt]
    exact curveValues_evVertex C x

end TangleGeneral.DimensionOne
