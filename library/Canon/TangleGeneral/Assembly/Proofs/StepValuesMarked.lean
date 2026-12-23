import Canon.TangleGeneral.Assembly.Proofs.Step
import Canon.TangleGeneral.DimensionZero.Proofs.Induction
import Canon.TangleGeneral.Assembly.Proofs.StepBase
import Canon.TangleGeneral.Assembly.Proofs.StepBottom
import Canon.TangleGeneral.Assembly.Proofs.StepValuesConfigurations
import Canon.TangleGeneral.Generation.Proofs.Pair.Families
import Canon.TangleGeneral.Higher.Proofs.Cover.Steps
import Canon.TangleGeneral.Higher.Proofs.PairCover

/-!
# Values on the marked generators from the exports of a step

From dimension two on, values on the generators of marked tangles exist in a target as soon as
the first step of pairs is covered by open classes with pairs on their finite meets and with
births, the later steps change no maps, and over every object the maps without critical points
have values for the configurations of caps whose lifts to the first pairs have unit data.

## Main definitions

* `TangleGeneral.Higher.StepInputs`: the exports of a step in a target.

## Main results

* `TangleGeneral.Higher.StepInputs.values`: values on the marked generators.
* `TangleGeneral.Higher.evOriginEquivalence_of_stepInputs`: every dimension, from dimension one,
  the exports of the steps above and an invariant which these may use.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairRegion)
open CobordismGeneral.Generation (cubeOld cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open Canon (mapSpace)
open TangleGeneral.Local (Sub classesOver pointClasses toPairs)
open TangleGeneral.Generation (IsAttached cellWith cellBoundaryWith cellBoundaryWithι
  cubeOld_le_region)
open TangleGeneral.Glued (sectionSpace sectionSpaceι)
open TangleGeneral.DimensionOne (capped classesBelow pairsSection sectionClasses signedFamily)
open TangleGeneral.Values (shape shapeMap plane cubeReading cubeUnitClasses IsBirth
  IsMirroredBirth shiftedCorner regionCorner sectionsThrough)
open TangleGeneral.Continuous (MarkCondition markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ}

/-- The old data of a pair with a unit in the plane, in a target in dimension `m + 2`. -/
abbrev unitClasses {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} (hC : IsTangleTarget k C) :
    Set (SSet.π₀ (mapSpace (shape (cubeOld (k + m))).toDiagram
      (Canon.InjectiveReplacement.obj C))) :=
  cubeUnitClasses (j := k + m) (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1

variable {T : SSet.{0}} {b : cellBoundaryWith (k + (m + 1)) T ⟶ (markedPart k (m + 1) 0).toDiagram}
  {c : cellWith (k + (m + 1)) T ⟶ (markedPart k (m + 1) 1).toDiagram}

/-- **The exports of a step**, seen from a target: what the configurations, the pairs, the births
and the values without critical points of dimension `m + 2` give. -/
structure StepInputs (h : IsAttached (cellBoundaryWithι (k + (m + 1)) T) b c
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))))
    {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} (hC : IsTangleTarget k C) where
  /-- The configurations over the labels of the caps. -/
  configurations : SSet.{0}
  /-- They form a Kan complex. -/
  kanComplex_configurations : SSet.KanComplex configurations
  /-- Their labels. -/
  label : configurations ⟶ T
  /-- The boundaries of the caps on them. -/
  boundary : configurations ⟶ mapSpace
    (representableBoundary (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1)))
    (Canon.InjectiveReplacement.obj C)
  /-- The maps without critical points prescribe sections of them. -/
  sections : mapSpace (markedPart k (m + 1) 0).toDiagram (Canon.InjectiveReplacement.obj C) ⟶
    sectionSpace label
  /-- On the boundaries of the caps these are the maps. -/
  sections_boundary : sections ≫ sectionSpaceι label ≫ (ihom T).map boundary =
    mapSpace.precomp b (Canon.InjectiveReplacement.obj C) ≫ (Local.tensorMapIso _ _ T).hom
  /-- The classes of the first pairs. -/
  index : Type
  /-- Their parameters. -/
  parameters : index → SSet.{0}
  /-- Over the labels of the caps. -/
  parameterLabel : ∀ i, parameters i ⟶ T
  /-- By fibrations. -/
  fibration_parameterLabel : ∀ i, Fibration (parameterLabel i)
  /-- The old data of the pairs. -/
  old : ∀ i, (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (parameters i) ⟶
    (markedPart k (m + 1) 1).toDiagram
  /-- The lifts of configurations with caps whose old data have units. -/
  unitConfigurations : ∀ i, Set (SSet.π₀ (pullback (parameterLabel i)
    (pullback.fst boundary (mapSpace.precomp (representableBoundaryι _)
      (Canon.InjectiveReplacement.obj C)) ≫ label) : SSet.{0}))
  /-- Old data with units are exactly the maps with all their lifts among these. -/
  classesOver_old : ∀ i, classesOver _ (old i) (pointClasses _ (unitClasses hC) (parameters i)) =
    sectionsThrough (signedFamily (parameterLabel i) (pairsSection _ sections_boundary)
      (toPairs (Canon.InjectiveReplacement.obj C) h.comm)) (unitConfigurations i)
  /-- The open classes which cover the first step. -/
  classes : ℕ → MarkCondition k (m + 1 + 1) (Mark k (m + 1))
  /-- Their values follow scales as those of the filtration. -/
  scale_classes : ∀ l, (classes l).scale = (filtrationCondition k (m + 1) 1).scale
  /-- They are open. -/
  isOpenCondition_classes : ∀ l, (classes l).IsOpenCondition
  /-- They lie in the step. -/
  classes_le : ∀ l U e v, (classes l).Good U e v →
    (filtrationCondition k (m + 1) 2).Good U e v
  /-- They cover it. -/
  isCoveredBy_classes : (filtrationCondition k (m + 1) 2).IsCoveredBy classes
  /-- Each finite meet has pairs, up to equivalences under the first part. -/
  hasPairs : ∀ s : Finset ℕ, s.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1))
    (⋂ i, classesOver _ (old i) (pointClasses _ (unitClasses hC) (parameters i)))
    (markedSub_le_joinMeet (baseMap 0 k (m + 1 + 1)) scale_classes {s})
  /-- The births. -/
  birth : ∀ i, (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (parameters i) ⟶
    (markedPart k (m + 1) 2).toDiagram
  /-- The mirrored births. -/
  mirroredBirth : ∀ i, (shape (cubeFaces (k + m) mirrorRegion)).toDiagram ⋙
    tensorRight (parameters i) ⟶ (markedPart k (m + 1) 2).toDiagram
  /-- The old data of the births. -/
  old_birth : ∀ i,
    Functor.whiskerRight (shapeMap (cubeOld_le_region (k + m))) (tensorRight (parameters i)) ≫
        birth i =
      old i ≫ Sub.homOfLE (monotone_markedPart (Nat.le_succ 1))
  /-- Their members are births and mirrored births with one corner up to paths. -/
  isBirth : ∀ i, ∀ a : (parameters i) _⦋0⦌,
    ∃ (v : (shape pairRegion).toDiagram ⟶ plane (k + m) (markedPart k (m + 1) 2).toDiagram)
      (v' : (shape mirrorRegion).toDiagram ⟶ plane (k + m) (markedPart k (m + 1) 2).toDiagram),
      mapSpace.ofHom v =
          (cubeReading (k + m) (s := pairRegion) (S := cubeRegion (k + m)) le_rfl _).app _
            ((Local.member _ _ (parameters i)).app (op ⦋0⦌) (a, mapSpace.ofHom (birth i))) ∧
        mapSpace.ofHom v' =
          (cubeReading (k + m) (S := cubeFaces (k + m) mirrorRegion) le_rfl _).app _
            ((Local.member _ _ (parameters i)).app (op ⦋0⦌)
              (a, mapSpace.ofHom (mirroredBirth i))) ∧
        IsBirth v ∧ IsMirroredBirth v' ∧
          SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ v')) =
            SSet.π₀.mk (regionCorner (mapSpace.ofHom v))
  /-- The later steps do not change the maps. -/
  later : ∀ l, 2 ≤ l → l < m + 1 + 2 → Canon.IsWeakEquivalence
    (mapSpace.precomp (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ))
      (Canon.InjectiveReplacement.obj C))
  /-- Over every object, values for the configurations with caps all of whose lifts have unit
  data. -/
  regularValues : ∀ x : C.Obj, Nonempty (RegularValues
    (regularAttachedPoint k (m + 1) (zeroMark k (m + 1)))
    (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) boundary
    (⋂ i, classesBelow (pullback.snd (parameterLabel i) _) (unitConfigurations i)) sections x)

/-- **Values on the marked generators from the exports of a step.** -/
theorem StepInputs.values {h : IsAttached (cellBoundaryWithι (k + (m + 1)) T) b c
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1)))}
    {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} {hC : IsTangleTarget k C}
    (d : StepInputs h hC) :
    ∃ P, (markedGenerators h).Values (Canon.InjectiveReplacement.obj C) P := by
  have hK : ∀ x, SSet.KanComplex (C.obj x) := fun x ↦ hC.kanComplex x.unop
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 hK
  have := d.kanComplex_configurations
  have := d.fibration_parameterLabel
  have := Canon.mapSpace.fibration_precomp
    (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) hT.fibrant
  have := Canon.fibration_pullback_fst d.boundary (mapSpace.precomp
    (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) _)
  have : SSet.KanComplex (capped d.boundary (mapSpace.precomp
      (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1)))
        (Canon.InjectiveReplacement.obj C)) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst d.boundary _)
  let P := ⋂ i, classesBelow (pullback.snd (d.parameterLabel i) _) (d.unitConfigurations i)
  let q := pairsSection (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1)))
    d.sections_boundary
  let γ := toPairs (Canon.InjectiveReplacement.obj C) h.comm
  have hP : ⋂ i, classesOver _ (d.old i) (pointClasses _ (unitClasses hC) (d.parameters i)) =
      SSet.mapπ₀ γ ⁻¹' (SSet.mapπ₀ q ⁻¹' sectionClasses _ P) := by
    simp only [d.classesOver_old]
    exact subset_antisymm
      (iInter_sectionsThrough_subset_preimage_sectionClasses q γ P d.parameterLabel subset_rfl)
      (Set.subset_iInter fun i ↦ preimage_sectionClasses_subset_sectionsThrough q γ P _
        ((Set.preimage_mono (Set.iInter_subset _ i)).trans
          (DimensionOne.preimage_classesBelow_subset _ _)))
  have := mono_inl_regularAttachedPoint (zeroMark k (m + 1))
  have := mono_of_mono (pushout.inl _ _) (regularAttachedPoint k (m + 1) (zeroMark k (m + 1)))
  exact ⟨SSet.mapπ₀ q ⁻¹' sectionClasses _ P,
    { extends_second := Continuous.extendsOver_of_classes d.scale_classes
        (isOpenCondition_filtrationCondition k (m + 1) 1) d.isOpenCondition_classes
        (isOpenCondition_filtrationCondition k (m + 1) 2) (fun _ _ _ ↦ filtrationCondition_mono)
        d.classes_le d.isCoveredBy_classes hT le_rfl
        fun s hs ↦ (hP ▸ d.hasPairs s hs : HasPairs _ _ _ _).extendsOver
      forced := mem_classesOver_of_birthFamilies (j := k + m) hC (Nat.le_add_right k (m + 1))
        (cubeOld_le_region (k + m)) d.old d.birth d.mirroredBirth d.old_birth d.isBirth hP.le
      later := d.later
      base := isWeakEquivalence_base_of_regularValues
        (regularAttachedPoint k (m + 1) (zeroMark k (m + 1))) b _ hK
        (fun x ↦ IntN.isWeakEquivalence_toUnit _ x) d.sections_boundary
        fun x ↦ (d.regularValues x).some }⟩

/-- **The pointed form in every dimension** from dimension one, the attachments of the caps above
it and the exports of their steps.  These may use the pointed form and the invariant of the
generators in the dimensions below, and any property of each dimension following from these and
from itself below. -/
theorem evOriginEquivalence_of_stepInputs {k : ℕ} (hone : EvOriginEquivalence k 1)
    {S : ℕ → SSet.{0}}
    {b : ∀ m, cellBoundaryWith (k + (m + 1)) (S m) ⟶ (markedPart k (m + 1) 0).toDiagram}
    {c : ∀ m, cellWith (k + (m + 1)) (S m) ⟶ (markedPart k (m + 1) 1).toDiagram}
    (hcap : ∀ m, IsAttached (cellBoundaryWithι (k + (m + 1)) (S m)) (b m) (c m)
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))))
    (Q : ℕ → Prop)
    (hQ : ∀ m, (∀ j, j ≤ m + 1 → EvOriginEquivalence k j) →
      (∀ j, j < m → (markedGenerators (hcap j)).Theories) → (∀ j, j < m → Q j) → Q m)
    (hsteps : ∀ m, (∀ j, j ≤ m + 1 → EvOriginEquivalence k j) →
      (∀ j, j < m → (markedGenerators (hcap j)).Theories) → (∀ j, j ≤ m → Q j) →
      ∀ (C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))) (hC : IsTangleTarget k C),
        Nonempty (StepInputs (hcap m) hC))
    (n : ℕ) : EvOriginEquivalence k n := by
  refine (?_ : EvOriginEquivalence k n ∧
    ∀ m, m + 2 = n → (markedGenerators (hcap m)).Theories).1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨evOriginEquivalence_dimensionZero k, by omega⟩
    | 1 => exact ⟨hone, by omega⟩
    | m + 2 =>
      have hev : ∀ j, j ≤ m + 1 → EvOriginEquivalence k j := fun j hj ↦ (ih j (by omega)).1
      have hth : ∀ j, j < m → (markedGenerators (hcap j)).Theories :=
        fun j hj ↦ (ih (j + 2) (by omega)).2 j rfl
      have hq : ∀ j, j ≤ m → Q j := by
        intro j hj
        induction j using Nat.strong_induction_on with
        | _ j ih' =>
          exact hQ j (fun i hi ↦ hev i (by omega)) (fun i hi ↦ hth i (by omega))
            fun i hi ↦ ih' i hi (by omega)
      have h := Generators.theories_of_values
        fun C hC ↦ (hsteps m hev hth hq C hC).elim StepInputs.values
      exact ⟨h.1, fun m' hm' ↦ by obtain rfl : m' = m := (by omega); exact h⟩

end TangleGeneral.Higher

end
