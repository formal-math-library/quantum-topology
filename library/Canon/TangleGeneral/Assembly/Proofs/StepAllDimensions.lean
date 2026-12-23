import Canon.TangleGeneral.Assembly.Proofs.InputsCaps
import Canon.TangleGeneral.Assembly.Proofs.InputsLater
import Canon.TangleGeneral.Assembly.Proofs.InputsPairs
import Canon.TangleGeneral.Assembly.Proofs.StepBandBoundary
import Canon.TangleGeneral.Assembly.Proofs.StepCapDiscsValues
import Canon.TangleGeneral.Assembly.Proofs.StepCornerReading
import Canon.TangleGeneral.Assembly.Proofs.StepInstance
import Canon.TangleGeneral.Assembly.Proofs.StepPairsMeets
import Canon.TangleGeneral.CodimensionZero.Proofs.Induction
import Canon.TangleGeneral.DimensionOne.Proofs.AlignedForcing
import Canon.TangleGeneral.DimensionOne.Proofs.OriginForcing
import Canon.TangleGeneral.Higher.Proofs.Pairs.MarkSlide
import Canon.TangleGeneral.Values.Proofs.BaseStep.SphereBase

/-!
# The tangle hypothesis in every dimension from the exports of the steps

Over the frames of caps the members of the straightened boundary lie on the band, the discs on
it give values over every object, slope classes of matrices cover every step and the pairs have
births and mirrored births with one corner, which the cut members read.  So a step is given by
aligned pairs on the meets with the identity, restricted from the births at the standard marks and
from those with either sign at the top axis, and caps on the band.  These steps, which may use the
invariant of the boundary spheres, and dimension one give the pointed form in every dimension of
a positive codimension, and codimension zero is known.

## Main results

* `TangleGeneral.Higher.nonempty_stepInputs_capFrames`: **a step.**
* `TangleGeneral.Higher.nonempty_stepInputs_rowMarks`: **a step at the standard marks.**
* `TangleGeneral.Higher.evOriginEquivalence_of_alignedPairs`: **every dimension from the aligned
  pairs and the caps on the band.**
* `TangleGeneral.Higher.evOriginEquivalence_of_capSteps`,
  `TangleGeneral.Higher.evOriginEquivalence_of_forall_capSteps`: **every dimension.**
* `TangleGeneral.Higher.isWeakEquivalence_evOrigin_of_capSteps`,
  `TangleGeneral.Higher.isWeakEquivalence_evalAt_point_of_capSteps`: the two evaluations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner)
open Canon (mapSpace)
open TangleGeneral.Local (classesOver toPairs)
open TangleGeneral.DimensionOne (classesBelow pairsSection signedFamily)
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Generation (cubeOld_le_region)
open TangleGeneral.Values (shape plane cubeReading cubeFaces_pairOld_le)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ}

/-- **A step at the frames of caps.**  Aligned pairs, those with forced members above the first
axis, and caps on the band over every object, whatever the glued readings of the corners, give the
exports of the step. -/
theorem nonempty_stepInputs_capFrames
    {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} (hC : IsTangleTarget k C)
    (hev : EvOriginEquivalence k (m + 1))
    {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v)
    (hpairs : HasAlignedPairs (stepOldCells hv))
    (hforced : ∀ p : Fin (m + 2), 1 ≤ (p : ℕ) →
      ∃ (B₁ : SSet.{0}) (u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
        (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
      (∀ a : B₁ _⦋0⦌, ∃ (a' : B₁ _⦋0⦌) (w : (shape (cubeOld (k + m))).toDiagram ⟶
          (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
        SSet.π₀.mk a' = SSet.π₀.mk a ∧
        mapSpace.ofHom w = (Local.member _ _ B₁).app (op ⦋0⦌) (a', mapSpace.ofHom u₁) ∧
        classesOver (Canon.InjectiveReplacement.obj C) w (unitClasses hC) = Set.univ) ∧
      HasAlignedPairs u₁)
    (hcaps : ∀ r, IsStepGlueReading (C := C) r → ∀ y : C.Obj,
      (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes C y
          (Glued.bandPart_le_discPart _ _) (capDiscsProj k (m + 1))
          (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1)))
          (capBoundaryMembers k (m + 1))
          (classesBelow (pullback.snd (pairLabel (k := k) (0 : Fin (m + 2))) _)
            (unitCorners hC r)) ≫
        timedBandValues (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
          capBandLabel (fun _ ↦ rfl) C y (Glued.bandPart_le_labPart _ _)
          (Glued.bandPart_le_discPart _ _) (capDiscsProj k (m + 1)) (capLabelRead k (m + 1))
          (capBandIso k (m + 1)) (capBandIso_proj k (m + 1)) homOfLE_capLabelRead)) :
    Nonempty (StepInputs isAttached_capTop hC) := by
  have := mono_inl_regularAttachedPoint (zeroMark k (m + 1))
  obtain ⟨classes, hscale, hopen, hle, hcov, hmeets⟩ :=
    exists_classes_hasPairs_stepOldCells hC hv hpairs
  refine (exists_reading_pairLabel_capFrames hC hv).elim fun r h ↦ ?_
  refine nonempty_stepInputs_smoothFrameSet _ hC (capBoundaryMembers k (m + 1)) _
    (capBoundaryMembers_receive (zeroMark k (m + 1)))
    (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))) (fun _ ↦ rfl)
    (ι₁_straightBoundary · (zeroMark k (m + 1))) hv r h.1 classes hscale hopen hle hcov hmeets
    (flippedBirthCells (Glued.withPathsFst (shearedFrames (0 : Fin (m + 2)))) (Nat.zero_le m) hv)
    (exists_birth_and_mirroredBirth (Glued.withPathsFst (shearedFrames (k := k) (0 : Fin (m + 2))))
      v rfl (Nat.zero_le m) hv)
    (isWeakEquivalence_precomp_of_alignedPairs hC hforced)
    (nonempty_regularValues_capDiscs _ (capBoundaryMembers k (m + 1)) C _ (zeroMark k (m + 1))
      (capBoundaryMembers_receive (zeroMark k (m + 1)))
      (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))) (fun _ ↦ rfl) hC hev
      (hcaps r h.2))

/-- **A step at the standard marks.**  When the meets with the identity have aligned pairs
restricted from the births at the standard marks, below the top axis, and from those with either
sign at it, and glued readings give caps on the band over every object, there is a step. -/
theorem nonempty_stepInputs_rowMarks {j : ℕ}
    {C : NUpleSimplicialSpace.{0} (j + 1 + (m + 1 + 1))} (hC : IsTangleTarget (j + 1) C)
    (hev : EvOriginEquivalence (j + 1) (m + 1))
    (hpairs : ∀ (p : Fin (m + 2)) (hp : (p : ℕ) ≤ m), HasAlignedPairs
      (birthOldCells (k := j + 1) (n := m) (𝟙 _) (cubeOld_le_region (j + 1 + m)) hp
        (readsRows_rowCovectors p ⟨1, Matrix.PosDef.one⟩ 0)))
    (htop : HasAlignedPairs (signedOldCells (k := j + 1) (n := m)
      (⟨1, Matrix.PosDef.one⟩ : InnerProduct (j + 1 + (m + 2)))
      (𝟙 (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0}))
      (cubeOld_le_region (j + 1 + m))))
    (hcaps : ∀ r, IsStepGlueReading (C := C) r → ∀ y : C.Obj,
      (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps (k := j + 1) (n := m + 1) (smoothFrameSet (j + 1) (m + 1)).ι capBandPlanes C y
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (j + 1) (m + 1))
          (representableBoundaryι (cellIndex (j + 1 + (m + 1) + 1) (j + 1 + (m + 1) + 1)))
          (capBoundaryMembers (j + 1) (m + 1))
          (classesBelow (pullback.snd (pairLabel (k := j + 1) (0 : Fin (m + 2))) _)
            (unitCorners hC r)) ≫
        timedBandValues (k := j + 1) (n := m + 1) (smoothFrameSet (j + 1) (m + 1)).ι capBandPlanes
          capBandLabel (fun _ ↦ rfl) C y (Glued.bandPart_le_labPart _ _)
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (j + 1) (m + 1))
          (capLabelRead (j + 1) (m + 1)) (capBandIso (j + 1) (m + 1))
          (capBandIso_proj (j + 1) (m + 1)) homOfLE_capLabelRead)) :
    Nonempty (StepInputs isAttached_capTop hC) :=
  nonempty_stepInputs_capFrames hC hev (readsRows_rowCovectors 0 ⟨1, Matrix.PosDef.one⟩ 0)
    (hasAlignedPairs_stepOldCells (hpairs 0 (Nat.zero_le m)))
    (exists_forcedFamily_later hC (cubeOld_le_region _) (rowMark (j + 1) m)
      (fun p _ ↦ readsRows_rowCovectors p _ _) ⟨1, Matrix.PosDef.one⟩
      (fun p hp _ ↦ hpairs p hp) htop) hcaps

variable {c : ℕ} (hone : EvOriginEquivalence (c + 1) 1)
  (hsteps : ∀ m, (∀ j, j ≤ m + 1 → EvOriginEquivalence (c + 1) j) →
    (∀ j, j ≤ m → Values.SphereCaps c j) →
      ∀ (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (hC : IsTangleTarget (c + 1) C),
        Nonempty (StepInputs isAttached_capTop hC))

include hone hsteps in
/-- **The pointed form in every dimension** of a positive codimension, from dimension one and
the steps, which may use the invariant of the boundary spheres. -/
theorem evOriginEquivalence_of_capSteps (n : ℕ) : EvOriginEquivalence (c + 1) n :=
  evOriginEquivalence_of_stepInputs hone
    (fun _ ↦ isAttached_capTop) (Values.SphereCaps c)
    (fun m hev _ _ ↦ Values.sphereCaps c m hev) (fun m hev _ hq ↦ hsteps m hev hq) n

include hone hsteps in
/-- **Evaluation at the origin for complete targets with adjoints.** -/
theorem isWeakEquivalence_evOrigin_of_capSteps (n : ℕ)
    {C : NUpleSimplicialSpace.{0} (c + 1 + n)} (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C)
    (x : C.Obj) : HigherCat.IsWeakEquivalence (evOrigin (c + 1) n C x) :=
  (evOriginEquivalence_of_capSteps hone hsteps n).evOrigin hC hA x

include hone hsteps in
/-- **Evaluation at the framed point for monoidal targets with duals and adjoints.** -/
theorem isWeakEquivalence_evalAt_point_of_capSteps (n : ℕ)
    {X : NUpleSimplicialSpace.{0} (c + 1 + n)} (hX : IsKMonoidal (c + 1) 0 X)
    (hd : AdmitsAdjoints (c + 1) X)
    (ha : ∀ j : ℕ, c + 1 < j → j < c + 1 + n → AdmitsAdjoints j X) (x : X.Obj) :
    HigherCat.IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 (c + 1) n) X x
      (op fun i : Fin (c + 1 + n) => if (i : ℕ) < c + 1 then ⦋1⦌ else ⦋0⦌)
      (Tang.point 0 (c + 1) n)) :=
  (evOriginEquivalence_of_capSteps hone hsteps n).evalAt_point hX hd ha x

/-- **Every codimension and dimension**, codimension zero being known. -/
theorem evOriginEquivalence_of_forall_capSteps
    (hone : ∀ c, EvOriginEquivalence (c + 1) 1)
    (hsteps : ∀ c m, (∀ j, j ≤ m + 1 → EvOriginEquivalence (c + 1) j) →
      (∀ j, j ≤ m → Values.SphereCaps c j) →
        ∀ (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (hC : IsTangleTarget (c + 1) C),
          Nonempty (StepInputs isAttached_capTop hC)) :
    ∀ k n, EvOriginEquivalence k n := fun k n ↦
  match k with
  | 0 => evOriginEquivalence_codimensionZero n
  | c + 1 => evOriginEquivalence_of_capSteps (hone c) (hsteps c) n

/-- **Dimension one** in every positive codimension. -/
theorem evOriginEquivalence_dimensionOne (c : ℕ) : EvOriginEquivalence (c + 1) 1 := fun C hC x ↦ by
  obtain ⟨φ, hφ, hcorner⟩ := DimensionOne.exists_reading_with_forcingData hC
  exact DimensionOne.isWeakEquivalence_evOrigin_of_forcingData hC φ hφ hcorner x

/-- **Every codimension and dimension from the aligned pairs and the caps on the band**: the pairs
restricted from the births at the standard marks and from those with either sign at the top axis,
and for glued readings caps whose values are a trivial fibration. -/
theorem evOriginEquivalence_of_alignedPairs
    (hpairs : ∀ c m (p : Fin (m + 2)) (hp : (p : ℕ) ≤ m), HasAlignedPairs
      (birthOldCells (k := c + 1) (n := m) (𝟙 _) (cubeOld_le_region (c + 1 + m)) hp
        (readsRows_rowCovectors p ⟨1, Matrix.PosDef.one⟩ 0)))
    (htop : ∀ c m, HasAlignedPairs (signedOldCells (k := c + 1) (n := m)
      (⟨1, Matrix.PosDef.one⟩ : InnerProduct (c + 1 + (m + 2)))
      (𝟙 (rowFrameSet (c + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0}))
      (cubeOld_le_region (c + 1 + m))))
    (hcaps : ∀ c m, (∀ j, j ≤ m + 1 → EvOriginEquivalence (c + 1) j) →
      (∀ j, j ≤ m → Values.SphereCaps c j) →
      ∀ (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (hC : IsTangleTarget (c + 1) C),
      ∀ r, IsStepGlueReading (C := C) r → ∀ y : C.Obj,
      (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes C y
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (c + 1) (m + 1))
          (representableBoundaryι (cellIndex (c + 1 + (m + 1) + 1) (c + 1 + (m + 1) + 1)))
          (capBoundaryMembers (c + 1) (m + 1))
          (classesBelow (pullback.snd (pairLabel (k := c + 1) (0 : Fin (m + 2))) _)
            (unitCorners hC r)) ≫
        timedBandValues (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
          capBandLabel (fun _ ↦ rfl) C y (Glued.bandPart_le_labPart _ _)
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (c + 1) (m + 1))
          (capLabelRead (c + 1) (m + 1)) (capBandIso (c + 1) (m + 1))
          (capBandIso_proj (c + 1) (m + 1)) homOfLE_capLabelRead)) :
    ∀ k n, EvOriginEquivalence k n :=
  evOriginEquivalence_of_forall_capSteps evOriginEquivalence_dimensionOne fun c m hev hq C hC ↦
    nonempty_stepInputs_rowMarks hC (hev _ le_rfl) (hpairs c m) (htop c m) (hcaps c m hev hq C hC)

end TangleGeneral.Higher

end
