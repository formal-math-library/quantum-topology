import Canon.TangleGeneral.Assembly.Proofs.LaterMarked
import Canon.TangleGeneral.Assembly.Proofs.StepInstance
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Chain
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Diagram

/-!
# The pairs of the steps from aligned meets

Every meet of slope classes is twisted by shears onto the meets of the products of its matrices
with transvections.  So when the meets with the identity attach pairs restricted from one family,
the slope classes give the cover of the first step with pairs over the unit data of the pairs of
the step, and the later steps change no maps into a target.

## Main results

* `TangleGeneral.Higher.exists_classes_hasPairs_stepOldCells`: **the cover of the first step.**
* `TangleGeneral.Higher.isWeakEquivalence_precomp_of_alignedPairs`: **the later steps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Local (Diagram Sub classesOver pointClasses)
open TangleGeneral.Values (shape cubeUnitClasses)
open TangleGeneral.Continuous (MarkCondition markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ}

variable {C : Diagram (k + (m + 1 + 1))} (hC : IsTangleTarget k C)

/-- **The cover of the first step with pairs on its meets.** -/
theorem exists_classes_hasPairs_stepOldCells {v : Mark k (m + 1)}
    (hv : ReadsRows (0 : Fin (m + 2)) v) (hu : HasAlignedPairs (stepOldCells hv)) :
    ∃ (classes : ℕ → MarkCondition k (m + 1 + 1) (Mark k (m + 1)))
      (hscale : ∀ l, (classes l).scale = (filtrationCondition k (m + 1) 1).scale),
      (∀ l, (classes l).IsOpenCondition) ∧
      (∀ l U e u, (classes l).Good U e u → (filtrationCondition k (m + 1) 2).Good U e u) ∧
      (filtrationCondition k (m + 1) 2).IsCoveredBy classes ∧
      ∀ t : Finset ℕ, t.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1))
        (classesOver _ (stepOldCells hv)
          (pointClasses _ (unitClasses hC) (pairParameters k (0 : Fin (m + 2)))))
        (markedSub_le_joinMeet (baseMap 0 k (m + 1 + 1)) hscale {t}) := by
  obtain ⟨g, hg, hcov⟩ := exists_slopeClasses k (m + 1)
  refine ⟨fun i ↦ slopeCondition k (m + 1) (g i) 1, fun _ ↦ rfl,
    fun i ↦ isOpenCondition_slopeCondition (g i) 1,
    fun _ _ _ _ ↦ slopeCondition_le_filtrationCondition, hcov 1, fun t h ↦ ?_⟩
  have := hasPairs_slopeMeet_of_normalised hC hg
    (isNormalisable_of_shears hC fun g _ v t ↦ nonempty_twistOver_transvection g v t) hu t h
  rwa [Set.iInter_const] at this

/-- **The later steps change no maps into a target** when above each axis after the first the
aligned meets attach pairs restricted from one family with forced members. -/
theorem isWeakEquivalence_precomp_of_alignedPairs
    (h : ∀ p : Fin (m + 2), 1 ≤ (p : ℕ) →
      ∃ (B₁ : SSet.{0}) (u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
        (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
      (∀ a : B₁ _⦋0⦌, ∃ (a' : B₁ _⦋0⦌) (w : (shape (cubeOld (k + m))).toDiagram ⟶
          (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
        SSet.π₀.mk a' = SSet.π₀.mk a ∧
        mapSpace.ofHom w = (Local.member _ _ B₁).app (op ⦋0⦌) (a', mapSpace.ofHom u₁) ∧
        classesOver (Canon.InjectiveReplacement.obj C) w
          (cubeUnitClasses (j := k + m)
            (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1) = Set.univ) ∧
      HasAlignedPairs u₁)
    (l : ℕ) (h₂ : 2 ≤ l) (hl : l < m + 1 + 2) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ))
      (Canon.InjectiveReplacement.obj C)) :=
  isWeakEquivalence_precomp_of_slopeSteps hC
    (hasPairs_later_of_forced hC fun p hp ↦
      ⟨isNormalisable_of_shears hC fun g _ v t ↦ nonempty_twistOver_transvection g v t, h p hp⟩)
    l h₂ hl

end TangleGeneral.Higher

end
