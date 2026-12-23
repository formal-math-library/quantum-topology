import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenStageKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDescent
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage

/-!
# Flattening and shrinking the new middle of the part at the births

On the new middle of the part at the births the families reached by the first map descend in their
straight parts, so the width, the magnification and the shift of a new leg are defined there.  The
images flattened and shrunk by them are formed stars, new in the middle, so for finitely many slope
classes the deformation keeps the new middle of the part.

## Main results

* `TangleGeneral.Higher.shrinkImage_birthNewMap_mem`: **the images stay in the new middle.**
* `TangleGeneral.Higher.hasBirthForm_shrinkStage`: the members of the deformation have the form.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d : SSet))
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The images stay in the new middle of the part at the births.** -/
theorem shrinkImage_birthNewMap_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    shrinkImage (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB S)
        (nonempty_foldStar_birthNewMap h hn hπ _ hB S) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB S)
        (descends_birthNewMap h hn hBP hπ _ hB S hall) flat hflat (markTwistAction k n) w z ∈
      (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d).obj L := by
  have hQ := isOpenCondition_isPairClass g j
  let r := birthNewMap h hn hπ hQ hB S
  let hfold := @nonempty_foldStar_birthNewMap _ _ _ _ _ _ _ _ _ _ _ h hn hπ hQ hB S
  let hcharts := @hasMemberCharts_birthNewMap _ _ _ _ _ _ _ _ _ _ _ h hn hπ hQ hB S
  have hdown := descends_birthNewMap h hn hBP hπ hQ hB S hall
  have hr := birthFirstMap_mem_newPart h hn hBP hπ hQ hB S
    ((SSet.Subcomplex.homOfLE inf_le_left).app L z) z.2.2
  have hmem := flattenedImage_mem_birthPart (j := j) (g := g) hπ r hfold hn hcharts
    (fun z s ↦ exists_memberChart_of_hasBirthForm _
      (hasBirthForm_birthFirstMap hπ hQ hB S hn _ s))
    (fun {_} z ↦ legMagnification r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).1)
    (fun {_} z y ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 y).le)
    (fun {_} z ↦ legShift r hfold hn hcharts hdown flat hflat z)
    (fun {_} z ↦ isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z) hB w z
  exact ⟨hmem, mem_newPart_flattenedImage h hn hBP hall r hfold hcharts _ _ _ _ _ w z hr.1 hmem
    (fun s _ ha _ ↦ exists_descends_legShift r hfold hn hcharts hdown flat hflat z s ha) hr.2⟩

variable (S' : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
  newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- **The members of the deformation have the form**, in particular at its end. -/
theorem hasBirthForm_shrinkStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S'.Data L) (s : ExtSimplex L.unop.len) :
    HasBirthForm p (IsPairClass g j) (simplexMembers
      ((S'.toSimplex ((shrinkStage (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB S)
        (nonempty_foldStar_birthNewMap h hn hπ _ hB S) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB S)
        (descends_birthNewMap h hn hBP hπ _ hB S hall) flat hflat (markTwistAction k n) S'
        fun w z ↦ shrinkImage_birthNewMap_mem h hn hBP hall hπ hB S flat hflat w z).deform
          w D)).1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len) s) := by
  rw [toSimplex_shrinkStage]
  exact hasBirthForm_flattenSqueezed _ _ hn _ _ _ _ hπ s
    (exists_memberChart_of_hasBirthForm _
      (hasBirthForm_birthFirstMap hπ (isOpenCondition_isPairClass g j) hB S hn _ s))

end TangleGeneral.Higher
