import Canon.TangleGeneral.Assembly.Proofs.Relative
import Canon.TangleGeneral.Local.Proofs.Families
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Theories

/-!
# One point suffices, as a local map

The empty configurations with the point at the origin of each colour attached along the boundary
of the cell include locally in all coloured configurations.

## Main results

* `TangleGeneral.DimensionZero.isLocal_stageOne`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open TangleGeneral.Local

noncomputable section

namespace TangleGeneral.DimensionZero

variable (X : Type) [TopologicalSpace X] (d : ℕ)

/-- **The empty configurations and the points at the origin suffice.** -/
theorem isLocal_stageOne : IsLocal (pushout.desc (emptyColoured X d) (colouredPointMap X d)
    (boundary_colouredPointMap X d).symm) := by
  have := mono_whiskerRight (representableBoundaryι.{0} (cellIndex d d)) (colourSpace X)
  let e₀ := Sub.lift (emptyColoured X d) (colouredFewSub X d 0) (mem_emptyColoured X d)
  let j₁ := Sub.homOfLE (colouredFewSub_zero_le (X := X) (d := d))
  let c := Sub.lift (cellTimesMap X d) (colouredFewSub X d 1) mem_cellTimesMap
  have sq := isPushout_stageOne (X := X) (d := d)
  let a := Sub.lift ((Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).ι ≫
    cellTimesMap X d) (colouredFewSub X d 0) fun z => z.2
  have wa : toPointDiagram _ ≫ e₀ = boundaryColours X d ≫ a := by
    rw [← IsIso.eq_comp_inv]
    exact toPointDiagram_unique _ _ _
  have w : toPointDiagram _ ≫ e₀ ≫ j₁ =
      Functor.whiskerRight (representableBoundaryι.{0} (cellIndex d d))
        (tensorRight (colourSpace X)) ≫ cellColours X d ≫ c := by
    rw [← Category.assoc, wa, Category.assoc, sq.w, ← Category.assoc, boundaryColours_ι,
      Category.assoc]
  let s := pushout.desc (e₀ ≫ j₁) (cellColours X d ≫ c) w
  have hs : IsLocal s := IsLocal.pushout_map (IsPushout.of_hasPushout _ _) sq
    (p := boundaryColours X d) (q := e₀) (r := cellColours X d) wa (boundaryColours_ι X d).symm
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
    (isLocal_of_levelwise fun K => (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_boundaryColours_app X d K))
    (isLocal_of_isIso _)
    (isLocal_of_levelwise fun K => (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_cellColours_app X d K))
  convert hs.comp (isLocal_colouredFewSub_ι X d) using 1
  apply pushout.hom_ext
  · rw [pushout.inl_desc, ← Category.assoc, pushout.inl_desc]
    rfl
  · rw [pushout.inr_desc, ← Category.assoc, pushout.inr_desc]
    rfl

end TangleGeneral.DimensionZero
