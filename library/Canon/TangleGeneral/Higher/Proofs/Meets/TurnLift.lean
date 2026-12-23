import Canon.TangleGeneral.Higher.Proofs.Birth.TurnLift
import Canon.TangleGeneral.Higher.Proofs.Meets.Param

/-!
# Natural frames along the turns of a meet

The lifts of turns onto the rows with smooth starting planes change only the bases of the starting
planes, and the frames of a meet do not see such changes.  So the turns from the planes of a meet
with smooth starting planes lift naturally to its parameters, over the lifts onto the rows.

## Main definitions

* `TangleGeneral.Higher.meetTurnSet`: the turns from planes of a meet with smooth starting planes.
* `TangleGeneral.Higher.meetTurnLift`: **their natural lifts** to the parameters of the meet.

## Main results

* `TangleGeneral.Higher.plane_meetTurnLift`: the planes of a lift are those of its turn.
-/

open CategoryTheory Opposite HigherBord HigherTangle HigherCat
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} (p : Fin (n + 2))
  (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)

/-- The turns from the planes of a meet lie over the rows. -/
def meetRowTurns :
    C({γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g},
      RowTurns k (n + 1) p) :=
  ⟨fun γ ↦ ⟨γ.1, γ.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- **The families of turns from planes of a meet with smooth starting planes.** -/
abbrev meetTurnSet :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g} : SSet.{0}) :=
  Generation.smoothPart ((startProjection k (n + 1) p).comp (meetRowTurns p g))

/-- They lie over those onto the rows. -/
def meetTurnInclusion : (meetTurnSet p g : SSet.{0}) ⟶ (rowTurnSet k (n + 1) p : SSet.{0}) where
  app L := ↾fun x ↦ ⟨((meetRowTurns p g).comp (show C(ExtSimplex L.unop.len, _) from x.1) :
    C(ExtSimplex L.unop.len, RowTurns k (n + 1) p)), x.2⟩
  naturality _ _ _ := rfl

variable {p g} {L : SimplexCategoryᵒᵖ}

/-- The starts of the lifts are frames of the meet. -/
theorem startDir_liftPath_mem_meetFrames (x : (meetTurnSet p g : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) :
    startDir (liftPath ((meetTurnInclusion p g).app L x) s) ∈ meetFrames p g :=
  (startDir_nearPaths_mem_iff (fun _ _ hC ↦ mem_meetFrames_comp_iff hC)
    (liftPair ((meetTurnInclusion p g).app L x) s)).2
      ((show C(ExtSimplex L.unop.len, _) from x.1) s).2

variable (p g) in
/-- **The natural lifts of the turns from planes of a meet** to its parameters. -/
def meetTurnLift : (meetTurnSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(⟨fun s ↦ ⟨liftPath ((meetTurnInclusion p g).app L x) s,
      startDir_liftPath_mem_meetFrames x s⟩,
      (liftPath ((meetTurnInclusion p g).app L x)).continuous.subtype_mk _⟩ :
        C(ExtSimplex L.unop.len, {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g})),
    ((turnLift k (n + 1) p).app L ((meetTurnInclusion p g).app L x)).2⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    ContinuousMap.ext fun s ↦ Subtype.ext <|
      liftPath_map ((meetTurnInclusion p g).app _ x) φ s

/-- **The planes of a lift are those of its turn.** -/
theorem plane_meetTurnLift (x : (meetTurnSet p g : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    CapFrames.plane ((show C(ExtSimplex L.unop.len,
        {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}) from
        ((meetTurnLift p g).app L x).1) s).1 =
      ((show C(ExtSimplex L.unop.len,
        {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g}) from x.1) s).1 :=
  plane_liftPath ((meetTurnInclusion p g).app L x) s

end TangleGeneral.Higher

end
