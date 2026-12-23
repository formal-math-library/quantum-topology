import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignReading
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignValue

/-!
# The signed readings at the top axis

At the top axis the new points of a meet have turns starting in its frames and determinants of
the covectors which are not zero.  So a centred step in the middle of the meet is read by these
turns together with the signs of the determinants, which are the parameters with a sign.

## Main definitions

* `TangleGeneral.Higher.turnWithSign`: a turn of the meet with the sign of a nonzero value.
* `TangleGeneral.Higher.meetSignedReading`: **the signed reading of a centred step.**

## Main results

* `TangleGeneral.Higher.signedTurnValue_mem`: the values are nonzero over the frames of the meet.
-/

open CategoryTheory Simplicial Opposite Set CobordismGeneral HigherBord HigherTangle HigherCat
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- The turns starting at frames of the meet of the top axis with nonzero values. -/
abbrev signedTurns (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :
    Set (CapTurn k (n + 1) × ℝ) :=
  {q | startDir (CapTurn.frames q.1) ∈ meetFrames (Fin.last (n + 1)) g ∧ q.2 ≠ 0}

/-- **A turn of the meet with the sign of its value.** -/
def turnWithSign : C(signedTurns g,
    {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (n + 1)) g} ×
      Bool) :=
  ⟨fun q ↦ (⟨q.1.1, q.2.1⟩, signOf ⟨q.1.2, q.2.2⟩),
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (signOf.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩

variable {G₀ G : MarkCondition k (n + 1 + 1) (Mark k (n + 1))}
  (hone : ∃ i, g i = 1)
  (h₀ : ∀ {U e w},
    (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w →
      G₀.Good U e w)
  (hG : ∀ {U e w}, G.Good U e w →
    (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w ∧
      ∀ i, (slopeCondition k (n + 1) (g i) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).Good U e w)
  {W : Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
  (hW : W ≤ markedSub G (baseMap 0 k (n + 1 + 1)))

include hone h₀ hG hW

/-- **The values at new points** are nonzero over the frames of the meet. -/
theorem signedTurnValue_mem {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1 + 1)) G₀).Point z) (hz : W.Mem z) :
    (signedTurnValue G₀).value z x ∈ signedTurns g :=
  ⟨mem_meetFrames_meetTurnValue hone h₀ hG z x (hW z hz),
    covectorDet_ne_zero (fun {_ _ _} h ↦ h₀ h) z x
      fun s e w hw ↦ (hG (hW z hz s e w hw)).1⟩

/-- **The signed reading of a centred step** in the middle of a meet at the top axis. -/
def meetSignedReading (h : IsCentredStep (newMarking (baseMap 0 k (n + 1 + 1)) G₀) W)
    (K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      ({γ : CapTurn k (n + 1) //
        startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (n + 1)) g} × Bool) where
  app L := ↾fun z ↦ turnWithSign.comp (show C(ExtSimplex L.unop.len, signedTurns g) from
    (h.readingIn (A := signedTurns g) (signedTurnValue G₀)
      (fun z x hz ↦ signedTurnValue_mem hone h₀ hG hW z x hz) K).app L z)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg turnWithSign.comp (NatTrans.naturality_apply
      (h.readingIn (A := signedTurns g) (signedTurnValue G₀)
        (fun z x hz ↦ signedTurnValue_mem hone h₀ hG hW z x hz) K) f z)

end TangleGeneral.Higher
