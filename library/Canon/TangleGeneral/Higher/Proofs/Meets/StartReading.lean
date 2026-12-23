import Canon.TangleGeneral.Higher.Proofs.Meets.Instance
import Canon.TangleGeneral.Higher.Proofs.Meets.MemberReading

/-!
# The starts of the long boxes of a meet read by scaled turns

The starts of the moving long boxes of a meet are values of a family of members with moving marks,
middle and new away from the earlier step.  So their scaled turns start at frames of the meet and
the reading of the middle at the births reads them by these turns.

## Main results

* `TangleGeneral.Higher.scaledTurns_mem_meetFrames`: the parameters lie in the meet.
* `TangleGeneral.Higher.meetMiddleReading_eq_scaledReadIn`: **the starts of the long boxes.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) {S : SSet.{0}} (E : MemberFamily k (m + 1) S)
  (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
  {a : Fin (k + (m + 2)) → SimplexCategory} {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) i, (J l i).spatial f = J l' i)
  {Y : Diagram (k + (m + 2))} {ρ : Y ⟶ HigherCat.representable.{0} a}
  (hplaced : E.IsPlacedOver J ρ) (η : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⟶ Y)
  {T : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1))}
  (hT : T = Functor.whiskerRight η (tensorRight S) ≫ movingMark (E.toTang hJ hplaced) μ)

include hone hT in
/-- **The scaled turns lie in the meet** when each start is middle and not in the earlier step. -/
theorem scaledTurns_mem_meetFrames
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), (birthMiddle p (isCentreCondition_mem
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).Mem
        ((T.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), u)))
    (hnew : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      ((T.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), u)))
    {L : SimplexCategoryᵒᵖ} (u : S.obj L) (x : ExtSimplex L.unop.len) :
    startDir (CapTurn.frames (E.scaledTurns μ u x)) ∈ meetFrames p fun i : s ↦ g i := by
  have hU : (newMarking (baseMap 0 k (m + 2))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1))).unmarked =
        markedPart k (m + 1) ((p : ℕ) + 1) := unmarked_newMarking_filtrationCondition _
  subst hT
  exact MemberFamily.scaledTurns_mem E μ
    (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i})
    (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))
    (fun z y hz ↦ mem_meetFrames_of_mem_birthMiddle hone z y hz) hJ hplaced
    (((η.app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _)), u))
    ⟨hmid L u, fun h ↦ hnew L u (hU ▸ h)⟩ x

include hT in
/-- **The starts of the long boxes are read by their scaled turns.** -/
theorem meetMiddleReading_eq_scaledReadIn
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (x : ExtSimplex L.unop.len),
      startDir (CapTurn.frames (E.scaledTurns μ u x)) ∈ meetFrames p fun i : s ↦ g i)
    (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S).obj d).obj l)
    (hz : (T.app d).app l z ∈
      (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
          IsStarMember d ⊓
        newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
            (baseMap 0 k (m + 2))))).mem_of_simplicial d).obj l) :
    (meetMiddleReading hone d).app l ⟨_, hz⟩ = (E.scaledReadIn μ
      (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) hmem).app l z.2 := by
  subst hT
  exact MemberFamily.readingIn_eq_scaledReadIn E μ
    (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i})
    (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))
    (fun z y hz ↦ mem_meetFrames_of_mem_birthMiddle hone z y hz) hJ hplaced hmem
    ((η.app d).app l z.1, z.2) rfl hz.2

end TangleGeneral.Higher

end
