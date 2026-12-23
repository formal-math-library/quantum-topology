import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotMark

/-!
# The marks at the centres of the families of a slot in a meet

Over the step of the filtration the values at the centres of the families of a slot in the middle
of a meet are new.  So where a saddle graph lifts to the family their data are Morse points of the
index in every slope class of the meet, and the marks are matched in the meet with some rows.

## Main results

* `TangleGeneral.Higher.SaddleGraph.exists_isMeetMark_slotMark`: **they are matched in the meet.**
-/

open CategoryTheory Opposite Matrix Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (middleMeet k n g j a).Good U e v}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **The marks at the centres of a family of a meet are matched** in it with some rows at a
saddle graph which lifts to the family. -/
theorem exists_isMeetMark_slotMark (hjn : j ≤ n) [Nonempty a] {L : SimplexCategoryᵒᵖ}
    (z : (morseSlot h₀ hle j t).obj L) (Γ : SaddleGraph k n j L.unop.len)
    {ρ : ExtSimplex L.unop.len → ℝ}
    {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len)}
    (h : Γ.IsLift (morseStepFamily h₀ hle j z.1).toPBordSimplex ρ near)
    (hc : Γ.centre = morseCentre h₀ hle j z.1) (s : ExtSimplex L.unop.len) :
    ∃ β, IsMeetMark hjn (fun i : a ↦ g i) β (Γ.hessianMatrix s)
      (Γ.planeMatrix s + Γ.tiltMatrix s) (slotMark h₀ hle (hjn.trans n.le_succ) t z s) := by
  obtain ⟨U, e, f, c, E, hgood, hf, hfc, hcrit, hn, hL, hH⟩ :=
    exists_centreData_slotMark t (hjn.trans n.le_succ) z Γ h hc s
  exact exists_isMeetMark hf hfc hL hH hjn (Γ.isMatchedForm_hessianMatrix hjn s).symm
    (Γ.coordMatrix_mul_tangent s)
    (CriticalData.IsMorse.congr (J := criticalData c (readLabels _ f)) rfl rfl
      (CriticalData.IsBeforeBirths.isMorse_of_not (hgood.1 f hf c hfc hcrit) hn))
    fun i ↦ slopeCondition_of_slopeMeet hgood.2 i.2 f hf c hfc hcrit

end TangleGeneral.Higher.SaddleGraph

end
