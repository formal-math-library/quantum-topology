import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMark

/-!
# Graphs of saddles with marks matched in a meet lie in its middle

In a meet of slope classes with unchanged coordinates among its matrices, a mark matched in the
meet is in particular matched with the scaled rows.  So its data are Morse data of the index, in
the middle of the step and outside the step before, and they are in every class of the meet.  So
the labelled graph of a saddle with such marks at its centres is in the class of one new point in
the middle of the meet.

## Main results

* `TangleGeneral.Higher.SaddleGraph.good_middleMeet_centre`: the values at the centres.
* `TangleGeneral.Higher.SaddleGraph.isBadAt_centre_of_isMeetMark`: they are new.
* `TangleGeneral.Higher.SaddleGraph.labelled_mem_morseChartSub_meet`: labelled graphs of saddles.
-/

open CategoryTheory Simplicial Opposite Matrix Set Canon.Bordism HigherBord HigherTangle
  CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ}
  (hone : ∃ i : a, g i = 1) {hj : j ≤ n}

section Centre

variable {l : ℕ} (Γ : SaddleGraph k n j l) (s : ExtSimplex l)
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
  {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
  (hU : ∀ q ∈ U, ∃ v, q.2 = Γ.point v s)
  (hw : ∃ β, IsMeetMark hj (fun i : a ↦ g i) β (Γ.hessianMatrix s)
    (Γ.planeMatrix s + Γ.tiltMatrix s) w)
include hone hw

/-- With unchanged coordinates a mark matched in the meet is matched with the scaled rows. -/
theorem exists_isMatchedMark_of_isMeetMark :
    ∃ β, IsMatchedMark hj (scaledRows hj w.2.2 (Γ.rowsMatrix hj s)) β (Γ.hessianMatrix s)
      (Γ.planeMatrix s + Γ.tiltMatrix s) w := by
  obtain ⟨i, hi⟩ := hone
  obtain ⟨β, hβ⟩ := hw
  exact ⟨β, Γ.lastRows_planeMatrix_add_tiltMatrix hj s ▸ hβ.isMatchedMark (i := i) hi⟩

include hU in
/-- **A mark matched in the meet at a centre is good for the middle of the meet.** -/
theorem good_middleMeet_centre : (middleMeet k n g j a).Good U e w := by
  refine ⟨fun f hf c hc hcrit ↦ ?_, Or.inr ⟨a, Finset.mem_singleton_self a, fun i hi ↦ ?_⟩⟩
  · refine isBeforeBirths_iff.2 (Or.inr ?_)
    exact CriticalData.IsMorse.congr
      (J := slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
        (criticalData c (slopeLabels w f))) rfl rfl (Γ.isMorse_and_isSlopeStep_centre hj s hU
          (Γ.exists_isMatchedMark_of_isMeetMark hone s hw) hf hc hcrit).1
  · exact Γ.good_slopeCondition_centre_of_isMeetMark s hU hw.choose_spec ⟨i, hi⟩

end Centre

section Labelled

variable {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (Γ : SaddleGraph k n j L.unop.len) {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
  (hI : Γ.toGraph.IsPlacedIn I)
  (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))))
  (hlab : ∀ p, (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (lab p)).toSubmodule =
    ((euclidVectorL (k + (n + 1))).comp (Γ.toGraph.tangentAt p)).rangeᗮ)
  (hc : IsCentredFamily (d := k + n) (Γ.toGraph.bordism hI) Γ.centre)
  (hw : ∀ p : Γ.toGraph.Points I, (fun i ↦ p.1.1 (Sum.inr i)) = Γ.centre p.1.2 →
    ∃ β, IsMeetMark hj (fun i : a ↦ g i) β (Γ.hessianMatrix p.1.2)
      (Γ.planeMatrix p.1.2 + Γ.tiltMatrix p.1.2) (lab p).1.1.2)
include hone hc hw

/-- **The values at the centres are outside the step of the filtration.** -/
theorem isBadAt_centre_of_isMeetMark (s : ExtSimplex L.unop.len) :
    IsBadAt (filtrationCondition k n j) (simplexMembers (Γ.toGraph.labelled hI lab hlab) s)
      (0, Γ.centre s) :=
  Γ.isBadAt_labelled_centre hj hI lab hlab hc
    (fun p hp ↦ Γ.exists_isMatchedMark_of_isMeetMark hone p.1.2 (hw p hp)) s

/-- **Labelled graphs of saddles with marks matched in the meet at the centres are in the class
of one new point in its middle.** -/
theorem labelled_mem_morseChartSub_meet :
    (morseChartSub (baseMap 0 k (n + 1)) (middleMeet k n g j a) (filtrationCondition k n j)
      j).Mem (K := K) (l := L) (Γ.toGraph.labelled hI lab hlab) :=
  IsCentredFamily.mem_morseChartSub (c := Γ.centre) hc
    (isGoodOffHorizontal_classCondition _ _)
    (fun h ↦ ⟨good_middleCondition_of_filtrationCondition h, slopeMeet_of_filtrationCondition h⟩)
    (fun s z hz ↦ Γ.good_middleMeet_centre hone s
      (fun q hq ↦ ⟨Γ.coord q.2 s, (Γ.mem_carrier_iff q.2 s).1 (mem_union_stableTuple.1 hq).2.2⟩)
      (by
        have he := (isTangFamily_simplexMembers _).mem_union hz
        rw [label_simplexMembers_of_mem _ he] at hz
        obtain rfl := Option.some_injective _ hz
        exact hw _ rfl))
    (Γ.isBadAt_centre_of_isMeetMark hone hI lab hlab hc hw)
    fun s ↦ Γ.hasMorsePatchOn_toGraph (hj.trans n.le_succ) I s _

end Labelled

end TangleGeneral.Higher.SaddleGraph

end
