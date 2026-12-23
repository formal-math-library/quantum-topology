import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotMark

/-!
# The turns at the centres of the families of a slot in a meet

A slot of the middle of a meet is read at the centres of its families: by the turns there, scaled
by the weights of their marks.  So the labelled graph of a saddle in the slot is read by the paths
of planes of its labels at the centres, scaled by the weights of their values.

## Main definitions

* `TangleGeneral.Higher.meetSlot p g s t`: the slots of the first cells.
* `TangleGeneral.Higher.slotTurnReading`: **the reading of a slot** of the first cells.

## Main results

* `TangleGeneral.Higher.slotMark_slotTurn_labelled`: the values at the centres of labelled graphs.
* `TangleGeneral.Higher.slotTurnReading_apply`: its values.
* `TangleGeneral.Higher.slotTurnReading_labelled`: **the values at labelled graphs of saddles.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex PathSpace)
open TangleGeneral.Generation (OffBoundary slotPart)
open TangleGeneral.Continuous

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- A centred family has one point with a horizontal tangent space in each member. -/
theorem IsCentredFamily.centre_unique {d n l : ℕ} {K : Fin (d + 1) → ℕ}
    {σ : PBordSimplex 0 n (d + 1) K l} {c c' : ExtSimplex l → Fin (d + 1) → ℝ}
    (h : IsCentredFamily σ c) (h' : IsCentredFamily σ c') (r : ExtSimplex l) : c' r = c r :=
  h.eq_of_horizontal _ (h'.mem r) (h'.horizontal r)

/-- **At a labelled graph of a saddle the value and the turn at a centre** are those of its label
there. -/
theorem slotMark_slotTurn_labelled {k n j : ℕ} {G G₀ : MarkCondition k (n + 1) (Mark k n)}
    (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
    (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hj : j ≤ n + 1)
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) K) {L : SimplexCategoryᵒᵖ}
    (z : (morseSlot h₀ hle j t).obj L) (r : ExtSimplex L.unop.len)
    (Γ : SaddleGraph k n j L.unop.len) {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    (hI : Γ.toGraph.IsPlacedIn I)
    (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))))
    (hlab : ∀ q, (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (lab q)).toSubmodule =
        ((euclidVectorL (k + (n + 1))).comp (Γ.toGraph.tangentAt q)).rangeᗮ)
    (hz : (z.1.1 : LabelledSimplex _ _ _) = Γ.toGraph.labelled hI lab hlab)
    (hc : IsCentredFamily (d := k + n) (Γ.toGraph.bordism hI) Γ.centre)
    {f : CapFrames k n} {w : Mark k n}
    (hw : ∀ q : Γ.toGraph.Points I, q.1.2 = r → (fun i ↦ q.1.1 (Sum.inr i)) = Γ.centre r →
      (lab q).1.1.2 = w ∧ ∀ τ, (lab q).1.2 τ = (CapFrames.plane f).1 τ) :
    slotMark h₀ hle hj t z r = w ∧ slotTurn h₀ hle t z r = CapFrames.plane f := by
  set σ := morseStepFamily h₀ hle j z.1 with hσ
  have hzσ : σ = Γ.toGraph.labelled hI lab hlab := hz
  set c := morseCentre h₀ hle j z.1 with hcdef
  have hce : c r = Γ.centre r := by
    refine hc.centre_unique ?_ r
    have e := isCentredFamily_morseCentre h₀ hle j z.1 hj
    rw [← hσ, hzσ] at e
    exact e
  have hlabel : ∀ (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
      (hx : x ∈ fibre σ.M r),
      (∀ i, x (Sum.inr i) = c r i) → (σ.label ⟨(x, r), hx⟩).1.1.2 = w ∧
        ∀ τ, (σ.label ⟨(x, r), hx⟩).1.2 τ = (CapFrames.plane f).1 τ := by
    clear_value σ
    subst hzσ
    exact fun x hx he ↦ hw ⟨(x, r), hx⟩ rfl (funext fun i ↦ (he i).trans (congrFun hce i))
  have he : euclidVectorL (k + (n + 1)) (c r) ∈ fibre σ.M r := by
    rw [← euclid_zero_eq_euclidVectorL]
    exact euclid_mem_fibre ((isCentredFamily_morseCentre _ _ _ z.1 hj).mem r)
  refine ⟨(hlabel _ _ fun i ↦ rfl).1, Subtype.ext (ContinuousMap.ext fun τ ↦ ?_)⟩
  refine (congrArg (fun γ : CapTurn k n ↦ γ.1 τ) (CapTurn.plane_frames _)).symm.trans ?_
  exact (path_label_slotTurn _ _ t z r he τ).symm.trans ((hlabel _ he fun _ ↦ rfl).2 τ)

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K)

/-- The step of the filtration lies in the middle of a meet. -/
theorem good_middleMeet_of_filtrationCondition {n j : ℕ}
    {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ} {U e v}
    (h : (filtrationCondition k n j).Good U e v) : (middleMeet k n g j a).Good U e v :=
  ⟨good_middleCondition_of_filtrationCondition h, slopeMeet_of_filtrationCondition h⟩

variable (p g s) in
/-- The slot of the families in the middle of the meet with aligned Morse charts. -/
abbrev meetSlot : SSet.{0} :=
  morseSlot (π := baseMap 0 k (m + 2)) (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
    (isGoodOffHorizontal_classCondition _ _)
    (good_middleMeet_of_filtrationCondition (g := g) (a := s)) ((p : ℕ) + 1) t

/-- **The reading of a slot of the first cells in a meet** by scaled turns. -/
abbrev slotTurnReading :
    (meetSlot p g s t : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop
        {γ : CapTurn k (m + 1) //
          startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i} :=
  (slotPart (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial
    (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).slotMap t).ι ≫
    meetTurnReading (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s)
      (g := fun i : s ↦ g i) hone id
      (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
      (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s))
      (PointMarking.onePointSub_le _) K

variable {L : SimplexCategoryᵒᵖ}
  (z : (meetSlot p g s t).obj L)
  (hj : (p : ℕ) + 1 ≤ m + 2) (r : ExtSimplex L.unop.len)

/-- **A slot is read by its turns scaled by the weights at the centres.** -/
theorem slotTurnReading_apply :
    ((show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) //
        startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) from
      (slotTurnReading hone t).app L z) r).1 =
      normalTurn ((slotMark (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
          (isGoodOffHorizontal_classCondition _ _)
          (good_middleMeet_of_filtrationCondition (g := g) (a := s)) hj t z r).2.2,
        slotTurn (G₀ := filtrationCondition k (m + 1) ((p : ℕ) + 1))
          (isGoodOffHorizontal_classCondition _ _)
          (good_middleMeet_of_filtrationCondition (g := g) (a := s)) t z r) :=
  rfl

/-- **The value at a labelled graph of a saddle**: the path of planes of the label at its centre,
scaled by the weights of the value there. -/
theorem slotTurnReading_labelled (Γ : SaddleGraph k (m + 1) ((p : ℕ) + 1) L.unop.len)
    {I : ∀ i, IntSimplex (K.unop i).len L.unop.len} (hI : Γ.toGraph.IsPlacedIn I)
    (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))))
    (hlab : ∀ q,
      (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))) (lab q)).toSubmodule =
        ((euclidVectorL (k + (m + 2))).comp (Γ.toGraph.tangentAt q)).rangeᗮ)
    (hz : (z.1.1 : LabelledSimplex _ _ _) = Γ.toGraph.labelled hI lab hlab)
    (hc : IsCentredFamily (d := k + (m + 1)) (Γ.toGraph.bordism hI) Γ.centre)
    {f : CapFrames k (m + 1)} {w : Mark k (m + 1)}
    (hw : ∀ q : Γ.toGraph.Points I, q.1.2 = r → (fun i ↦ q.1.1 (Sum.inr i)) = Γ.centre r →
      (lab q).1.1.2 = w ∧ ∀ τ, (lab q).1.2 τ = (CapFrames.plane f).1 τ) :
    ((show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) //
        startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) from
      (slotTurnReading hone t).app L z) r).1 =
      normalTurn (w.2.2, CapFrames.plane f) := by
  have hj : (p : ℕ) + 1 ≤ m + 2 := p.isLt
  rw [slotTurnReading_apply hone t z hj]
  obtain ⟨hmark, hturn⟩ := slotMark_slotTurn_labelled _ _ hj t z r Γ hI lab hlab hz hc hw
  exact congrArg normalTurn (Prod.ext (congrArg (fun w : Mark k (m + 1) ↦ w.2.2) hmark) hturn)

end TangleGeneral.Higher

end
