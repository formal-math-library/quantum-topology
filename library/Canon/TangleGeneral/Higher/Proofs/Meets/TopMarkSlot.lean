import Canon.TangleGeneral.Higher.Proofs.Meets.FirstCells
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopThin

/-!
# The marks of the top index at saddles in a meet

At the top index the saddles have negative Hessians, the only negative projection is the identity
and only the fold slopes ask anything.  So the data at a critical point are Morse data in every
slope class of a meet exactly when the mark fits the tangent frame.  Hence the graphs of saddles
with such marks at their centres are in the class of one new point in the middle of the meet, and
the marks at the centres of the families of that class are such marks.

## Main results

* `TangleGeneral.Higher.isTopMark_of_isMorse`, `IsTopMark.isMorse`, `IsTopMark.isFoldSlope`:
  the data and the marks.
* `TangleGeneral.Higher.SaddleGraph.good_middleMeet_centre_of_isTopMark`: the values at centres.
* `TangleGeneral.Higher.SaddleGraph.labelled_mem_morseChartSub_top`: labelled graphs of saddles.
* `TangleGeneral.Higher.SaddleGraph.isTopMark_slotMark`: **the marks of the families of a slot.**
-/

open CategoryTheory Simplicial Opposite Matrix Set Canon.Bordism HigherBord HigherTangle
  CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open CobordismGeneral.Generation (rowDir)

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A negative projection of full rank is the identity. -/
theorem eq_one_of_isNegativeProjection_card {m : ℕ} {H P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsNegativeProjection H m P) : P = 1 := by
  refine (sub_eq_zero.1 (eq_zero_of_trace_eq_zero (E := 1 - P) ?_ ?_ ?_)).symm
  · rw [transpose_sub, transpose_one, hP.transpose_eq]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.mul_self, sub_self,
      sub_zero]
  · rw [trace_sub, trace_one, hP.trace_eq, Fintype.card_fin, sub_self]

section Data

variable {U : Set (Canon.Bordism.Ambient (n + 2))} {x : Canon.Bordism.Ambient (n + 2)}
  {f : Fin (n + 2) → Canon.Bordism.Ambient (n + 2)}
  {c : (Fin (n + 2) → ℝ) → Canon.Bordism.Ambient (n + 2)} {w : Mark k (n + 1)}

/-- The values of the covectors on a frame are those read as labels. -/
theorem covectorValues_frameMap (w : Mark k (n + 1))
    (f : Fin (n + 2) → Canon.Bordism.Ambient (n + 2)) :
    covectorValues w (frameMap fun i ↦ coordVector (k := k) (f i)) =
      Matrix.of (readLabels w f) := by
  ext a i
  simp [covectorValues, readLabels, frameMap_apply, Pi.single_apply, ite_smul]

/-- The pairing of the top index where the untimed covector vanishes is that of the scaled
frame. -/
theorem morsePairing_slopeData_top (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    {u : Fin (n + 2) → ℝ}
    (hu : (covectorValues w (frameMap fun i ↦ coordVector (k := k) (f i)) *ᵥ u) 0 = 0) :
    (slopeData g (criticalData c (slopeLabels w f))).morsePairing le_rfl 1 u =
      ∑ a : Fin (n + 1), (g *ᵥ markFrame w (frameMap fun i ↦ coordVector (k := k) (f i)) u)
          (Fin.natAdd k a) *
        (covectorValues w (frameMap fun i ↦ coordVector (k := k) (f i)) *ᵥ u) a.succ := by
  rw [covectorValues_frameMap] at hu ⊢
  rw [CriticalData.morsePairing, Fin.sum_univ_succ]
  simp only [one_mulVec]
  rw [show (slopeData g (criticalData c (slopeLabels w f))).label
      ((0 : Fin (n + 2)).castLE le_rfl) ⬝ᵥ u = 0 from hu, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg₂ (· * ·) ?_ rfl
  have hd : (rowDir a.succ : Fin (n + 1 + 1)) = a.castSucc :=
    Fin.ext (by simp only [Generation.val_rowDir, Fin.val_succ, Fin.val_castSucc]; omega)
  have hF : markFrame w (frameMap fun i ↦ coordVector (k := k) (f i)) u =
      ∑ b, u b • normalFrame w.2.2 f b := by
    show horizontal k (n + 1) (weightScale 1 w.2.2 (frameMap _ u)) = _
    rw [frameMap_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul]
    exact congrArg (u b • horizontal k (n + 1) ·) (funext fun r ↦ by simp)
  show frameMap (rowVectors g (normalFrame w.2.2 f)) u (rowDir a.succ) = _
  rw [hd, hF, frameMap_apply, mulVec_sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [rowVectors, mulVec_smul]

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hc : IsFrameChart U x f c)
include hc

/-- **Morse data of the top index with the fold slopes give a mark of the meet.** -/
theorem isTopMark_of_isMorse
    (hm : (criticalData c (readLabels w f)).IsMorse (n + 2))
    (hs : ∀ i, (slopeData (g i) (criticalData c (slopeLabels w f))).IsFoldSlope (n + 1)) :
    IsTopMark g w (frameMap fun i ↦ coordVector (k := k) (f i)) := by
  have hreg := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels w f)
  obtain ⟨_, M, hM, hneg, -, hlin⟩ := (CriticalData.isMorse_iff hreg).1 hm
  obtain rfl := eq_one_of_isNegativeProjection_card hM
  simp only [one_mulVec] at hlin
  refine ⟨?_, fun i u hu hu₀ ↦ ?_⟩
  · rw [covectorValues_frameMap]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hlin)).ne_zero
  · rw [← morsePairing_slopeData_top (c := c) (g i) hu₀]
    refine ((hs i) le_rfl n.succ_pos 1 hM).1 u hu
      ((hreg.hessian_eq u u).trans_le (hneg u (one_mulVec u) hu).le) fun r hr ↦ ?_
    obtain rfl : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [covectorValues_frameMap] at hu₀
    rw [one_mulVec]
    exact hu₀

variable (hneg : ∀ u, u ≠ 0 → (criticalData c (readLabels w f)).hessian u u < 0)
  (h : IsTopMark g w (frameMap fun i ↦ coordVector (k := k) (f i)))
include hneg h

/-- Such a mark gives Morse data of the top index where the Hessian is negative. -/
theorem IsTopMark.isMorse : (criticalData c (readLabels w f)).IsMorse (n + 2) := by
  have hreg := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels w f)
  have hnon : ∀ u, u ⬝ᵥ (criticalData c (readLabels w f)).hessianMatrix *ᵥ u ≤ 0 := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hreg.hessian_eq u u ▸ hneg u hu).le
  refine (CriticalData.isMorse_iff hreg).2 ⟨le_rfl, 1, ⟨transpose_one, Matrix.one_mul 1, by simp,
    by simp; ring, fun u ↦ by simpa using hnon u, fun u ↦ by simp⟩,
    fun u _ hu ↦ hreg.hessian_eq u u ▸ hneg u hu,
    fun u hu hu0 ↦ absurd (by simpa using hu) hu0, ?_⟩
  simp only [one_mulVec]
  have hd := h.det_ne_zero
  rw [covectorValues_frameMap] at hd
  exact linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hd.isUnit)

omit hc in
/-- Such a mark gives the fold slopes there. -/
theorem IsTopMark.isFoldSlope (i : ι) :
    (slopeData (g i) (criticalData c (slopeLabels w f))).IsFoldSlope (n + 1) := by
  intro hle _ P hP
  obtain rfl := eq_one_of_isNegativeProjection_card hP
  refine ⟨fun u hu _ ht ↦ ?_, fun v _ hv hker ↦ ?_⟩
  · have hu₀ : (covectorValues w (frameMap fun i ↦ coordVector (k := k) (f i)) *ᵥ u) 0 = 0 := by
      rw [covectorValues_frameMap]
      have := ht 0 (by simp only [Fin.val_zero]; omega)
      rwa [one_mulVec] at this
    rw [morsePairing_slopeData_top (c := c) (g i) hu₀]
    exact h.pairing_pos i u hu hu₀
  · refine absurd (hker v) (hneg v fun h0 ↦ ?_).ne
    rw [h0, dotProduct_zero] at hv
    exact zero_ne_one hv

end Data

namespace SaddleGraph

variable {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}

section Centre

variable {l : ℕ} (Γ : SaddleGraph k (n + 1) (n + 2) l) (s : ExtSimplex l)
  {U : Set (Canon.Bordism.Ambient (k + (n + 2)))}
  {e : Canon.Bordism.Ambient (k + (n + 2))} {w : Mark k (n + 1)}
  (hU : ∀ q ∈ U, ∃ v, q.2 = Γ.point v s)
  (hw : IsTopMark (fun i : a ↦ g i) w (Γ.frame s + Γ.restSlope 0 s))
include hU hw

/-- At a centre such a mark gives Morse data with the fold slopes in every chart of the member. -/
theorem isMorse_and_isFoldSlope_centre {f : Fin (n + 2) → Canon.Bordism.Ambient (n + 2)}
    {c : (Fin (n + 2) → ℝ) → Canon.Bordism.Ambient (n + 2)} (hf : IsOrthoFrame w.2.1 f)
    (hc : IsFrameChart (prependTimesEquiv k (n + 2) '' U) (prependTimesEquiv k (n + 2) e) f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (n + 1))) 0 = 0) :
    (criticalData c (readLabels w f)).IsMorse (n + 2) ∧
      ∀ i : a, (slopeData (g i) (criticalData c (slopeLabels w f))).IsFoldSlope (n + 1) := by
  obtain ⟨E, -, hframe, hH⟩ := Γ.exists_criticalData_centre s
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨v, hv⟩ := hU q hq
      exact ⟨v, (congrArg Prod.snd ((prependTimesEquiv k (n + 2)).symm_apply_apply q)).trans hv⟩)
    hf hc hcrit (readLabels w f)
  have hD : (frameMap fun i ↦ coordVector (k := k) (f i)) =
      (Γ.frame s + Γ.restSlope 0 s).comp E.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun u ↦ by
      rw [frameMap_apply, hframe, planeMatrix, tiltMatrix, ← map_add, LinearMap.toMatrix'_mulVec]
      rfl
  have hw' : IsTopMark (fun i : a ↦ g i) w (frameMap fun i ↦ coordVector (k := k) (f i)) :=
    hD ▸ hw.comp E.injective
  have hneg : ∀ u, u ≠ 0 → (criticalData c (readLabels w f)).hessian u u < 0 := fun u hu ↦ by
    rw [hH, ← matrixForm_apply, matrixForm_hessianMatrix]
    exact Γ.hessian_neg_top (Nat.lt_succ_self _) s 0 fun h0 ↦ hu (E.map_eq_zero_iff.1 h0)
  exact ⟨hw'.isMorse hc hneg, hw'.isFoldSlope hneg⟩

/-- **Such a mark at a centre is good for the middle of the meet.** -/
theorem good_middleMeet_centre_of_isTopMark :
    (middleMeet k (n + 1) g (n + 2) a).Good U e w := by
  refine ⟨fun f hf c hc hcrit ↦ isBeforeBirths_iff.2 (Or.inr ?_),
    Or.inr ⟨a, Finset.mem_singleton_self a, fun i hi f hf c hc hcrit ↦ Or.inr ?_⟩⟩
  · exact (Γ.isMorse_and_isFoldSlope_centre s hU hw hf hc hcrit).1
  · obtain ⟨hm, hfold⟩ := Γ.isMorse_and_isFoldSlope_centre s hU hw hf hc hcrit
    refine ⟨Or.inl ⟨n + 2, le_rfl,
      CriticalData.IsMorse.congr (J := criticalData c (readLabels w f)) rfl rfl hm⟩,
      fun h ↦ absurd h (by omega), fun p hp ↦ ?_⟩
    obtain rfl : p = n + 1 := by omega
    exact hfold ⟨i, hi⟩

/-- It is not good for the step of the filtration where the point has a chart. -/
theorem not_good_filtrationCondition_of_isTopMark
    (hchart : ∃ f c, IsOrthoFrame w.2.1 f ∧ IsFrameChart (prependTimesEquiv k (n + 2) '' U)
      (prependTimesEquiv k (n + 2) e) f c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (n + 1))) 0 = 0) :
    ¬ (filtrationCondition k (n + 1) (n + 2)).Good U e w := fun hg ↦ by
  obtain ⟨f, c, hf, hc, hcrit⟩ := hchart
  exact (Γ.isMorse_and_isFoldSlope_centre s hU hw hf hc hcrit).1.not_isInFiltration
    (Generation.isRegular_criticalData hc.contDiffAt_snd _) le_rfl (hg f hf c hc hcrit)

end Centre

section Labelled

variable {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (Γ : SaddleGraph k (n + 1) (n + 2) L.unop.len) {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
  (hI : Γ.toGraph.IsPlacedIn I)
  (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1)))))
  (hlab : ∀ p, (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))) (lab p)).toSubmodule =
    ((euclidVectorL (k + (n + 2))).comp (Γ.toGraph.tangentAt p)).rangeᗮ)
  (hc : IsCentredFamily (d := k + (n + 1)) (Γ.toGraph.bordism hI) Γ.centre)
  (hw : ∀ p : Γ.toGraph.Points I, (fun i ↦ p.1.1 (Sum.inr i)) = Γ.centre p.1.2 →
    IsTopMark (fun i : a ↦ g i) (lab p).1.1.2 (Γ.frame p.1.2 + Γ.restSlope 0 p.1.2))
include hw

/-- The mark of a member at a centre is one. -/
theorem isTopMark_label (s : ExtSimplex L.unop.len) {z}
    (hz : (simplexMembers (Γ.toGraph.labelled hI lab hlab) s).label (0, Γ.centre s) = some z) :
    IsTopMark (fun i : a ↦ g i) z.1.1.2 (Γ.frame s + Γ.restSlope 0 s) := by
  have he := (isTangFamily_simplexMembers _).mem_union hz
  rw [label_simplexMembers_of_mem _ he] at hz
  obtain rfl := Option.some_injective _ hz
  exact hw _ rfl

include hc

/-- **The values at the centres are outside the step of the filtration.** -/
theorem isBadAt_centre_of_isTopMark (s : ExtSimplex L.unop.len) :
    IsBadAt (filtrationCondition k (n + 1) (n + 2))
      (simplexMembers (Γ.toGraph.labelled hI lab hlab) s) (0, Γ.centre s) := fun _ hz ↦
  Γ.not_good_filtrationCondition_of_isTopMark s
    (fun q hq ↦ ⟨Γ.coord q.2 s, (Γ.mem_carrier_iff q.2 s).1 (mem_union_stableTuple.1 hq).2.2⟩)
    (Γ.isTopMark_label hI lab hlab hw s hz)
    (exists_critical_chart _ (hc.mem s) (hc.horizontal s) _ fun _ hy ↦
      mem_union_simplexMembers (Γ.toGraph.labelled hI lab hlab) hy)

/-- **Labelled graphs of saddles with marks of the top index at the centres are in the class of one
new point in the middle of the meet.** -/
theorem labelled_mem_morseChartSub_top :
    (morseChartSub (baseMap 0 k (n + 2)) (middleMeet k (n + 1) g (n + 2) a)
      (filtrationCondition k (n + 1) (n + 2)) (n + 2)).Mem (K := K) (l := L)
        (Γ.toGraph.labelled hI lab hlab) :=
  IsCentredFamily.mem_morseChartSub (c := Γ.centre) hc
    (isGoodOffHorizontal_classCondition _ _)
    (fun h ↦ ⟨good_middleCondition_of_filtrationCondition h, slopeMeet_of_filtrationCondition h⟩)
    (fun s _ hz ↦ Γ.good_middleMeet_centre_of_isTopMark s
      (fun q hq ↦ ⟨Γ.coord q.2 s, (Γ.mem_carrier_iff q.2 s).1 (mem_union_stableTuple.1 hq).2.2⟩)
      (Γ.isTopMark_label hI lab hlab hw s hz))
    (Γ.isBadAt_centre_of_isTopMark hI lab hlab hc hw)
    fun s ↦ Γ.hasMorsePatchOn_toGraph le_rfl I s _

end Labelled

variable {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))}
  {hle : ∀ {U e v}, (filtrationCondition k (n + 1) (n + 2)).Good U e v →
    (middleMeet k (n + 1) g (n + 2) a).Good U e v}
  {J : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) J)

/-- **The marks at the centres of a family of a meet at the top index fit the tangent frames** of
a saddle graph which lifts to the family. -/
theorem isTopMark_slotMark {L : SimplexCategoryᵒᵖ}
    (z : (morseSlot h₀ hle (n + 2) t).obj L) (Γ : SaddleGraph k (n + 1) (n + 2) L.unop.len)
    {ρ : ExtSimplex L.unop.len → ℝ}
    {near : Set ((Fin (k + (n + 2)) → ℝ) × ExtSimplex L.unop.len)}
    (h : Γ.IsLift (morseStepFamily h₀ hle (n + 2) z.1).toPBordSimplex ρ near)
    (hc : Γ.centre = morseCentre h₀ hle (n + 2) z.1) (s : ExtSimplex L.unop.len) :
    IsTopMark (fun i : a ↦ g i) (slotMark h₀ hle le_rfl t z s)
      (Γ.frame s + Γ.restSlope 0 s) := by
  obtain ⟨U, e, f, c, E, hgood, hf, hfc, hcrit, hn, hL, -⟩ :=
    exists_centreData_slotMark t le_rfl z Γ h hc s
  set w := slotMark h₀ hle le_rfl t z s
  have hm : (criticalData c (readLabels w f)).IsMorse (n + 2) :=
    CriticalData.IsBeforeBirths.isMorse_of_not (hgood.1 f hf c hfc hcrit) hn
  have hw := isTopMark_of_isMorse (g := fun i : a ↦ g i) hfc hm fun i ↦
    ((slopeCondition_of_slopeMeet hgood.2 i.2 f hf c hfc hcrit).resolve_left fun h' ↦ hn
      (CriticalData.IsInFiltration.congr
        (J := slopeData (g i) (criticalData c (slopeLabels w f))) rfl rfl (fun _ _ ↦ rfl)
        h')).2.2 (n + 1) rfl
  have hD : (frameMap fun i ↦ coordVector (k := k) (f i)) =
      (Γ.frame s + Γ.restSlope 0 s).comp E.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun u ↦ by
      have hu : (Γ.planeMatrix s + Γ.tiltMatrix s) *ᵥ (E.toLinearMap.toMatrix' *ᵥ u) =
          frameMap (fun i ↦ coordVector (k := k) (f i)) u := funext fun r ↦ by
        rw [mulVec_mulVec, frameMap_apply, Finset.sum_apply]
        simp [mulVec, dotProduct, hL, mul_comm]
      rw [← hu, planeMatrix, tiltMatrix, ← map_add, LinearMap.toMatrix'_mulVec,
        LinearMap.toMatrix'_mulVec]
      rfl
  rw [hD] at hw
  exact (isTopMark_comp_iff E.injective).1 hw

end SaddleGraph

end TangleGeneral.Higher

end
