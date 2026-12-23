import Canon.TangleGeneral.Higher.Proofs.Box.GraphLabelled
import Canon.TangleGeneral.Higher.Proofs.Members.CriticalPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphData
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphPatch
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedFrame
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinPlaced

/-!
# Centred families and matched marks at the centres of saddles

A marked tangle with one horizontal point in each member, whose value there is good for the larger
condition and not for the smaller, has a centre there; with aligned Morse patches it is in the
class of one new point.  A mark matched at the centre of the graph of a saddle has Morse data of
the index with the slope in every chart there, so with matched marks at the centres the values of
a labelled graph there are outside the step of the filtration.

## Main results

* `TangleGeneral.Higher.IsCentredFamily.mem_morseChartSub`: membership from the centres.
* `TangleGeneral.Higher.SaddleGraph.not_good_filtrationCondition_centre`: the values at the
  centres.
* `TangleGeneral.Higher.SaddleGraph.isBadAt_labelled_centre`: their values there are new.
-/

open CategoryTheory Simplicial Opposite Matrix Set Canon.Bordism HigherBord HigherTangle
  CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open CobordismGeneral.Generation (rowDir)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ}

namespace IsCentredFamily

variable {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {z : ((markedTangles π V).obj K).obj L} {c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
  (h : IsCentredFamily (d := k + n) (K := fun i ↦ (K.unop i).len)
    (LabelledSimplex.toPBordSimplex (r := 0) (a := pathStart (markProj π V))
      (z : LabelledSimplex _ _ _)) c)
include h

/-- The horizontal points of a centred family are its centres. -/
theorem isPoint_iff (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (horizontalMarking (pathStart (markProj π V))).IsPoint z y s ↔ y = c s :=
  ⟨fun hp ↦ h.eq_of_horizontal ((0 : Fin 0 → ℝ), y, s) hp.1 hp.2,
    fun hy ↦ hy ▸ ⟨h.mem s, h.horizontal s⟩⟩

/-- With values at the centres which are not good the centres are the new points. -/
theorem hasCentre_newMarking
    (hbad : ∀ s, IsBadAt G₀ (simplexMembers (z : LabelledSimplex _ _ _) s) (0, c s)) :
    (newMarking π G₀).HasCentre z :=
  ⟨c, h.continuous, fun y s ↦ ⟨fun hp ↦ (h.isPoint_iff y s).1 hp.1, fun hy ↦
    ⟨(h.isPoint_iff y s).2 hy, hy ▸ hbad s⟩⟩⟩

/-- **A centred family is in the class of one new point** with patches, when its values at the
centres are good for the larger condition and not for the smaller. -/
theorem mem_morseChartSub (h₀ : IsGoodOffHorizontal π G₀)
    (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v)
    (hgood : ∀ s lab, (simplexMembers (z : LabelledSimplex _ _ _) s).label (0, c s) = some lab →
      G.Good (simplexMembers (z : LabelledSimplex _ _ _) s).base.union (0, c s) lab.1.1.2)
    (hbad : ∀ s, IsBadAt G₀ (simplexMembers (z : LabelledSimplex _ _ _) s) (0, c s))
    (hR : HasMorseCharts j z) : (morseChartSub π G G₀ j).Mem z := by
  refine ⟨fun s e lab hlab ↦ ?_, Or.inr ⟨h.hasCentre_newMarking hbad, hR⟩⟩
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := z
  obtain ⟨e₁, y⟩ := e
  obtain rfl : e₁ = 0 := by
    refine (isTangFamily_simplexMembers σ).fst_eq_zero s (e₁, y) ?_
    exact (isTangFamily_simplexMembers σ).mem_union hlab
  by_cases hy : y = c s
  · subst hy
    exact hgood s lab hlab
  · exact hle (h₀ z y s (fun hh ↦ hy ((h.isPoint_iff y s).1 hh)) lab hlab)

end IsCentredFamily

/-- **Matched marks give Morse points** of the index in a frame chart. -/
theorem IsMatchedMark.isMorse {hj : j ≤ n} {S : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} {w : Mark k n}
    {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
    {E H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β : Matrix (Fin j) (Fin (n + 1)) ℝ}
    (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hL : ∀ i r, (L * E) r i = coordVector (k := k) (f i) r)
    (hH : ∀ u v, (criticalData c (readLabels w f)).hessian u v = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ v))
    (h : IsMatchedMark hj (scaledRows hj w.2.2 (lastRows (L.submatrix Fin.castSucc id) hj)) β H L
      w) :
    (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
      (criticalData c (slopeLabels w f))).IsMorse j :=
  (isMorse_and_isMorseSlope_of_isMatchedForm (E := E)
    (R := scaledRows hj w.2.2 (lastRows (L.submatrix Fin.castSucc id) hj))
    (isRegular_slopeData_criticalData hc 1) hj h.isMatchedForm h.isCompatible
    (transpose_mul_product_mul hf hL) (hessianMatrix_slopeData_criticalData hH)
    (fun u i ↦ by
      rw [← lastRows_diagonal_submatrix]
      exact lastRows_mulVec_eq_slope hj (normalFrame_eq_mul hL) u i)
    fun i u hu ↦ by
      rw [← h.agree i (E *ᵥ u) hu, mulVec_mulVec]
      show readLabels w f _ ⬝ᵥ u = _
      rw [show L * E = Matrix.of (fun r i ↦ coordVector (k := k) (f i) r) from
        Matrix.ext fun r i ↦ hL i r, dotProduct_mulVec]
      rfl).1

namespace SaddleGraph

variable {l : ℕ} (Γ : SaddleGraph k n j l) (hj : j ≤ n) (s : ExtSimplex l)

/-- The rows of the tangent plane at the centre are those of the plane, as the tilt has none. -/
theorem lastRows_planeMatrix_add_tiltMatrix :
    lastRows ((Γ.planeMatrix s + Γ.tiltMatrix s).submatrix Fin.castSucc id) hj =
      Γ.rowsMatrix hj s := by
  ext i a
  simp only [lastRows, rowsMatrix, Matrix.submatrix_apply, id_eq, Matrix.add_apply, tiltMatrix,
    LinearMap.toMatrix'_apply, add_eq_left]
  exact Γ.restSlope_eq_zero_of_neg hj 0 _ s (by simp; omega)

variable {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
  {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
  (hU : ∀ q ∈ U, ∃ v, q.2 = Γ.point v s)
  (hw : ∃ β, IsMatchedMark hj (scaledRows hj w.2.2 (Γ.rowsMatrix hj s)) β (Γ.hessianMatrix s)
    (Γ.planeMatrix s + Γ.tiltMatrix s) w)
include hU hw

/-- A mark matched at the centre gives the aligned data of the index in every chart of the
member. -/
theorem isMorse_and_isSlopeStep_centre {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame w.2.1 f)
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
        (criticalData c (slopeLabels w f))).IsMorse j ∧
      IsSlopeStep (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) j
        (criticalData c (slopeLabels w f)) := by
  obtain ⟨β, hβ⟩ := hw
  obtain ⟨E, -, hframe, hH⟩ := Γ.exists_criticalData_centre s
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨v, hv⟩ := hU q hq
      exact ⟨v, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hv⟩)
    hf hc hcrit (readLabels w f)
  have hE : ∀ u, E.toLinearMap.toMatrix' *ᵥ u = E u := fun u ↦ LinearMap.toMatrix'_mulVec _ u
  have hL : ∀ i r, ((Γ.planeMatrix s + Γ.tiltMatrix s) * E.toLinearMap.toMatrix') r i =
      coordVector (k := k) (f i) r := fun i r ↦ by
    have h := congrFun (hframe (Pi.single i 1)) r
    rw [← hE, mulVec_mulVec, mulVec_single_one] at h
    simpa [Pi.single_apply, ite_apply] using h.symm
  rw [← Γ.lastRows_planeMatrix_add_tiltMatrix hj s] at hβ
  exact ⟨hβ.isMorse hf hc hL fun u v ↦ by rw [hH, hE, hE],
    hβ.isSlopeStep hf hc hL fun u v ↦ by rw [hH, hE, hE]⟩

/-- **A mark matched at the centre is not good for the step of the filtration** where the point has
a chart. -/
theorem not_good_filtrationCondition_centre
    (hchart : ∃ f c, IsOrthoFrame w.2.1 f ∧ IsFrameChart (prependTimesEquiv k (n + 1) '' U)
      (prependTimesEquiv k (n + 1) e) f c ∧ fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ¬ (filtrationCondition k n j).Good U e w := fun hg ↦ by
  obtain ⟨f, c, hf, hc, hcrit⟩ := hchart
  exact (Γ.isMorse_and_isSlopeStep_centre hj s hU hw hf hc hcrit).1.not_isInFiltration
    (isRegular_slopeData_criticalData hc 1) le_rfl
    (CriticalData.IsInFiltration.congr (J := criticalData c (readLabels w f)) rfl rfl
      (fun _ _ ↦ rfl) (hg f hf c hc hcrit))

end SaddleGraph

section Labelled

variable {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (Γ : SaddleGraph k n j L.unop.len) {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}

variable (hj : j ≤ n) (hI : Γ.toGraph.IsPlacedIn I)
  (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))))
  (hlab : ∀ p, (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (lab p)).toSubmodule =
    ((euclidVectorL (k + (n + 1))).comp (Γ.toGraph.tangentAt p)).rangeᗮ)
  (hc : IsCentredFamily (d := k + n) (Γ.toGraph.bordism hI) Γ.centre)
  (hw : ∀ p : Γ.toGraph.Points I, (fun i ↦ p.1.1 (Sum.inr i)) = Γ.centre p.1.2 →
    ∃ β, IsMatchedMark hj (scaledRows hj (lab p).1.1.2.2.2 (Γ.rowsMatrix hj p.1.2)) β
      (Γ.hessianMatrix p.1.2) (Γ.planeMatrix p.1.2 + Γ.tiltMatrix p.1.2) (lab p).1.1.2)

include hw in
/-- The mark of a member at a centre is matched. -/
theorem SaddleGraph.exists_isMatchedMark_label (s : ExtSimplex L.unop.len) {z}
    (hz : (simplexMembers (Γ.toGraph.labelled hI lab hlab) s).label (0, Γ.centre s) = some z) :
    ∃ β, IsMatchedMark hj (scaledRows hj z.1.1.2.2.2 (Γ.rowsMatrix hj s)) β (Γ.hessianMatrix s)
      (Γ.planeMatrix s + Γ.tiltMatrix s) z.1.1.2 := by
  have he := (isTangFamily_simplexMembers _).mem_union hz
  rw [label_simplexMembers_of_mem _ he] at hz
  obtain rfl := Option.some_injective _ hz
  exact hw _ rfl

include hc hw in
/-- **The values at the centres are outside the step of the filtration.** -/
theorem SaddleGraph.isBadAt_labelled_centre (s : ExtSimplex L.unop.len) :
    IsBadAt (filtrationCondition k n j) (simplexMembers (Γ.toGraph.labelled hI lab hlab) s)
      (0, Γ.centre s) := fun _ hz ↦
  Γ.not_good_filtrationCondition_centre hj s
    (fun q hq ↦ ⟨Γ.coord q.2 s, (Γ.mem_carrier_iff q.2 s).1 (mem_union_stableTuple.1 hq).2.2⟩)
    (Γ.exists_isMatchedMark_label hj hI lab hlab hw s hz)
    (exists_critical_chart _ (hc.mem s) (hc.horizontal s) _ fun _ hy ↦
      mem_union_simplexMembers (Γ.toGraph.labelled hI lab hlab) hy)

end Labelled

end TangleGeneral.Higher
