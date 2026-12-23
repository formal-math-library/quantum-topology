import Canon.TangleGeneral.Higher.Proofs.Birth.GraphTangents
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValuesKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomFollow

/-!
# The normalising zoom with scaled weights stays at the births

A graph over planes zoomed by normalising sizes over factors has at the points of its axis the
velocities of the zoomed chart, the lifts of the zoomed planes.  When the values of the source
follow the zoom and those of the graphs the shears fully, its marks read these as the marks of the
graph, following the zoom, do.  So the zoomed graphs with labels of zoomed sources have data in the
class where the graphs have, and stay in the new middle of the part at the births.

## Main results

* `TangleGeneral.Higher.zoomFollow_readings`: the readings of the values following a zoom.
* `TangleGeneral.Higher.NormalNumbers.exists_chart_weightedZoom`: **the data along the axes of the
  zoomed graphs.**
* `TangleGeneral.Higher.NormalNumbers.labelled_weightedZoom_mem`: **they stay in the part at the
  births and its new middle.**
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral (axisRestriction IsOpenCondition)
open TangleGeneral.Generation (newPart AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {a c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i) (hc : ContDiff ℝ ∞ c)
  (hcpos : ∀ w i, 0 < c w i)

/-- **The values following a zoom read vectors over the sizes as the values read the vectors.** -/
theorem zoomFollow_readings
    (q : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n)
    (u v : Fin (k + (n + 1)) → ℝ) :
    let μ' := zoomFollow ha hpos hc hcpos q
    (∀ i, μ'.1 i ⬝ᵥ (fun r ↦ v r / a q.1.2.1 r) = q.2.1 i ⬝ᵥ v) ∧
      weightedDot μ'.2.1 (fun r ↦ u r / a q.1.2.1 r) (fun r ↦ v r / a q.1.2.1 r) =
        weightedDot q.2.2.1 u v := by
  intro μ'
  have hinv : ∀ i, 0 < (a q.1.2.1 i)⁻¹ := fun i ↦ inv_pos.2 (hpos _ i)
  set D := diagonal fun i ↦ (a q.1.2.1 i)⁻¹
  have hD : IsUnit D :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (hinv i).ne')
  have hv : ∀ v : Fin (k + (n + 1)) → ℝ, D⁻¹ *ᵥ (fun r ↦ v r / a q.1.2.1 r) = v := fun v ↦ by
    rw [show (fun r ↦ v r / a q.1.2.1 r) = D *ᵥ v from
        funext fun r ↦ by rw [mulVec_diagonal, div_eq_inv_mul],
      mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hD), one_mulVec]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [show μ'.1 = (q.2.pushMatrix D).1 from (scale_eq_pushMatrix hinv rfl q.2).1, Mark.pushMatrix,
      if_pos hD, ← dotProduct_mulVec, hv]
  · rw [show μ'.2.1 = q.2.2.1.pushMatrix D from (scale_eq_pushMatrix hinv rfl q.2).2,
      weightedDot_pushMatrix hD, hv, hv]

omit ha hc hcpos in
/-- **Lifts along slopes over sizes** are lifts along the slopes times the ratio of the sizes. -/
theorem slopeLift_div (hpos : ∀ w i, 0 < a w i) {ax : Fin (k + n)} (u : Fin (l + 1) → ℝ) (b : ℝ)
    (x : Fin (k + n) → ℝ) :
    (fun r ↦ (slopeLift ax b *ᵥ fun j ↦ a u j.castSucc * x j) r / a u r) =
      slopeLift ax (b * a u ax.castSucc / a u (Fin.last (k + n))) *ᵥ x := by
  funext r
  rw [slopeLift_mulVec, slopeLift_mulVec]
  induction r using Fin.lastCases with
  | last =>
    simp [horizontalIncl, lastUnit]
    field_simp [(hpos u (Fin.last (k + n))).ne']
  | cast i => simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last, (hpos u i.castSucc).ne']

end TangleGeneral.Higher

namespace TangleGeneral.Higher.NormalNumbers

variable {k n j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {ax : Fin (k + n)}

section Data

variable {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} (N : NormalNumbers S) (K : CoordinateFactors k n S)
  (C : GraphChoice S ax)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
  (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- The zoomed graph has the points and boxes of the graph zoomed. -/
theorem toPBordSimplex_weightedZoom :
    ((N.weightedZoom K C base hbase hpoint).labelled w D).toPBordSimplex =
      (zoomValued (N.contDiff_shift w D) (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
        (zoomFollow (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
          (K.contDiff_rampFactor w D) (K.rampFactor_pos w D))
        (C.graph (fun _ ↦ 1) D).1).toPBordSimplex :=
  PBordSimplex.ext rfl <| Set.ext fun x ↦
    (mem_planeGraphSet_zoomed_iff (N.contDiff_shift w D) (N.contDiff_weightedSize K w D)
      (N.weightedSize_pos K w D) (C.intervals (fun _ ↦ 1) D) x).trans
    ⟨fun hx ↦ ⟨hx, (mem_boxFamily_zoomIntervals _ _ _ _ x).2 hx.1⟩, And.left⟩

variable (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n) (haction : C.action = markTwistAction k n)
  {s : ExtSimplex L.unop.len} (hshare : C.share (fun _ ↦ 1) D s = 0) {a₀ : ℝ}
  (hsrc : ∀ v, (pathStart (markProj π (Mark k n))
      ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩)).1 v = 0 ↔
    ∃ x, C.plane (fun _ ↦ 1) D s.1 x = x ∧
      euclidVectorL (k + (n + 1)) (slopeLift ax a₀ *ᵥ x) = v)
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint
    (C.graph (fun _ ↦ 1) D).1.toPBordSimplex.M s) dom φ F sh)
  (hdata : HasMemberAxisData p (IsPairClass g j)
    (simplexMembers (C.graph (fun _ ↦ 1) D).1 s) dom φ F)
include hn hax haction hshare hsrc h hdata

/-- **The data along the axes of the zoomed graphs.** -/
theorem exists_chart_weightedZoom : ∃ dom φ F sh,
    IsBirthChart (l := 0) p
        (memberOverPoint ((N.weightedZoom K C base hbase hpoint).labelled w D).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j)
        (simplexMembers ((N.weightedZoom K C base hbase hpoint).labelled w D) s) dom φ F := by
  let G := N.weightedZoom K C base hbase hpoint
  let A := N.weightedSize K w D
  have hpos := N.weightedSize_pos K w D
  have hc := K.contDiff_rampFactor w D
  have hr : ∀ i : Fin (k + n), A s.1 i.castSucc * K.rampFactor w D s.1 i.castSucc =
      N.rampRadius w D s.1 := fun i ↦ by
    simp only [A, weightedSize, horizontalFactor_castSucc]
    rw [div_mul_cancel₀ _ (K.rampFactor_pos w D _ _).ne']
    simp [normalSize]
  let σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len := (C.graph (fun _ ↦ 1) D).1
  let x₀ := N.shift w D s.1 (axisDir k n)
  have hch := isBirthChart_zoomLabelled (x₀ := x₀) (N.contDiff_shift w D)
    (N.contDiff_weightedSize K w D) hpos σ h
    (fun i hi ↦ congrArg (N.shift w D s.1) (Fin.ext (by simp [axisDir]; omega)))
    (zoomFollow (N.contDiff_weightedSize K w D) hpos hc (K.rampFactor_pos w D))
  let φ' := fun q ↦ (zoomMove (N.contDiff_shift w D) (N.contDiff_weightedSize K w D) hpos
    ).invTimesAt s (φ (zoomCoords p x₀ (zoomRatio p (A s.1)) q))
  rw [← N.toPBordSimplex_weightedZoom K C base hbase hpoint w D] at hch
  refine ⟨_, _, _, _, hch, fun Y hY z hz ↦ ?_⟩
  let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  let X₀ := x₀ + zoomRatio p (A s.1) p * Y
  have hT : zoomCoords p x₀ (zoomRatio p (A s.1)) (Pi.single p Y, o) = (Pi.single p X₀, o) :=
    Prod.ext (single_add_mul_single _ _ _ Y) rfl
  have hX : (Pi.single p X₀, o) ∈ dom := hT ▸ hY.1
  have he : ((0 : ℕ → ℝ), φ (Pi.single p X₀, o)) ∈ (simplexMembers σ s).base.union := by
    rw [Labels.union_eq_part]
    exact (mem_part_simplexMembers_iff σ s _).2
      ⟨rfl, (h.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hX, rfl⟩⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (simplexMembers σ s).label ((0 : ℕ → ℝ), φ (Pi.single p X₀, o)) =
      some z₀ :=
    ⟨_, Continuous.label_simplexMembers_of_mem σ he⟩
  let μ₀ := ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2
  have hμ₀ : ((G.source w D).label ⟨(C.point D s, s), G.point_mem w D s⟩).1.1.2 =
      zoomFollow (N.contDiff_weightedSize K w D) hpos hc (K.rampFactor_pos w D)
        ((C.point D s, s), μ₀) := by
    rw [G.label_source]
    rfl
  have hσ : σ = planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D)
      (C.contDiff_centre (fun _ ↦ 1) D) (C.contDiff_height (fun _ ↦ 1) D)
      (C.placed (fun _ ↦ 1) D) (markTwistAction k n) (C.share (fun _ ↦ 1) D)
      (C.source (fun _ ↦ 1) D) (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
      (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) := by
    rw [← haction]
    rfl
  rw [hσ] at hz₀
  simp only [GraphZoom.labelled, haction] at hz
  obtain ⟨hw₀, hdot₀, hcov₀⟩ := h.readings_planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D)
    (C.contDiff_centre (fun _ ↦ 1) D) (C.contDiff_height (fun _ ↦ 1) D) hn hax hX
    (C.placed (fun _ ↦ 1) D) _ _ _ (C.point_mem (fun _ ↦ 1) D) (C.isSource (fun _ ↦ 1) D) hshare
    hsrc hz₀
  obtain ⟨hw₁, hdot₁, hcov₁⟩ := hch.readings_planeGraphLabelled
    ((C.isPlaneField (fun _ ↦ 1) D).zoomed (G.contDiff_size w D) (G.size_pos w D))
    (contDiff_zoomedCentre (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
      (C.contDiff_centre (fun _ ↦ 1) D))
    (contDiff_zoomedHeight (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
      (C.contDiff_height (fun _ ↦ 1) D))
    hn hax hY (G.isPlanePlaced_zoomed w D) _ _ _ (G.point_mem w D) (G.isSourcePlane w D) hshare
    (G.apply_pathStart_source_eq_zero_iff_slopeLift w D s hsrc) hz
  obtain ⟨hPE, hV, -⟩ := hch.planeGraph_tangent
    ((C.isPlaneField (fun _ ↦ 1) D).zoomed (G.contDiff_size w D) (G.size_pos w D))
    (contDiff_zoomedHeight (G.contDiff_shift w D) (G.contDiff_size w D) (G.size_pos w D)
      (C.contDiff_height (fun _ ↦ 1) D))
    hn hax hY
  let b₀ := deriv (axisRestriction (fun x ↦ F (x, o)) p) X₀
  have hb : deriv (axisRestriction (fun x ↦ zoomHeight p x₀
      (N.shift w D s.1 (Fin.last (k + n))) (A s.1 (Fin.last (k + n))) (zoomRatio p (A s.1)) F
        (x, o)) p) Y = b₀ * A s.1 ax.castSucc / A s.1 (Fin.last (k + n)) := by
    have hF : ContDiff ℝ ((0 : ℕ) + 1 : ℕ) fun x ↦ F (x, o) :=
      (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have e := iteratedDeriv_zoomHeight (p := p) (x₀ := x₀)
      (η := N.shift w D s.1 (Fin.last (k + n))) (A := A s.1 (Fin.last (k + n)))
      (ρ := zoomRatio p (A s.1)) (m := 0) hF Y
    simp only [zero_add, iteratedDeriv_one, pow_one] at e
    have hratio : zoomRatio p (A s.1) p = A s.1 ax.castSucc := by
      rw [zoomRatio, dif_pos ⟨le_rfl, by omega⟩]
      exact congrArg (A s.1) (Fin.ext (by simp; omega))
    rw [e]
    simp only [b₀, X₀, hratio, div_eq_mul_inv]
    ring
  rw [hμ₀] at hw₁ hdot₁ hcov₁
  have hkey : ∀ u, sheetVelocity φ' (Pi.single p Y, o) u =
      fun r ↦ (slopeLift ax b₀ *ᵥ fun i ↦ A s.1 i.castSucc * axisRead p φ' Y o u i) r / A s.1 r :=
    fun u ↦ by rw [slopeLift_div hpos, ← hb]; exact hV u
  have hplane : ∀ u, C.plane (fun _ ↦ 1) D s.1
      (fun i ↦ A s.1 i.castSucc * axisRead p φ' Y o u i) =
        fun i ↦ A s.1 i.castSucc * axisRead p φ' Y o u i := fun u ↦
    (zoomedPlane_eq_self_iff (G.size_pos w D) _ _).1 (hPE u)
  have hlift : ∀ u, slopeLift ax (a₀ * A s.1 ax.castSucc / A s.1 (Fin.last (k + n))) *ᵥ
      axisRead p φ' Y o u =
        fun r ↦ (slopeLift ax a₀ *ᵥ fun i ↦ A s.1 i.castSucc * axisRead p φ' Y o u i) r / A s.1 r :=
    fun u ↦ (slopeLift_div hpos s.1 a₀ _).symm
  have hzero := zoomFollow_readings (N.contDiff_weightedSize K w D) hpos hc (K.rampFactor_pos w D)
  refine (hasAxisDataAt_zoomFollow (N.contDiff_shift w D) (N.contDiff_weightedSize K w D) hpos hc
    (K.rampFactor_pos w D) σ h hr hn hY.1 0 (μ := z₀.1.1.2) ?_).congr_mark ?_ (fun i u ↦ ?_)
      fun u v ↦ ?_
  · rw [hT]
    refine hdata _ hX z₀ ?_
    rw [← hσ] at hz₀
    exact hz₀
  · rw [hw₁]
    show (fun i ↦ μ₀.2.2 i - _) = fun i ↦ z₀.1.1.2.2.2 i - _
    rw [hw₀]
  · refine (congrArg (z.1.1.2.1 i ⬝ᵥ ·) (hV u)).trans ((hcov₁ i _ (hPE u)).trans ?_)
    exact (congrArg (_ ⬝ᵥ ·) (hlift u)).trans (((hzero ((C.point D s, s), μ₀) 0 _).1 i).trans
      ((hcov₀ i _ (hplane u)).symm.trans (((hzero ((0, s), z₀.1.1.2) 0 _).1 i).symm.trans
        (congrArg (_ ⬝ᵥ ·) (hkey u).symm))))
  · refine (congrArg₂ (weightedDot z.1.1.2.2.1) (hV u) (hV v)).trans
      ((hdot₁ _ _ (hPE u) (hPE v)).trans ?_)
    exact (congrArg₂ (weightedDot _) (hlift u) (hlift v)).trans
      (((hzero ((C.point D s, s), μ₀) _ _).2).trans
        ((hdot₀ _ _ (hplane u) (hplane v)).symm.trans
          (((hzero ((0, s), z₀.1.1.2) _ _).2).symm.trans
            (congrArg₂ (weightedDot _) (hkey u).symm (hkey v).symm))))

end Data

variable {B : Sub (markedTangles π (Mark k n))}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hQ : IsOpenCondition (IsPairClass g j)) (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
include hπ hQ hn hB hBP hall

/-- **The zoomed graphs stay in the part at the births and its new middle**, where the graphs have
charts with the data and source planes of lifts along slopes, and follow the shears fully. -/
theorem labelled_weightedZoom_mem
    {S : SimplexData ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
    (N : NormalNumbers S) (K : CoordinateFactors k n S) (C : GraphChoice S ax)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    (hax : (ax : ℕ) + 1 = k + n) (haction : C.action = markTwistAction k n)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hshare : ∀ s : ExtSimplex L.unop.len, C.share (fun _ ↦ 1) D s = 0)
    (hsrc : ∀ s : ExtSimplex L.unop.len, ∃ a₀ : ℝ, ∀ v, (pathStart (markProj π (Mark k n))
        ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, C.plane (fun _ ↦ 1) D s.1 x = x ∧
        euclidVectorL (k + (n + 1)) (slopeLift ax a₀ *ᵥ x) = v)
    (hdata : ∀ s : ExtSimplex L.unop.len, ∃ dom φ F sh,
      IsBirthChart (l := 0) p
          (memberOverPoint (C.graph (fun _ ↦ 1) D).1.toPBordSimplex.M s) dom φ F sh ∧
        HasMemberAxisData p (IsPairClass g j)
          (simplexMembers (C.graph (fun _ ↦ 1) D).1 s) dom φ F) :
    (N.weightedZoom K C base hbase hpoint).labelled w D ∈
      (birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hρ := zoomValued_mem_inf_newPart hπ hQ hn hB (N.contDiff_shift w D)
    (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
    (zoomFollow (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
      (K.contDiff_rampFactor w D) (K.rampFactor_pos w D))
    (fun τ s _ _ _ _ hτ hd ↦ hasBirthFormNear_zoomFollow _ _ _ _ _ τ hτ
      (r := N.rampRadius w D s.1) (fun i ↦ by
        simp only [weightedSize, horizontalFactor_castSucc]
        rw [div_mul_cancel₀ _ (K.rampFactor_pos w D _ _).ne']
        simp [normalSize]) hn hπ hd) h hBP hall (C.graph (fun _ ↦ 1) D)
  have hform : ∀ s, ∃ dom φ F sh, IsBirthChart (l := 0) p
        (memberOverPoint ((N.weightedZoom K C base hbase hpoint).labelled w D).M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g j)
        (simplexMembers ((N.weightedZoom K C base hbase hpoint).labelled w D) s) dom φ F :=
    fun s ↦ by
      obtain ⟨a₀, hs⟩ := hsrc s
      obtain ⟨dom, φ, F, sh, hc, hd⟩ := hdata s
      exact N.exists_chart_weightedZoom K C base hbase hpoint w D hn hax haction (hshare s) hs
        hc hd
  exact mem_birthPart_inf_newPart_of_toPBordSimplex_eq h hπ hn hBP hall
    (N.toPBordSimplex_weightedZoom K C base hbase hpoint w D) hρ hform
    (hB (K := d) (l := L) _ fun s ↦ by
      obtain ⟨dom, φ, F, sh, hc, hd⟩ := hform s
      exact hasBirthFormNear_of_memberChart hπ hc hd)

end TangleGeneral.Higher.NormalNumbers

end
