import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegDual
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPlane

/-!
# The parameters of the move of framings of a birth leg in a meet

The normalised zoom of the straight move of frames of data ends over planes which hold the framings
of the start, and the slopes of the matrices pair positively on these.  So when unchanged
coordinates are among the matrices the planes are those of a meet and the zoomed sources give
parameters of the meet for the families.  These parameters see the planes and the paths of the
sources alone, so neither the intervals of the straight move nor later moves of values change them.

## Main results

* `TangleGeneral.Higher.timedSelection_mul_eq_slopeMatrix`: the timed rows are the slope rows.
* `TangleGeneral.Higher.FrameChoice.endsInMeet_inflectionZoom`: **the zoomed ends are in the
  meet**, so their `GraphChoice.endFrames` are parameters.
* `TangleGeneral.Higher.FrameChoice.endFrames_eq_inflectionZoom`: **later ends have these
  parameters.**
* `TangleGeneral.Higher.FrameChoice.endFrames_inflectionZoom_congr`: **the parameters do not depend
  on the intervals.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}

/-- **The timed rows of a matrix are those of its slope** below the top axis. -/
theorem timedSelection_mul_eq_slopeMatrix (hi : (p : ℕ) + 1 ≤ m + 1)
    (g : Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ) :
    (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ) * g =
      slopeMatrix p g := by
  refine Matrix.ext_iff_mulVec.2 fun y ↦ funext fun b ↦ ?_
  rw [← mulVec_mulVec, timedSelection_mulVec, slopeMatrix_mulVec]
  refine congrArg (g *ᵥ y) (Fin.ext ?_)
  simp [slopeRow, rowAt, rowCount_of_le (show (p : ℕ) ≤ m by omega)]
  omega

variable {ι : Type} [Fintype ι] {hi : (p : ℕ) + 1 ≤ m + 1}
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {ax : Fin (k + (m + 1))}

section Data

variable {l : ℕ} {K : Fin (k + (m + 2)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := m + 2)
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))) K l}
  {b : C(ExtSimplex l, Mark k (m + 1))} {D : ExtSimplex l → BirthPoint k (m + 1)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}

/-- **The planes at the normalised end of the frame of data are planes of the meet.** -/
theorem IsFrameData.exists_mem_meetFrames_zoomed (h : IsFrameData ax hi A p σ b D g μ)
    (hax : (ax : ℕ) + 1 = k + (m + 1)) {a₀ : ι} (hA : A a₀ = 1) (x : ExtSimplex l) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    ∃ E ∈ meetFrames p A, LinearMap.range E.toLinearMap =
      LinearMap.range (zoomedPlane (F.weightedNormalSize (dataWeights D)) F.plane x.1).toLinearMap := by
  intro F
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hF := h.isStraightFrame hn
  have hneg := fun u ↦ (h.endNumbers_spec hn u).1
  refine exists_mem_meetFrames_of_pairing (show (p : ℕ) ≤ m by omega) ⟨a₀, hA⟩
    ((hF.isPlaneField.zoomed (hF.contDiff_normalisingShift_size (h.endAxis_ne_zero hn hax hA) hneg
        h.contDiff_dataWeights).2 (h.legSize_pos hn)).finrank_range x)
    (L := F.startFraming (F.weightedNormalSize (dataWeights D))
      (fun u ↦ rowWeightFactor hi (dataWeights D u)) x.1)
    (hF.plane_startFraming (h.legSize_pos hn) x) fun a z hz ↦ ?_
  rw [← timedSelection_mul_eq_slopeMatrix hi]
  exact hF.pairing_startFraming (h.legSize_pos hn)
    (fun _ _ ↦ Real.exp_pos _) (fun u ↦ (h.planeMap_spec u).2.1) (fun u ↦ (h.planeMap_spec u).2.2)
    (fun u ↦ inflectionRadius_pos (hneg u)) (fun u c ↦ h.slope_mul_scaledRead hn u c) x.1 a hz

end Data

namespace FrameChoice

variable {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet.{0}))
  (r : (Z : SSet.{0}) ⟶ (Labelled (r := 0) (e := k) (n := m + 2)
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))))).obj d)
  (hn : 1 ≤ m + 1)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet.{0}).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
    I ((Z : SSet.{0}).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet.{0}).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet.{0}).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet.{0}).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + (m + 1))
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k (m + 1))
      (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- **At the time one the zoom has the sizes of the normalised end** with the weights of the
data. -/
theorem size_inflectionZoom_one {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (x : ExtSimplex L.unop.len) :
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).size (fun _ ↦ 1) E x.1 =
      (inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
        (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E))).weightedNormalSize
          (dataWeights (D (S.toSimplex E))) x.1 := by
  let F := ofFrameData S r hn b hb I hI (markTwistAction k (m + 1)) h hnat hax hplaced hmem
  refine (F.weightedZoom_shift_size (fun E u ↦ (h (S.toSimplex E)).endAxis_ne_zero hn hax hA u)
    (fun E u ↦ ((h (S.toSimplex E)).endNumbers_spec hn u).1) _
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E x ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection x) E x
    (t := dataWeights (D (S.toSimplex E))) ?_).2
  show halfWeightFactor (D (S.toSimplex E) (toSimplex x.1)).mark.2.2 = _
  rw [toSimplex_val, dataWeights, simplexPoint_val]

variable
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈ Z.obj L)

/-- The planes of the zoomed ends. -/
theorem plane_inflectionZoom_one {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (x : ExtSimplex L.unop.len) :
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
      (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E))
    ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).plane
        (fun _ ↦ 1) E x.1 =
      zoomedPlane (F.weightedNormalSize (dataWeights (D (S.toSimplex E)))) F.plane x.1 := by
  intro F
  show zoomedPlane ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).size _ E)
    F.plane x.1 = _
  simp only [zoomedPlane, size_inflectionZoom_one, F]

/-- **The zoomed ends are in the meet**: their `GraphChoice.endFrames` are parameters. -/
theorem endsInMeet_inflectionZoom :
    ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).EndsInMeet
      p A := fun E x ↦ by
  obtain ⟨E', hE', e⟩ := (h (S.toSimplex E)).exists_mem_meetFrames_zoomed hax hA x
  exact ⟨E', hE', e.trans (congrArg (fun P ↦ LinearMap.range P.toLinearMap)
    (plane_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA hzoom E x).symm)⟩

/-- **Ends over the zoomed planes with the paths of the zoomed sources have their parameters**:
changes of values and of heights keep them. -/
theorem endFrames_eq_inflectionZoom (C : GraphChoice S ax)
    (hmeet : C.EndsInMeet p A)
    (hpath : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      (sourceLabel (C.source (fun _ ↦ 1) E) (C.point E) (C.point_mem (fun _ ↦ 1) E) x).1.2 =
        (sourceLabel ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).source
            (fun _ ↦ 1) E)
          (inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
            (h (S.toSimplex E)).exists_inflection)
          ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).point_mem
            (fun _ ↦ 1) E) x).1.2)
    (hrange : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
        (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E))
      LinearMap.range (C.plane (fun _ ↦ 1) E x.1).toLinearMap = LinearMap.range
        (zoomedPlane (F.weightedNormalSize (dataWeights (D (S.toSimplex E)))) F.plane
          x.1).toLinearMap) :
    C.endFrames hmeet =
      ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).endFrames
        (endsInMeet_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA hzoom) :=
  C.endFrames_congr hmeet
    ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom) _ fun E x ↦
    GraphChoice.sourceTurn_congr (hpath E x)
      ((hrange E x).trans (congrArg (fun P ↦ LinearMap.range P.toLinearMap)
        (plane_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA hzoom E x).symm))

/-- **The parameters do not depend on the intervals** of the straight move, so neither on the
numbers of walls. -/
theorem endFrames_inflectionZoom_congr
    (I' : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
    (hI' : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
      I' ((Z : SSet.{0}).map f z) = fun a ↦ (I' z a).spatial f.unop.toOrderHom)
    (hplaced' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : (Z : SSet.{0}).obj L),
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I' z))
    (hmem' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
      frameGraph ((h z).isStraightFrame hn) (hplaced' w z) (markTwistAction k (m + 1))
        (markedFamily r b z)
        (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
        (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
        ((h z).isSource hn hax) ∈ Z.obj L)
    (hzoom' : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      (inflectionZoom S r hn b hb I' hI' h hnat hax hplaced' hmem' hA).labelled w E ∈ Z.obj L) :
    ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).endFrames
        (endsInMeet_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA hzoom) =
      ((inflectionZoom S r hn b hb I' hI' h hnat hax hplaced' hmem' hA).toGraphChoice
        hzoom').endFrames
        (endsInMeet_inflectionZoom S r hn b hb I' hI' h hnat hax hplaced' hmem' hA hzoom') :=
  endFrames_eq_inflectionZoom S r hn b hb I' hI' h hnat hax hplaced' hmem' hA hzoom' _ _
    (fun _ _ ↦ rfl) fun E x ↦ congrArg (fun P ↦ LinearMap.range P.toLinearMap)
      (plane_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA hzoom E x)

end FrameChoice

end TangleGeneral.Higher

end
