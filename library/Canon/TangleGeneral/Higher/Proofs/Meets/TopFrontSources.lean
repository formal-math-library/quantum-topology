import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndSources
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetMove

/-!
# The parameters with a sign over a zoomed front at the top axis

Straight frames at the top axis whose marks are read as by them, zoomed by the normalising sizes
over the factors of the weights, end over planes of frames of the meet, and the covectors of the
zoomed marks, read through the lifts along the zoomed slopes, have natural signs.  So their sources
give parameters with a sign whose starting frames span the zoomed planes and on whose lifts the
marks have the sign: what the move of the marks to the end asks.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.topFrontParameters`: **the parameters with a sign.**

## Main results

* `TangleGeneral.Higher.StraightFrame.IsEndMark.exists_mem_meetFrames_zoomed`: **the scaled plane
  is one of the meet.**
* `TangleGeneral.Higher.FrameChoice.endsInMeet_weightedZoom`: **the zoomed ends are in the meet.**
* `TangleGeneral.Higher.FrameChoice.isSigned_weightedZoom`: their marks have natural signs.
* `TangleGeneral.Higher.FrameChoice.zoomedPlane_topFrontParameters_iff`: the zoomed planes are
  those of the starting frames.
* `TangleGeneral.Higher.FrameChoice.sign_topFrontParameters_pos`: **the marks have the sign.**
* `TangleGeneral.Higher.FrameChoice.topFrontParameters_fst`: their frames are those of the ends.
-/

open CategoryTheory MonoidalCategory Opposite Matrix Set Function HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (chirality)
open CartesianMonoidalCategory (fst)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The plane scaled by the factors of the weights is one of the meet**, where a mark reads it as
the frame does. -/
theorem StraightFrame.IsEndMark.exists_mem_meetFrames_zoomed {k n l : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
    {F : StraightFrame k (n + 1) (n + 1) l} {ax : Fin (k + (n + 1))}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a₀ : ℝ}
    {e : Fin (n + 1 + 1) → ℝ} {w : Mark k (n + 1)} {s : ExtSimplex l}
    (hw : F.IsEndMark ax s.1 R g a₀ e w) (h : IsStraightFrame R F) (hone : ∃ a, g a = 1)
    {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ} (hc : ∀ u r, 0 < c u r)
    (hweight : ∀ r : Fin (k + (n + 1)), c s.1 r.castSucc = Real.exp (w.2.2 r.castSucc / 2))
    {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hidem : ∀ u, P (P u) = P u)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n + 2)
    (hP : ∀ y, P y = y → zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 y = y) :
    ∃ E ∈ meetFrames (Fin.last (n + 1)) g,
      LinearMap.range E.toLinearMap = LinearMap.range P.toLinearMap := by
  let E : Coord (n + 2) ≃ₗ[ℝ] LinearMap.range P.toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_fin_fun])
  let T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    LinearMap.toContinuousLinearMap ((Submodule.subtype _).comp E.toLinearMap)
  have hmem : ∀ τ, P (T τ) = T τ := fun τ ↦ by
    obtain ⟨u, hu⟩ := (E τ).2
    show P (E τ).1 = (E τ).1
    rw [← hu]
    exact hidem u
  set a₁ := a₀ * c s.1 (Fin.last (k + (n + 1))) / c s.1 ax.castSucc
  let w' : Mark k (n + 1) := ((w.scale (c s.1)).1, (w.scale (c s.1)).2.1, 0)
  set V := (LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T
  have hV : markFrame w' V = T := ContinuousLinearMap.ext fun τ ↦ funext fun r ↦ by
    simp [V, w', markFrame, horizontal, slopeLift_mulVec, horizontalIncl, lastUnit,
      Fin.castSucc_ne_last]
  refine ⟨T, hV ▸ (hw.isTopMark_zoomed h hc (a₁ := a₁) (div_mul_cancel₀ _ (hc _ _).ne')
    (w' := w') rfl one_pos (fun r ↦ ?_) (fun τ τ' e ↦ E.injective (Subtype.ext e))
      fun τ ↦ hP _ (hmem τ)).mem_meetFrames hone, ?_⟩
  · simp [w', hweight r]
  · exact (LinearMap.range_comp _ _).trans (by simp)

/-- Parameters over the frames of the ends start at the frames of the sources. -/
theorem GraphChoice.smoothPoint_eq_frame {k m : ℕ} {ι : Type*}
    {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
    {S : SimplexData (Z : SSet.{0})} {r : Fin (k + (m + 1))} {p : Fin (m + 2)}
    {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (G : GraphChoice S r)
    (hmeet : G.EndsInMeet p g) {u : (Z : SSet.{0}) ⟶ withSign (meetFrameSet p g : SSet.{0})}
    (hu : u ≫ fst _ _ = G.endFrames hmeet) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    (smoothPoint (u.app L (S.toSimplex D)).1 s).1 = G.planeSources.frame hmeet D s := by
  have e : (u.app L (S.toSimplex D)).1 = (G.endFrames hmeet).app L (S.toSimplex D) := by
    rw [← hu]
    rfl
  rw [e]
  rfl

namespace FrameChoice

variable {k m : ℕ} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {ι : Type} [Fintype ι] {ax : Fin (k + (m + 1))}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (C₁ : FrameChoice S ax R) (K : CoordinateFactors k (m + 1) S)
  (hne : ∀ {L} (D : S.Data L) u,
    (C₁.frame D).lift u (dualRow ((C₁.frame D).rows u) (Fin.last (m + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C₁.frame D).endSlope u < 0)
  {base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 1 + 1)) → ℝ}
  {hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D)}
  {hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C₁.point D s = euclidVectorL (k + (m + 1 + 1)) (base D s.1)}
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).labelled w D ∈
      Z.obj L)
  {L : SimplexCategoryᵒᵖ} (D : S.Data L)

/-- The planes at the end of the zoom. -/
theorem plane_weightedZoom_one (s : ExtSimplex L.unop.len) :
    (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).plane (fun _ ↦ 1) D s.1 =
      zoomedPlane (fun v ↦ (C₁.normalisedFactor K D v)⁻¹) (C₁.frame D).plane s.1 := by
  have e := C₁.weightedSize_endNumbers_one K D hne hneg s
  show zoomedPlane (fun v ↦ (C₁.endNumbers hne hneg).weightedSize K (fun _ ↦ 1) D v)
    (C₁.frame D).plane s.1 = _
  simp only [zoomedPlane, e]

variable (hone : ∃ i, g i = 1)
  (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
  (hmark : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), ∃ ε,
    (C₁.frame D).IsEndMark ax s.1 (R D) g (a D s) ε (C₁.toGraphChoice.sourceMark D s))
  (hK : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    K.factor D s.1 = halfWeightFactor (C₁.toGraphChoice.sourceMark D s).2.2)
include hone hmark hK

/-- **The planes at the end of the zoom are those of frames of the meet**, as the marks read the
planes of the straight frames. -/
theorem endsInMeet_weightedZoom :
    (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).EndsInMeet (Fin.last (m + 1)) g := fun {L} D s ↦ by
  obtain ⟨ε, hw⟩ := hmark D s
  have hG := ((((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
    ).toGraphChoice hzoom).isPlaneField (fun _ ↦ 1) D)
  refine hw.exists_mem_meetFrames_zoomed (C₁.isStraightFrame D) hone
    (c := fun v ↦ horizontalFactor (K.factor D v)) (K.horizontalFactor_pos D) (fun r ↦ ?_)
    (hG.idem s) (hG.finrank_range s) fun y hy ↦ ?_
  · rw [horizontalFactor_castSucc, hK D s]
    rfl
  · change (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom).plane (fun _ ↦ 1) D s.1 y = y at hy
    rw [C₁.plane_weightedZoom_one K hne hneg hzoom D s] at hy
    exact (C₁.zoomedPlane_normalisedFactor_iff K D hneg s y).1 hy

variable (hacongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ s, a D s = a D' s)
  (hanat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    a (S.comap φ D) s = a D (ExtSimplex.map φ.unop.toOrderHom s))

omit hone in
include hacongr hanat in
/-- **Read through the lifts along the zoomed slopes the marks have natural signs.** -/
theorem isSigned_weightedZoom :
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    G.planeSources.IsSigned (G.endMarks fun {_} D ↦ C₁.zoomedSlope K D hne hneg (a D)) := by
  intro G
  refine GraphChoice.isSigned_endMarks (fun {L D D'} e s ↦ ?_) (fun {L L'} φ D s ↦ ?_)
    fun {L} D s ↦ ?_
  · show a D s * _ / _ = a D' s * _ / _
    rw [hacongr e s, C₁.normalisedFactor_congr K D hne hneg e s]
  · show a (S.comap φ D) s * _ / _ = a D (ExtSimplex.map φ.unop.toOrderHom s) * _ / _
    rw [hanat φ D s, C₁.normalisedFactor_natural K D hne hneg φ s]
  · obtain ⟨hcov, -, -⟩ := C₁.sourceMark_weightedZoom_one K D hne hneg hzoom s (hK D s)
    obtain ⟨ε, hw⟩ := hmark D s
    refine hw.exists_velocity_zoomed (C₁.isStraightFrame D) (C₁.normalisedFactor_pos K D hneg)
      (div_mul_cancel₀ _ (C₁.normalisedFactor_pos K D hneg _ _).ne') hcov
      ((G.isPlaneField _ D).idem s) ((G.isPlaneField _ D).finrank_range s) fun y hy ↦ ?_
    rwa [C₁.plane_weightedZoom_one K hne hneg hzoom D s] at hy

/-- **The parameters with a sign of the zoomed front.** -/
def topFrontParameters : (Z : SSet.{0}) ⟶
    withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}) :=
  let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
    ).toGraphChoice hzoom
  G.planeSources.parameters (C₁.isSigned_weightedZoom K hne hneg hzoom a hmark hK hacongr hanat)
    (C₁.endsInMeet_weightedZoom K hne hneg hzoom hone a hmark hK)

include hacongr hanat

/-- **Their frames are those of the zoomed ends.** -/
theorem topFrontParameters_fst :
    C₁.topFrontParameters K hne hneg hzoom hone a hmark hK hacongr hanat ≫ fst _ _ =
      (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
        ).toGraphChoice hzoom).endFrames
          (C₁.endsInMeet_weightedZoom K hne hneg hzoom hone a hmark hK) :=
  PlaneSources.parameters_fst _ _ _

/-- **The zoomed planes are those of their starting frames.** -/
theorem zoomedPlane_topFrontParameters_iff (s : ExtSimplex L.unop.len)
    (y : Fin (k + (m + 1)) → ℝ) :
    let u := C₁.topFrontParameters K hne hneg hzoom hone a hmark hK hacongr hanat
    zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane s.1 y = y ↔
      ∃ x, startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 x = y := by
  intro u
  set G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
    ).toGraphChoice hzoom
  have hr := G.planeSources.range_startDir_frames
    (C₁.endsInMeet_weightedZoom K hne hneg hzoom hone a hmark hK) D s
  rw [← C₁.zoomedPlane_normalisedFactor_iff K D hneg s y,
    ← C₁.plane_weightedZoom_one K hne hneg hzoom D s]
  rw [G.smoothPoint_eq_frame _
    (C₁.topFrontParameters_fst K hne hneg hzoom hone a hmark hK hacongr hanat) D s]
  set f := G.planeSources.frame
    (C₁.endsInMeet_weightedZoom K hne hneg hzoom hone a hmark hK) D s
  refine ⟨fun e ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact hr.ge (LinearMap.mem_range.2 ⟨y, e⟩)
  · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 (hr.le (LinearMap.mem_range.2 ⟨x, hx⟩))
    show G.plane (fun _ ↦ 1) D s.1 y = y
    rw [← hz]
    exact (G.isPlaneField _ D).idem s z

/-- **The zoomed marks have the sign of the parameters** on the lifts of their starting frames
along the slopes of the move. -/
theorem sign_topFrontParameters_pos (s : ExtSimplex L.unop.len) :
    let u := C₁.topFrontParameters K hne hneg hzoom hone a hmark hK hacongr hanat
    0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
      (Matrix.of fun b i ↦ ((((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase
          hpoint).toGraphChoice hzoom).sourceMark D s).1 b ⬝ᵥ
        (slopeLift (k := k) (n := m + 1) ax ((C₁.topMeetMove K hne hneg hone u a).slope D s) *ᵥ
          startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 (Pi.single i 1))).det := by
  intro u
  rw [GraphChoice.smoothPoint_eq_frame _ _
    (C₁.topFrontParameters_fst K hne hneg hzoom hone a hmark hK hacongr hanat) D s,
    show (C₁.topMeetMove K hne hneg hone u a).slope D = C₁.zoomedSlope K D hne hneg (a D) from rfl]
  exact GraphChoice.chirality_mul_det_sourceMark_pos
    (C₁.isSigned_weightedZoom K hne hneg hzoom a hmark hK hacongr hanat)
    (C₁.endsInMeet_weightedZoom K hne hneg hzoom hone a hmark hK) D s

end FrameChoice

end TangleGeneral.Higher

end
