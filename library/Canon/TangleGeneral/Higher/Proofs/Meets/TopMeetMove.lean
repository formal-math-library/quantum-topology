import Canon.TangleGeneral.Higher.Proofs.Meets.EndPlane
import Canon.TangleGeneral.Higher.Proofs.Meets.TopChain
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndSign
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned

/-!
# The move to the end over a zoomed front in a meet at the top axis

Straight frames at the top axis normalised by the zoom with scaled weights, whose zoomed planes are
those of parameters of a meet with a sign, give a move of the marks to the end: the fields over
these parameters, with the product of the zoomed end, lifts along the slopes of the zoomed sources
and the sign of the parameters.  Where the marks of the sources are read as by the frames, the
factors are those of their weights and their covectors on the lifts of the frames have the sign, it
is a move over the zoomed graphs, whose fields at the end are fields of straight frames.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.normalisedFactor`: the factors of both zooms.
* `TangleGeneral.Higher.FrameChoice.zoomedSlope`: slopes carried by both zooms.
* `TangleGeneral.Higher.FrameChoice.topMeetMove`: **the move over parameters of a meet.**

## Main results

* `TangleGeneral.Higher.FrameChoice.sourceMark_weightedZoom_one`: the marks of the zoomed sources.
* `TangleGeneral.Higher.FrameChoice.isTopMove_topMeetMove`: **it is a move over the zoomed
  graphs.**
* `TangleGeneral.Higher.FrameChoice.isTopFields_topMeetMove`: **its ends are fields of straight
  frames.**
* `TangleGeneral.Higher.FrameChoice.exists_dual_topMeetMove`: the last dual vectors are along the
  axes.
-/

open CategoryTheory MonoidalCategory Opposite Matrix Set Function HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Generation (chirality)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

namespace CoordinateFactors

variable {Z : SSet} {S : SimplexData Z} (K : CoordinateFactors k n S) {L : SimplexCategoryᵒᵖ}
  (D : S.Data L)

/-- At the horizontal coordinates, with one at the last time, the factors stay positive. -/
theorem horizontalFactor_pos (v : Fin (L.unop.len + 1) → ℝ) (r : Fin (k + (n + 1))) :
    0 < horizontalFactor (K.factor D v) r := by
  cases r using Fin.lastCases <;> simp [K.pos D]

/-- And smooth. -/
theorem contDiff_horizontalFactor : ContDiff ℝ ∞ fun v ↦ horizontalFactor (K.factor D v) :=
  contDiff_pi.2 fun r ↦ by
    cases r using Fin.lastCases with
    | last => simpa using contDiff_const
    | cast r => simpa using contDiff_pi.1 (K.smooth D) r.castSucc

end CoordinateFactors

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ι : Type} [Fintype ι] {ax : Fin (k + (n + 1))}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

namespace FrameChoice

variable (C₁ : FrameChoice S ax R) (K : CoordinateFactors k (n + 1) S) {L : SimplexCategoryᵒᵖ}
  (D : S.Data L)

/-- **The factors of both zooms**: those of the weights over the normalising sizes. -/
def normalisedFactor (v : Fin (L.unop.len + 1) → ℝ) (r : Fin (k + (n + 1 + 1))) : ℝ :=
  horizontalFactor (K.factor D v) r /
    normalSize k (n + 1) (fun v ↦ inflectionRadius ((C₁.frame D).endSlope v)) v r

variable (hne : ∀ {L} (D : S.Data L) u,
    (C₁.frame D).lift u (dualRow ((C₁.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C₁.frame D).endSlope u < 0)

include hneg in
/-- They are positive. -/
theorem normalisedFactor_pos (v : Fin (L.unop.len + 1) → ℝ) (r : Fin (k + (n + 1 + 1))) :
    0 < C₁.normalisedFactor K D v r :=
  div_pos (K.horizontalFactor_pos D v r)
    (normalSize_pos (fun v ↦ inflectionRadius_pos (hneg D v)) v r)

include hne hneg in
/-- And smooth. -/
theorem contDiff_normalisedFactor : ContDiff ℝ ∞ (C₁.normalisedFactor K D) :=
  contDiff_pi.2 fun r ↦ (contDiff_pi.1 (K.contDiff_horizontalFactor D) r).div
    (contDiff_pi.1 (contDiff_normalSize ((C₁.endNumbers hne hneg).smooth D).2.2.2.2) r) fun v ↦
      (normalSize_pos (fun v ↦ inflectionRadius_pos (hneg D v)) v r).ne'

include hne hneg in
/-- At two data of one simplex they are one. -/
theorem normalisedFactor_congr {D' : S.Data L} (e : S.toSimplex D = S.toSimplex D')
    (s : ExtSimplex L.unop.len) :
    C₁.normalisedFactor K D s.1 = C₁.normalisedFactor K D' s.1 := by
  have hr : inflectionRadius ((C₁.frame D).endSlope s.1) =
      inflectionRadius ((C₁.frame D').endSlope s.1) :=
    ((C₁.endNumbers hne hneg).congr e s).2.2.2.2
  funext r
  simp only [normalisedFactor, normalSize, K.congr e s, hr]

include hne hneg in
/-- They commute with maps of vertices. -/
theorem normalisedFactor_natural {L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (s : ExtSimplex L'.unop.len) : C₁.normalisedFactor K (S.comap φ D) s.1 =
      C₁.normalisedFactor K D (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  have hr : inflectionRadius ((C₁.frame (S.comap φ D)).endSlope s.1) =
      inflectionRadius ((C₁.frame D).endSlope (ExtSimplex.map φ.unop.toOrderHom s).1) :=
    ((C₁.endNumbers hne hneg).natural φ D s).2.2.2.2
  funext r
  simp only [normalisedFactor, normalSize, K.natural φ D s, hr]

/-- The sizes of both zooms at the time one invert the factors. -/
theorem weightedSize_endNumbers_one (s : ExtSimplex L.unop.len) :
    (C₁.endNumbers hne hneg).weightedSize K (fun _ ↦ 1) D s.1 =
      (C₁.normalisedFactor K D s.1)⁻¹ :=
  funext fun i ↦ by
    cases i using Fin.lastCases <;>
      simp [normalisedFactor, NormalNumbers.weightedSize, CoordinateFactors.rampFactor,
        NormalNumbers.rampRadius, normalSize, FrameChoice.endNumbers]

/-- **Slopes carried by both zooms.** -/
def zoomedSlope (b : C(ExtSimplex L.unop.len, ℝ)) : C(ExtSimplex L.unop.len, ℝ) :=
  ⟨fun s ↦ b s * C₁.normalisedFactor K D s.1 (Fin.last (k + (n + 1))) /
      C₁.normalisedFactor K D s.1 ax.castSucc,
    (b.continuous.mul ((contDiff_pi.1 (C₁.contDiff_normalisedFactor K D hne hneg) _
      ).continuous.comp continuous_subtype_val)).div
      ((contDiff_pi.1 (C₁.contDiff_normalisedFactor K D hne hneg) _).continuous.comp
        continuous_subtype_val)
      fun _ ↦ (C₁.normalisedFactor_pos K D hneg _ _).ne'⟩

include hneg in
/-- The zoomed planes of either factors have the same vectors. -/
theorem zoomedPlane_normalisedFactor_iff (s : ExtSimplex L.unop.len)
    (y : Fin (k + (n + 1)) → ℝ) :
    zoomedPlane (fun v ↦ (C₁.normalisedFactor K D v)⁻¹) (C₁.frame D).plane s.1 y = y ↔
      zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane s.1 y = y := by
  have hρ := inflectionRadius_pos (hneg D s.1)
  refine (zoomedPlane_eq_self_iff (a := fun v ↦ (C₁.normalisedFactor K D v)⁻¹)
    (fun v r ↦ inv_pos.2 (C₁.normalisedFactor_pos K D hneg v r)) _ _).trans
      (Iff.trans ?_ (zoomedPlane_eq_self_iff (a := fun v ↦ (horizontalFactor (K.factor D v))⁻¹)
        (fun v r ↦ inv_pos.2 (K.horizontalFactor_pos D v r)) _ _).symm)
  rw [show (fun r : Fin (k + (n + 1)) ↦ (C₁.normalisedFactor K D s.1)⁻¹ r.castSucc * y r) =
      inflectionRadius ((C₁.frame D).endSlope s.1) •
        fun r : Fin (k + (n + 1)) ↦ (horizontalFactor (K.factor D s.1))⁻¹ r.castSucc * y r from
    funext fun r ↦ by
      simp [normalisedFactor, normalSize]
      ring, map_smul]
  exact (smul_right_injective _ hρ.ne').eq_iff

variable (hone : ∃ a, g a = 1)
  (u : (Z : SSet) ⟶ withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}))
  (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))

/-- **The move over parameters of a meet with a sign**: the fields over the parameters at the
zoomed front with the product of the zoomed end, and lifts along the zoomed slopes. -/
def topMeetMove : TopMove S k n where
  fields {L} D := meetEndFields hone (u.app L (S.toSimplex D)).1 (C₁.frame D).normalised
    (fun v ↦ horizontalFactor (K.factor D v)) (meetEndPlane hone (u.app L (S.toSimplex D)).1)
    fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v
  dir {L} D := meetEndDir (u.app L (S.toSimplex D)).1
  dual {L} D := meetEndDual hone (u.app L (S.toSimplex D)).1
  factor {L} D := meetEndFactor hone (u.app L (S.toSimplex D)).1
  slope D := C₁.zoomedSlope K D hne hneg (a D)
  side {L} D := show Bool from (u.app L (S.toSimplex D)).2

variable {base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ}
  {hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D)}
  {hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C₁.point D s = euclidVectorL (k + (n + 1 + 1)) (base D s.1)}
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint).labelled w D ∈
      Z.obj L)

/-- **The marks of the zoomed sources**: covectors and products scaled by the factors of both
zooms, and no weights where the factors are those of the weights. -/
theorem sourceMark_weightedZoom_one (s : ExtSimplex L.unop.len)
    (hK : K.factor D s.1 = halfWeightFactor (C₁.toGraphChoice.sourceMark D s).2.2) :
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    (G.sourceMark D s).1 =
        ((C₁.toGraphChoice.sourceMark D s).scale (C₁.normalisedFactor K D s.1)).1 ∧
      (G.sourceMark D s).2.1 =
          ((C₁.toGraphChoice.sourceMark D s).scale (C₁.normalisedFactor K D s.1)).2.1 ∧
        (G.sourceMark D s).2.2 = 0 := by
  intro G
  set N := C₁.endNumbers hne hneg
  have e : (fun i ↦ (N.weightedSize K (fun _ ↦ 1) D s.1 i)⁻¹) = C₁.normalisedFactor K D s.1 :=
    funext fun i ↦ by rw [C₁.weightedSize_endNumbers_one K D hne hneg s, Pi.inv_apply, inv_inv]
  have hm : G.sourceMark D s = zoomFollow (N.contDiff_weightedSize K (fun _ ↦ 1) D)
      (N.weightedSize_pos K (fun _ ↦ 1) D) (K.contDiff_rampFactor (fun _ ↦ 1) D)
      (K.rampFactor_pos (fun _ ↦ 1) D)
      ((C₁.point D s, s), C₁.toGraphChoice.sourceMark D s) := by
    refine (congrArg (fun l ↦ l.1.1.2) ((N.weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).label_source (fun _ ↦ 1) D s)).trans ?_
    rfl
  refine ⟨?_, ?_, N.weights_source_weightedZoom K base hbase C₁.toGraphChoice hpoint D s hK⟩
  · rw [hm, ← e]
    rfl
  · rw [hm, ← e]
    rfl

/-- The axis of the normalised frame zoomed by either factors. -/
theorem zoomedAxis_normalisedFactor (s : ExtSimplex L.unop.len) (hax : ax = Fin.last (k + n)) :
    ((C₁.topMeetMove K hne hneg hone u a).fields D).axis s.1 =
      (C₁.frame D).normalised.zoomedAxis ax (C₁.normalisedFactor K D) s.1 := by
  have hρ := (inflectionRadius_pos (hneg D s.1)).ne'
  funext r
  subst hax
  simp only [topMeetMove, meetEndFields, StraightFrame.zoomedFields, toSimplex_val,
    StraightFrame.zoomedAxis, normalisedFactor, normalSize, Fin.snoc_castSucc]
  field_simp

variable (hax : ax = Fin.last (k + n))
  (hmark : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), ∃ ε,
    (C₁.frame D).IsEndMark ax s.1 (R D) g (a D s) ε (C₁.toGraphChoice.sourceMark D s))
  (hK : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    K.factor D s.1 = halfWeightFactor (C₁.toGraphChoice.sourceMark D s).2.2)
  (hrange : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) y,
    zoomedPlane (fun w ↦ (horizontalFactor (K.factor D w))⁻¹) (C₁.frame D).plane s.1 y = y ↔
      ∃ x, startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 x = y)
include hax hmark hK hrange

/-- **The data are fields at the end.** -/
theorem isTopEndFields_topMeetMove :
    let T := C₁.topMeetMove K hne hneg hone u a
    IsTopEndFields g (T.fields D) (T.dir D) (T.dual D) (T.factor D) := by
  subst hax
  have h := (C₁.isStraightFrame D).isStraightFrame_normalised (hne D) (hneg D)
  have hC := C₁.normalisedFactor_pos K D hneg
  refine isTopEndFields_meetEndFields hone _ h (K.horizontalFactor_pos D)
    (K.contDiff_horizontalFactor D) (hne D) (isPlaneField_meetEndPlane hone _)
    (fun s y ↦ (meetEndPlane_eq_self_iff hone _ s _).2 ⟨y, rfl⟩) (hrange D) (fun i j ↦ ?_)
    (fun v ↦ ?_) fun s ↦ ?_
  · have hM : ∀ i j, ContDiff ℝ ∞ fun v ↦ LinearMap.toMatrix'
        ((C₁.frame D).zoomRead (C₁.normalisedFactor K D) v).toLinearMap i j := fun i j ↦ by
      simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, StraightFrame.zoomRead,
        ContinuousLinearMap.comp_apply, scaleCoords_apply]
      refine (contDiff_apply ℝ ℝ i).comp
        ((C₁.isStraightFrame D).contDiff_read.clm_apply (contDiff_pi.2 fun r ↦ ?_))
      exact ((contDiff_pi.1 (C₁.contDiff_normalisedFactor K D hne hneg) _).inv
        fun v ↦ (hC v _).ne').mul contDiff_const
    simp only [StraightFrame.zoomedMetric, Matrix.mul_apply, transpose_apply]
    exact ContDiff.sum fun r _ ↦ (hM r i).mul (hM r j)
  · show Matrix.PosDef
      (_ᵀ * ((C₁.frame D).zoomRead (C₁.normalisedFactor K D) v).toLinearMap.toMatrix')
    refine Matrix.PosDef.conjTranspose_mul_self _ fun x y e ↦ ?_
    let A := ((C₁.frame D).zoomRead (C₁.normalisedFactor K D) v).toLinearMap
    have e₀ : LinearMap.toMatrix' A *ᵥ x = LinearMap.toMatrix' A *ᵥ y := e
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at e₀
    have e' := congrArg ((C₁.frame D).lift v) e₀
    simp only [A] at e'
    simp only [StraightFrame.zoomRead, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, scaleCoords_apply, (C₁.isStraightFrame D).lift_read] at e'
    exact funext fun r ↦ mul_left_cancel₀ (inv_ne_zero (hC v r.castSucc).ne') (congrFun e' r)
  · obtain ⟨ε, hw⟩ := hmark D s
    refine ⟨_, 1, ε, _, ⟨hw.factor_pos, hw.covector, hw.product, hw.slope⟩, one_pos, fun r ↦ ?_⟩
    rw [horizontalFactor_castSucc, hK D s, one_mul]
    rfl

omit hax hmark hK in
include hneg in
/-- The zoomed planes of either factors are one. -/
theorem zoomedPlane_normalisedFactor (s : ExtSimplex L.unop.len) (y : Fin (k + (n + 1)) → ℝ) :
    zoomedPlane (fun v ↦ (C₁.normalisedFactor K D v)⁻¹) (C₁.frame D).normalised.plane s.1 y = y ↔
      ∃ x, startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 x = y :=
  (C₁.zoomedPlane_normalisedFactor_iff K D hneg s y).trans (hrange D s y)

/-- **The marks of the zoomed sources are in the class of the births at the velocities** and their
covectors take the axes to the last coordinate. -/
theorem isTopBirthMark_topMeetMove (s : ExtSimplex L.unop.len) :
    let T := C₁.topMeetMove K hne hneg hone u a
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    IsTopBirthMark g (T.velocity D s) (G.sourceMark D s) ∧
      ∃ r : ℝ, 0 < r ∧ covectorValues (G.sourceMark D s) (T.velocity D s) *ᵥ
        Pi.single (Fin.last (n + 1)) 1 = r • Pi.single (Fin.last (n + 1)) 1 := by
  intro T G
  have hF := C₁.isTopEndFields_topMeetMove K D hne hneg hone u a hax hmark hK hrange
  obtain ⟨hcov, hprod, hw0⟩ := C₁.sourceMark_weightedZoom_one K D hne hneg hzoom s (hK D s)
  obtain ⟨ε, hw'⟩ := hmark D s
  have h := (C₁.isStraightFrame D).isStraightFrame_normalised (hne D) (hneg D)
  have hw : (C₁.frame D).normalised.IsEndMark ax s.1 (R D) g (a D s) ε
      (C₁.toGraphChoice.sourceMark D s) := ⟨hw'.factor_pos, hw'.covector, hw'.product, hw'.slope⟩
  have hC := C₁.normalisedFactor_pos K D hneg
  have ha₁ : T.slope D s * C₁.normalisedFactor K D s.1 ax.castSucc =
      a D s * C₁.normalisedFactor K D s.1 (Fin.last (k + (n + 1))) :=
    div_mul_cancel₀ _ (hC _ _).ne'
  have hup := hw.lift_dualRow_pos h hone (by rw [hax]; simp; omega)
  obtain ⟨i, hi⟩ := id hone
  have hv : T.velocity D s = topEndVelocity (T.side D) (T.dir D s.1) (T.dual D s.1)
      (T.factor D s.1) ((C₁.frame D).normalised.zoomedAxis ax (C₁.normalisedFactor K D) s.1)
      (T.slope D s) := by
    rw [← C₁.zoomedAxis_normalisedFactor K D hne hneg hone u a s hax]
  refine ⟨hv ▸ hw.isTopBirthMark_topEndVelocity h hC ha₁ hcov hup hprod
    (inv_pos.2 (inflectionRadius_pos (hneg D s.1))) (fun r ↦ ?_) hax _ (hF.injective s.1)
    (fun z hz ↦ hi ▸ hF.isMeetDual s.1 i z hz) (hF.factor_pos s.1) (fun y ↦ ?_),
    hw.covectorValues_zoomed_axis h hC ha₁ hcov hup one_pos ?_⟩
  · rw [hw0, Pi.zero_apply, zero_div, Real.exp_zero, one_mul]
    simp only [normalisedFactor, normalSize, horizontalFactor_castSucc, Fin.snoc_castSucc, hK D s,
      halfWeightFactor]
    ring
  · refine (C₁.zoomedPlane_normalisedFactor K D hneg u hrange s y).trans ?_
    show _ ↔ ∃ z, startDir (smoothPoint (u.app L (S.toSimplex D)).1 (toSimplex s.1)).1 z = y
    rw [toSimplex_val]
  · obtain ⟨-, -, hlast, -⟩ := hF.topEndVelocity_spec hone (T.side D) s.1 (T.slope D s) hw0
    rw [one_smul, ← C₁.zoomedAxis_normalisedFactor K D hne hneg hone u a s hax, ← hlast]
    exact topEndVelocity_eq_slopeLift _ _ _ _ _ hax _ _

variable
  (hacongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ s, a D s = a D' s)
  (hanat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    a (S.comap φ D) s = a D (ExtSimplex.map φ.unop.toOrderHom s))
  (hsign : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    0 < chirality (show Bool from (u.app L (S.toSimplex D)).2) *
      (Matrix.of fun b i ↦ ((((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase
          hpoint).toGraphChoice hzoom).sourceMark D s).1 b ⬝ᵥ
        (slopeLift (k := k) (n := n + 1) ax ((C₁.topMeetMove K hne hneg hone u a).slope D s) *ᵥ
          startDir (smoothPoint (u.app L (S.toSimplex D)).1 s).1 (Pi.single i 1))).det)
include hacongr hanat hsign

/-- **It is a move over the zoomed graphs.** -/
theorem isTopMove_topMeetMove :
    IsTopMove (((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom) g (C₁.topMeetMove K hne hneg hone u a) where
  isTopEndFields D := C₁.isTopEndFields_topMeetMove K D hne hneg hone u a hax hmark hK hrange
  weights D s := (C₁.sourceMark_weightedZoom_one K D hne hneg hzoom s (hK D s)).2.2
  mark D s := (C₁.isTopBirthMark_topMeetMove K D hne hneg hone u a hzoom hax hmark hK hrange s).1
  sign {L} D s := by
    have hF := C₁.isTopEndFields_topMeetMove K D hne hneg hone u a hax hmark hK hrange
    refine hF.det_mul_det_topEndMark_pos hone _ s.1 hax _
      (C₁.sourceMark_weightedZoom_one K D hne hneg hzoom s (hK D s)).2.2 ((hsign D s).trans_eq ?_)
    show _ = _ * (Matrix.of fun b j ↦ _ ⬝ᵥ (_ *ᵥ
      startDir (smoothPoint (u.app L (S.toSimplex D)).1 (toSimplex s.1)).1 (Pi.single j 1))).det
    rw [toSimplex_val]
    rfl
  congr {L D D'} e s := by
    have hz : smoothPoint (u.app L (S.toSimplex D')).1 s =
        smoothPoint (u.app L (S.toSimplex D)).1 s := by rw [e]
    have hF : (C₁.frame D').normalised.fixed s.1 = (C₁.frame D).normalised.fixed s.1 :=
      congrArg (fun G ↦ G.normalised.fixed 0) ((C₁.congr e).2.2 s).2.symm
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := frame_fixed_meetEndFields_congr hone
      (u.app L (S.toSimplex D)).1 (F := (C₁.frame D).normalised)
      (c := fun v ↦ horizontalFactor (K.factor D v))
      (P := meetEndPlane hone (u.app L (S.toSimplex D)).1)
      (q := fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v)
      (fun a : ι ↦ topSlopeMatrix (g a)) (rfl : false = false) hz hF
      (c' := fun v ↦ horizontalFactor (K.factor D' v))
      (P' := meetEndPlane hone (u.app L (S.toSimplex D')).1)
      (q' := fun v ↦ (C₁.frame D').zoomedMetric (C₁.normalisedFactor K D') v)
      (by rw [K.congr e s]) (by rw [e])
      (by
        have hr : (C₁.frame D').read s.1 = (C₁.frame D).read s.1 :=
          congrArg (fun G ↦ G.read 0) hF
        simp only [StraightFrame.zoomedMetric, StraightFrame.zoomRead, hr,
          C₁.normalisedFactor_congr K D hne hneg e s])
    refine ⟨congrArg (fun x ↦ (show Bool from (u.app L x).2)) e, h₁.symm, h₂.symm, h₃.symm,
      h₄.symm, h₅.symm, ?_⟩
    show a D s * _ / _ = a D' s * _ / _
    rw [hacongr e s, C₁.normalisedFactor_congr K D hne hneg e s]
  natural {L L'} φ D s := by
    have hu : u.app L' (S.toSimplex (S.comap φ D)) =
        (withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0})).map φ
          (u.app L (S.toSimplex D)) := by
      rw [S.toSimplex_comap]
      exact NatTrans.naturality_apply u φ (S.toSimplex D)
    have hu₁ : (u.app L' (S.toSimplex (S.comap φ D))).1 =
        (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}).map φ (u.app L (S.toSimplex D)).1 :=
      congrArg Prod.fst hu
    set s' := ExtSimplex.map φ.unop.toOrderHom s with hs'
    have hz : smoothPoint (u.app L' (S.toSimplex (S.comap φ D))).1 s =
        smoothPoint (u.app L (S.toSimplex D)).1 s' := by rw [hu₁, smoothPoint_map]
    have hF : (C₁.frame (S.comap φ D)).normalised.fixed s.1 =
        (C₁.frame D).normalised.fixed s'.1 :=
      congrArg (fun G ↦ G.normalised.fixed 0) ((C₁.natural φ D).2.2 s).2
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := frame_fixed_meetEndFields_congr hone
      (u.app L (S.toSimplex D)).1 (F := (C₁.frame D).normalised)
      (c := fun v ↦ horizontalFactor (K.factor D v))
      (P := meetEndPlane hone (u.app L (S.toSimplex D)).1)
      (q := fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v)
      (fun a : ι ↦ topSlopeMatrix (g a)) (rfl : false = false) hz hF
      (c' := fun v ↦ horizontalFactor (K.factor (S.comap φ D) v))
      (P' := meetEndPlane hone (u.app L' (S.toSimplex (S.comap φ D))).1)
      (q' := fun v ↦ (C₁.frame (S.comap φ D)).zoomedMetric
        (C₁.normalisedFactor K (S.comap φ D)) v)
      (by rw [K.natural φ D s]) (by rw [hu₁, meetEndPlane_map])
      (by
        have hr : (C₁.frame (S.comap φ D)).read s.1 =
            (C₁.frame D).read s'.1 := congrArg (fun G ↦ G.read 0) hF
        simp only [StraightFrame.zoomedMetric, StraightFrame.zoomRead, hr,
          C₁.normalisedFactor_natural K D hne hneg φ s, ← hs'])
    refine ⟨congrArg Prod.snd hu, h₁, h₂, h₃, h₄, h₅, ?_⟩
    show a (S.comap φ D) s * _ / _ = a D s' * _ / _
    rw [hanat φ D s, C₁.normalisedFactor_natural K D hne hneg φ s]

omit hacongr hanat hsign in
/-- **Its ends are fields of straight frames.** -/
theorem isTopFields_topMeetMove :
    IsTopFields (fun i ↦ topSlopeMatrix (g i))
      ((C₁.topMeetMove K hne hneg hone u a).endFields D) :=
  (C₁.isTopEndFields_topMeetMove K D hne hneg hone u a hax hmark hK hrange).isTopFields hone _

omit hacongr hanat hsign in
/-- **The last dual vectors of the marks are along the axes.** -/
theorem exists_dual_topMeetMove (s : ExtSimplex L.unop.len) :
    let T := C₁.topMeetMove K hne hneg hone u a
    let G := ((C₁.endNumbers hne hneg).weightedZoom K C₁.toGraphChoice base hbase hpoint
      ).toGraphChoice hzoom
    ∃ r : ℝ, T.velocity D s ((covectorValues (G.sourceMark D s) (T.velocity D s))⁻¹ *ᵥ
        Pi.single (Fin.last (n + 1)) 1) =
      r • T.velocity D s (Pi.single (Fin.last (n + 1)) 1) := by
  intro T G
  obtain ⟨hw, r, hr, e⟩ : IsTopBirthMark g (T.velocity D s) (G.sourceMark D s) ∧
      ∃ r : ℝ, 0 < r ∧ covectorValues (G.sourceMark D s) (T.velocity D s) *ᵥ
        Pi.single (Fin.last (n + 1)) 1 = r • Pi.single (Fin.last (n + 1)) 1 :=
    C₁.isTopBirthMark_topMeetMove K D hne hneg hone u a hzoom hax hmark hK hrange s
  refine ⟨r⁻¹, ?_⟩
  have e' := congrArg ((covectorValues (G.sourceMark D s) (T.velocity D s))⁻¹ *ᵥ ·) e
  simp only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw.1.1), one_mulVec,
    mulVec_smul] at e'
  rw [← map_smul]
  exact congrArg _ ((inv_smul_smul₀ hr.ne' _).symm.trans (congrArg (r⁻¹ • ·) e'.symm))

end FrameChoice

end TangleGeneral.Higher

end
