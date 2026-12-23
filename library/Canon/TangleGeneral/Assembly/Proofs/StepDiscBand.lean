import Canon.TangleGeneral.Assembly.Proofs.StepDiscEquivalences
import Canon.TangleGeneral.Assembly.Proofs.StepDiscMaps
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Ends
import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Shear

/-!
# The spheres of caps are the paths starting on the band

The frames sheared at a point are the frames followed by the shear along the image of the point in
their starting plane.  So the sphere of a path of frames runs over the tilts of its upright start
along the unit vectors of the frame, and the paths of frames with a point of the sphere are, up to
homotopy, the paths to the base plane starting at planes of height one half.

## Main definitions

* `TangleGeneral.Higher.frameVector`: the images of points in the starting planes.
* `TangleGeneral.Higher.bandStartEquiv`: the homotopy equivalence underlying `bandStart`.

## Main results

* `TangleGeneral.Higher.capShearPath_eq_tiltPath`: sheared frames are tilted planes.
-/

open HigherTangle HigherBord
open TangleGeneral.PlaneSides (TiltVector TiltedStarts tiltPlane tiltPath tilt upright band
  bandStartsHomeo)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n m N : ℕ}

/-- The pairings are adjoint to the frame. -/
theorem sum_mul_pairing_apply (L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) (v : Fin m → ℝ)
    (h : Fin N → ℝ) : ∑ j, v j * pairing L h j = ∑ i, L v i * h i := by
  have e : ∀ i, L v i = ∑ j, v j * L (Pi.single j 1) i := fun i => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [pairing, Finset.mul_sum, mul_assoc]

/-- A frame after its left inverse pairs with the values of the frame as the vector does. -/
theorem sum_mul_apply_leftInverse {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hL : Function.Injective L) (v : Fin m → ℝ) (h : Fin N → ℝ) :
    ∑ i, L v i * L (leftInverse L h) i = ∑ i, L v i * h i := by
  rw [← sum_mul_pairing_apply, ← sum_mul_pairing_apply, show pairing L (L (leftInverse L h)) =
    pairing L h from DFunLike.congr_fun
      (Ring.mul_inverse_cancel _ (isUnit_pairing_comp hL)) (pairing L h)]

/-- The normal plane of a frame kills its values and nothing else. -/
theorem normalPlaneOf_apply_eq_zero_iff {d : ℕ} {L : (Fin m → ℝ) →L[ℝ] Fin (d + m) → ℝ}
    (hL : Function.Injective L) {z : EuclideanSpace ℝ (Fin 0 ⊕ Fin (d + m))} :
    (normalPlaneOf hL).1 z = 0 ↔ ∃ w, euclidVectorL (d + m) (L w) = z := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 (normalPlaneOf hL).2.1
  have hs : K = (LinearMap.range ((euclidVectorL (d + m)).comp L).toLinearMap)ᗮ := by
    rw [← toSubmodule_normalPlaneOf hL, RealGrassmannian.toSubmodule, hPK,
      Submodule.range_starProjection]
  rw [hPK, Submodule.starProjection_apply_eq_zero_iff, hs, Submodule.orthogonal_orthogonal]
  rfl

/-- The values of a starting frame are orthogonal to the vertical vector. -/
theorem inner_startValue_lastVec (f : CapFrames k n) (y : Fin (n + 1) → ℝ) :
    inner ℝ (euclidVectorL (k + (n + 1)) (f.1 0 y)) (Slices.lastVec 0 (k + n)) = 0 := by
  rw [real_inner_comm, Slices.inner_lastVec]
  exact f.2.2.1 y

variable (k n) in
/-- **The images of points in the starting plane of frames.** -/
def frameVector : C(CapFrames k n × (Fin (n + 1) → ℝ), TiltVector (Slices.lastVec 0 (k + n))) :=
  ⟨fun p => ⟨euclidVectorL _ (p.1.1 0 p.2), inner_startValue_lastVec p.1 p.2⟩,
    ((euclidVectorL _).continuous.comp (((continuous_eval_const (0 : I)).comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd)).subtype_mk _⟩

/-- The inner product with an image of a point is that of the horizontal coordinates. -/
theorem inner_frameVector (f : CapFrames k n) (y : Fin (n + 1) → ℝ) (x : Fin (k + (n + 1)) → ℝ) :
    inner ℝ (frameVector k n (f, y)).1 (euclidVectorL (k + (n + 1)) x) =
      ∑ i, startDir f y i * horizontal k n x i := by
  change inner ℝ (euclidVectorL (k + (n + 1)) (f.1 0 y)) (euclidVectorL (k + (n + 1)) x) = _
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
  refine (Fin.sum_univ_castSucc (n := k + n) _).trans ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (euclidVectorL (k + (n + 1)) (f.1 0 y)).ofLp (Sum.inr (Fin.last (k + n))) = 0 from
    f.2.2.1 y, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The squared length of the image of a point. -/
theorem norm_sq_frameVector (f : CapFrames k n) (y : Fin (n + 1) → ℝ) :
    ‖(frameVector k n (f, y)).1‖ ^ 2 = dirSq f y := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_frameVector f y _).trans (Finset.sum_congr rfl fun i _ => (sq _).symm)

/-- **Sheared frames span the tilted planes.** -/
theorem normalPlaneOf_levelTurn (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) (t : I) :
    normalPlaneOf (injective_levelTurn f τ t) = tiltPlane (Slices.lastVec 0 (k + n))
      ((frameVector k n (f, (8 : ℝ) • τ), 1 - (t : ℝ)),
        (normalPlaneOf (f.2.1 t) : Continuous.Plane k (n + 1))) := by
  refine (pushPlane_normalPlaneOf (k := k) (n := n + 1) (f.2.1 t) (injective_levelTurn f τ t)
    (PlaneSides.eq_zero_of_shear _ _) fun w => ?_).symm
  have hz : inner ℝ (frameVector k n (f, (8 : ℝ) • τ)).1 (euclidVectorL (k + (n + 1)) (f.1 t w)) =
      bowlSlope (startDir f) τ (leftInverse (startDir f) (horizontal k n (f.1 t w))) := by
    rw [inner_frameVector, bowlSlope_apply, sum_mul_apply_leftInverse (injective_startDir f)]
    simp [Finset.mul_sum, mul_assoc]
  simp only [tilt, add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, hz, ← verticalVector_eq_lastVec, smul_smul]
  simp [levelTurn, verticalVector]

variable (k n) in
/-- The upright start of the planes of a path of frames. -/
abbrev framesStart : C(CapFrames k n,
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (upright (Slices.lastVec 0 (k + n)))) :=
  ⟨fun f => capTurnStartsHomeo k n (CapFrames.plane f),
    (capTurnStartsHomeo k n).continuous.comp CapFrames.plane.continuous⟩

/-- **Sheared paths are tilted paths.** -/
theorem capShearPath_eq_tiltPath {W : Type} [TopologicalSpace W]
    (τ : C(CapFrames k n × W, Fin (n + 1) → ℝ)) (p : CapFrames k n × W) :
    capShearPath τ p = tiltPath (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))
      ((frameVector k n (p.1, (8 : ℝ) • τ p), 1), (framesStart k n p.1).1) :=
  Subtype.ext <| ContinuousMap.ext fun t => (normalPlaneOf_levelTurn p.1 (τ p) t).trans
    (congrArg (fun s => tiltPlane (Slices.lastVec 0 (k + n)) ((_, s), _)) (one_mul _).symm)

/-- The unit vectors in the starting planes of frames. -/
abbrev SpannedVector (k n : ℕ) : Type :=
  {q : CapFrames k n × TiltVector (Slices.lastVec 0 (k + n)) //
    ‖q.2.1‖ = 1 ∧ ∃ v, frameVector k n (q.1, v) = q.2}

/-- The point whose image is the vector. -/
def spannedPoint : C(SpannedVector k n, Fin (n + 1) → ℝ) :=
  ⟨fun q => leftInverse (startDir q.1.1) (horizontal k n (boxCoords _ q.1.2.1)), by
    have hL : Continuous fun q : SpannedVector k n => leftInverse (startDir q.1.1) :=
      continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := leftInverse)
        (f := fun q : SpannedVector k n => startDir q.1.1)
        (continuousAt_leftInverse (injective_startDir _))
        (startDir.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    exact hL.clm_apply ((horizontal k n).continuous.comp ((boxCoords _).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))⟩

/-- It is the point. -/
theorem spannedPoint_eq (q : SpannedVector k n) (v : Fin (n + 1) → ℝ)
    (h : frameVector k n (q.1.1, v) = q.1.2) : spannedPoint q = v := by
  show leftInverse (startDir q.1.1) (horizontal k n (boxCoords _ q.1.2.1)) = v
  rw [← h]
  exact leftInverse_apply (injective_startDir q.1.1) v

/-- It does not vanish. -/
theorem spannedPoint_ne_zero (q : SpannedVector k n) : spannedPoint q ≠ 0 := by
  obtain ⟨v, hv⟩ := q.2.2
  rw [spannedPoint_eq q v hv]
  rintro rfl
  have h := q.2.1
  rw [← hv] at h
  simp [frameVector] at h

/-- **The direction of a unit vector in a starting plane.** -/
def spannedDirection : C(SpannedVector k n, CapSphere n) :=
  ⟨fun q => levelDirection (spannedPoint q) (spannedPoint_ne_zero q), by
    have h := (PiLp.continuous_toLp 2 _).comp (spannedPoint (k := k) (n := n)).continuous
    exact ((h.norm.inv₀ fun q e => spannedPoint_ne_zero q
      (congrArg WithLp.ofLp (norm_eq_zero.1 e))).smul h).subtype_mk _⟩

variable (k n) in
/-- The vectors along which the spheres are tilted. -/
def sphereVector : C(CapFrames k n × CapSphere n, SpannedVector k n) :=
  ⟨fun p => ⟨(p.1, frameVector k n (p.1, (8 : ℝ) • discPoint (p.1, sphereIncl p.2))),
      (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by
        have h := dirSq_discPoint (p.1, sphereIncl p.2)
        rw [discScale_sphereIncl] at h
        rw [norm_sq_frameVector, dirSq_smul, one_pow]
        norm_num
        exact h.trans (div_self (startSq_pos p).ne')), _, rfl⟩,
    (continuous_fst.prodMk ((frameVector k n).continuous.comp (continuous_fst.prodMk
      ((discPoint.continuous.comp (continuous_fst.prodMk
        (sphereIncl.continuous.comp continuous_snd))).const_smul (8 : ℝ))))).subtype_mk _⟩

/-- The sphere is recovered from its vectors. -/
theorem spannedDirection_sphereVector (p : CapFrames k n × CapSphere n) :
    spannedDirection (sphereVector k n p) = p.2 := by
  refine Subtype.ext ?_
  have ha : 0 < 8 * (8 * Real.sqrt (discScale (p.1, sphereIncl p.2)))⁻¹ := by
    have := Real.sqrt_pos.2 (discScale_pos (p.1, sphereIncl p.2))
    positivity
  have hy : spannedPoint (sphereVector k n p) =
      (8 * (8 * Real.sqrt (discScale (p.1, sphereIncl p.2)))⁻¹) • sphereCoords p.2 :=
    (spannedPoint_eq _ _ rfl).trans (smul_smul _ _ _)
  change ‖WithLp.toLp 2 (spannedPoint _)‖⁻¹ • WithLp.toLp 2 (spannedPoint _) = p.2.1
  rw [hy, WithLp.toLp_smul, show WithLp.toLp 2 (sphereCoords p.2) = p.2.1 from rfl, norm_smul,
    mem_sphere_zero_iff_norm.1 p.2.2, mul_one, Real.norm_eq_abs, abs_of_pos ha,
    inv_smul_smul₀ ha.ne']

/-- The vectors are recovered from their directions. -/
theorem sphereVector_spannedDirection (q : SpannedVector k n) :
    sphereVector k n (q.1.1, spannedDirection q) = q := by
  obtain ⟨v, hv⟩ := q.2.2
  refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ hv))
  refine congrArg (fun y => frameVector k n (q.1.1, y)) ?_
  have hv0 : v ≠ 0 := spannedPoint_eq q v hv ▸ spannedPoint_ne_zero q
  have hc : 0 < ‖WithLp.toLp 2 v‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 fun e => hv0 (congrArg WithLp.ofLp e))
  have hd : discCoords (sphereIncl (spannedDirection q)) = ‖WithLp.toLp 2 v‖⁻¹ • v := by
    rw [← spannedPoint_eq q v hv]
    rfl
  have h1 : dirSq q.1.1 v = 1 := by
    rw [← norm_sq_frameVector, hv, q.2.1, one_pow]
  change (8 : ℝ) • (8 * Real.sqrt _)⁻¹ • discCoords _ = v
  rw [discScale_sphereIncl, show startSq (q.1.1, spannedDirection q) =
    dirSq q.1.1 (discCoords (sphereIncl (spannedDirection q))) from rfl, hd, dirSq_smul, h1,
    mul_one, Real.sqrt_sq hc.le, smul_smul, smul_smul]
  rw [show (8 : ℝ) * (8 * ‖WithLp.toLp 2 v‖⁻¹)⁻¹ * ‖WithLp.toLp 2 v‖⁻¹ = 1 by
    rw [mul_inv_rev, mul_comm _ (8 : ℝ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (8 : ℝ) ≠ 0), one_mul, inv_mul_cancel₀ hc.ne'], one_smul]

variable (k n) in
/-- The tilted start of a unit vector in a starting plane. -/
def spannedTilted : C(SpannedVector k n,
    TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) :=
  ⟨fun q => ⟨(framesStart k n q.1.1, q.1.2.1), q.2.1,
      (normalPlaneOf_apply_eq_zero_iff (d := k) (m := n + 1) (q.1.1.2.1 0)).2
        (q.2.2.imp fun _ h => congrArg Subtype.val h)⟩,
    (((framesStart k n).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- A tilted start is spanned by the frames along it. -/
theorem exists_frameVector_frames
    (p : TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) :
    ∃ v, frameVector k n (CapTurn.frames ((capTurnStartsHomeo k n).symm p.1.1), v) = p.vector := by
  have h : (CapFrames.plane (CapTurn.frames ((capTurnStartsHomeo k n).symm p.1.1))).1 0 =
      p.1.1.1.start := by
    rw [CapTurn.plane_frames]
    rfl
  rw [CapFrames.plane_apply] at h
  have h' : (normalPlaneOf (k := k) (n := n + 1)
      ((CapTurn.frames ((capTurnStartsHomeo k n).symm p.1.1)).2.1 0)).1 p.1.2 = 0 := by
    rw [h]
    exact p.2.2
  obtain ⟨v, hv⟩ := (normalPlaneOf_apply_eq_zero_iff (d := k) (m := n + 1) _).1 h'
  exact ⟨v, Subtype.ext hv⟩

variable (k n) in
/-- The frames along a tilted start with its vector, unrestricted. -/
def tiltedPair : C(TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1)),
    CapFrames k n × TiltVector (Slices.lastVec 0 (k + n))) :=
  (CapTurn.frames.comp ((capTurnStartsHomeo k n).symm : C(_, _)) |>.comp
    (⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(
      TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1)), _))).prodMk
    ⟨TiltedStarts.vector, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

variable (k n) in
/-- The frames along a tilted start, with its vector. -/
def tiltedSpanned : C(TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1)),
    SpannedVector k n) :=
  ⟨fun p => ⟨tiltedPair k n p, p.2.1, exists_frameVector_frames p⟩,
    (tiltedPair k n).continuous.subtype_mk _⟩

/-- Frames along a tilted start have that start. -/
theorem spannedTilted_tiltedSpanned
    (p : TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) :
    spannedTilted k n (tiltedSpanned k n p) = p := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact (congrArg (capTurnStartsHomeo k n) (CapTurn.plane_frames _)).trans
    ((capTurnStartsHomeo k n).apply_symm_apply _)

/-- The frames waiting until a time. -/
def waitingFrames (u : I) (f : CapFrames k n) : CapFrames k n :=
  CapFrames.waiting (u, f)

/-- A map of two variables moves continuously along continuous values of these. -/
theorem continuous_apply_pair {A V W S : Type} [TopologicalSpace A] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace S] (g : C(A × V, W)) {u : S → A} {f : S → V}
    (hu : Continuous u) (hf : Continuous f) : Continuous fun s => g (u s, f s) :=
  g.continuous.comp (hu.prodMk hf)

/-- They move continuously along continuous times and frames. -/
theorem continuous_waitingFrames {S : Type} [TopologicalSpace S] {u : S → I}
    {f : S → CapFrames k n} (hu : Continuous u) (hf : Continuous f) :
    Continuous fun s => waitingFrames (u s) (f s) := by
  have h := continuous_apply_pair CapFrames.waiting hu hf
  unfold waitingFrames
  exact h

/-- Their values. -/
theorem waitingFrames_apply (u : I) (f : CapFrames k n) (t : I) :
    (waitingFrames u f).1 t = f.waitFrame u t :=
  CapFrames.waiting_apply u f t

/-- Waiting keeps the vectors in the starting planes. -/
theorem exists_frameVector_waiting (s : I) (q : SpannedVector k n) :
    ∃ v, frameVector k n (waitingFrames s q.1.1, v) = q.1.2 := by
  obtain ⟨y, hy⟩ := q.2.2
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective
    (f := (q.1.1.change (max 0 s)).toLinearMap) (q.1.1.injective_change _) (q.1.1.change 0 y)
  refine ⟨x, Subtype.ext ((congrArg (euclidVectorL _) ?_).trans (congrArg Subtype.val hy))⟩
  change (waitingFrames s q.1.1).1 0 x = q.1.1.1 0 y
  rw [waitingFrames_apply, CapFrames.waitFrame, ContinuousLinearMap.comp_apply]
  exact (congrArg (q.1.1.lift.1 0) hx).trans (q.1.1.lift_change 0 y)

variable (k n) in
/-- The waiting homotopy with the vectors, unrestricted. -/
def waitingPair : C(I × SpannedVector k n, CapFrames k n × TiltVector (Slices.lastVec 0 (k + n))) :=
  ⟨fun w => (waitingFrames w.1 w.2.1.1, w.2.1.2),
    (continuous_waitingFrames continuous_fst
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩

/-- The values of the waiting homotopy with the vectors. -/
theorem waitingPair_apply (w : I × SpannedVector k n) :
    waitingPair k n w = (waitingFrames w.1 w.2.1.1, w.2.1.2) :=
  rfl

variable (k n) in
/-- The waiting homotopy with the vectors kept. -/
def spannedWaiting : C(I × SpannedVector k n, SpannedVector k n) :=
  ⟨fun w => ⟨waitingPair k n w, by rw [waitingPair_apply]; exact w.2.2.1, by
      rw [waitingPair_apply]
      exact exists_frameVector_waiting w.1 w.2⟩,
    (waitingPair k n).continuous.subtype_mk _⟩

/-- It begins at the identity. -/
theorem spannedWaiting_zero (q : SpannedVector k n) : spannedWaiting k n (0, q) = q := by
  have e : waitingFrames (0 : I) q.1.1 = q.1.1 :=
    Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
      rw [waitingFrames_apply, CapFrames.waitFrame, ContinuousLinearMap.comp_apply,
        max_eq_left (show (0 : I) ≤ t from t.2.1), q.1.1.lift_change])
  refine Subtype.ext ?_
  change waitingPair k n (0, q) = q.1
  rw [waitingPair_apply, e]

/-- It ends at the frames along the planes. -/
theorem spannedWaiting_one (q : SpannedVector k n) :
    spannedWaiting k n (1, q) = tiltedSpanned k n (spannedTilted k n q) := by
  have e : waitingFrames (1 : I) q.1.1 = q.1.1.lift :=
    Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
      rw [waitingFrames_apply, CapFrames.waitFrame, ContinuousLinearMap.comp_apply,
        max_eq_right (show t ≤ 1 from t.2.2), q.1.1.change_one])
  refine Subtype.ext ?_
  change waitingPair k n (1, q) = tiltedPair k n (spannedTilted k n q)
  rw [waitingPair_apply, e]
  rfl

variable (k n) in
/-- A sphere point with frames, as a unit vector in a starting plane. -/
def sphereVectorHomeo : CapFrames k n × CapSphere n ≃ₜ SpannedVector k n where
  toFun := sphereVector k n
  invFun q := (q.1.1, spannedDirection q)
  left_inv p := Prod.ext rfl (spannedDirection_sphereVector p)
  right_inv := sphereVector_spannedDirection
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk spannedDirection.continuous

variable (k n) in
/-- Frames with a vector are tilted starts, up to homotopy. -/
def spannedTiltedEquiv : ContinuousMap.HomotopyEquiv (SpannedVector k n)
    (TiltedStarts (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) where
  toFun := spannedTilted k n
  invFun := tiltedSpanned k n
  left_inv := ⟨(ContinuousMap.Homotopy.mk (spannedWaiting k n) spannedWaiting_zero
    spannedWaiting_one).symm⟩
  right_inv := by
    rw [show (spannedTilted k n).comp (tiltedSpanned k n) = ContinuousMap.id _ from
      ContinuousMap.ext spannedTilted_tiltedSpanned]

variable (k n) in
/-- **The spheres of caps are the paths starting on the band**, up to homotopy. -/
def bandStartEquiv : ContinuousMap.HomotopyEquiv (CapFrames k n × CapSphere n)
    (PathsTo.StartsAt (basePoint 0 k (n + 1)) (band (Slices.lastVec 0 (k + n)))) :=
  ((sphereVectorHomeo k n).toHomotopyEquiv.trans (spannedTiltedEquiv k n)).trans
    (bandStartsHomeo (Slices.norm_lastVec 0 (k + n)) _).toHomotopyEquiv

/-- Its map is `bandStart`. -/
theorem bandStartEquiv_toFun : (bandStartEquiv k n).toFun = bandStart k n :=
  ContinuousMap.ext fun p => Subtype.ext
    (capShearPath_eq_tiltPath discPoint (p.1, sphereIncl p.2)).symm

end TangleGeneral.Higher
