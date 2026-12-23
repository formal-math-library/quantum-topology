/-
The loop around the centre of the disc with a marked point on its boundary and one at its centre.
-/
import Canon.Skein.Muller.Witnesses.MarkedDisc
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc

/-!
# The loop of the folded disc

The closed disc with the marked point `(-1, 0)` on its boundary circle and a marked point at its
centre is cut into one folded ideal triangle by `Surface.FoldedDisc.triangulation`.  The side `0`
of this triangle is the boundary circle: an edge both of whose ends are at the marked point of
the circle.  Pushed into the disc it becomes a loop around the centre, based at that marked
point, and the vertical band over the loop, whose two ends have different heights, is a tangle of
the marked disc.  This file constructs the band and reads the loop in the triangle, which is what
the class of an edge in the skein algebra of a marked surface asks for.

## Main definitions and statements

* `Skein.MarkedLoop.loop`: the loop around the centre, as a curve of the closed disc: at the
  parameter `t` it lies at the distance `1 - t (1 - t) / 2` from the centre, at the angle
  `π (2 t - 1)`.
* `Skein.MarkedLoop.isTangleParam_loop`, `Skein.MarkedLoop.loopTangle`: the vertical band over
  the loop, with ends at heights further apart than its width, is a boundary tangle with both
  ends over the marked point.
* `Skein.MarkedLoop.lift`: the loop read in the ideal triangle; `lift_pos`, `injOn_lift`,
  `tendsto_lift_zero`, `tendsto_lift_one`, `verticalBand_loop_fst`: it runs through the interior
  of the triangle from the vertex `0` to the vertex `1`, under the band.
* `Skein.MarkedLoop.transGen_cornerGlued_iff`: the corners `0` and `1` of the folded triangle
  are glued, so that the start of the loop is clockwise to its end, and no other chain of glued
  corners joins two different corners.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace MarkedLoop

open Surface Surface.FoldedDisc Real
open Skein.MarkedDisc (clamp clamp_mem clamp_of_mem)

/-! ### The loop in the plane -/

/-- The distance from the centre to the point of the loop at the parameter `t`. -/
def rad (t : ℝ) : ℝ :=
  1 - t * (1 - t) / 2

/-- The angle of the point of the loop at the parameter `t`. -/
def phase (t : ℝ) : ℝ :=
  π * (2 * t - 1)

/-- The loop around the centre, as a curve of the plane. -/
def loopCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[rad t * cos (phase t), rad t * sin (phase t)]

/-- The first coordinate of a point of the loop. -/
theorem loopCurve_apply_zero (t : ℝ) : loopCurve t 0 = rad t * cos (phase t) := by
  simp [loopCurve]

/-- The second coordinate of a point of the loop. -/
theorem loopCurve_apply_one (t : ℝ) : loopCurve t 1 = rad t * sin (phase t) := by
  simp [loopCurve]

/-- The loop stays away from the centre. -/
theorem rad_pos (t : ℝ) : 0 < rad t := by
  unfold rad
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The loop stays in the closed disc. -/
theorem rad_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rad t ≤ 1 := by
  unfold rad
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]

/-- The norm of a point of the loop. -/
theorem norm_loopCurve (t : ℝ) : ‖loopCurve t‖ = rad t := by
  have h : ‖loopCurve t‖ ^ 2 = rad t ^ 2 := by
    rw [MarkedDisc.norm_sq_eq, loopCurve_apply_zero, loopCurve_apply_one]
    nlinarith [cos_sq_add_sin_sq (phase t)]
  have h0 := norm_nonneg (loopCurve t)
  have h1 := rad_pos t
  nlinarith

/-- The loop is a smooth curve of the plane. -/
theorem contDiff_loopCurve : ContDiff ℝ ∞ loopCurve := by
  have hr : ContDiff ℝ ∞ rad :=
    contDiff_const.sub ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const 2)
  have hp : ContDiff ℝ ∞ phase :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, loopCurve_apply_zero]
    exact hr.mul (contDiff_cos.comp hp)
  · simp only [Fin.mk_one, loopCurve_apply_one]
    exact hr.mul (contDiff_sin.comp hp)

/-- The derivative of the distance to the centre. -/
theorem hasDerivAt_rad (t : ℝ) : HasDerivAt rad (t - 1 / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
  exact ((h1.div_const 2).const_sub 1).congr_deriv (by ring)

/-- The derivative of the angle. -/
theorem hasDerivAt_phase (t : ℝ) : HasDerivAt phase (2 * π) t := by
  exact ((((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul π).congr_deriv (by ring)

/-- The velocity of the loop is not zero. -/
theorem deriv_loopCurve_ne_zero (t : ℝ) : deriv loopCurve t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ loopCurve t := contDiff_loopCurve.differentiable (by simp) t
  have hc : ∀ i : Fin 2, HasDerivAt (fun s => loopCurve s i) 0 t := by
    intro i
    have h := (DiscTriangle.hasFDerivAt_coord (loopCurve t) i).comp_hasDerivAt t hd.hasDerivAt
    rw [h0, map_zero] at h
    exact h
  have hX : HasDerivAt (fun s => loopCurve s 0)
      ((t - 1 / 2) * cos (phase t) + rad t * (-sin (phase t) * (2 * π))) t :=
    ((hasDerivAt_rad t).mul (hasDerivAt_phase t).cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall loopCurve_apply_zero)
  have hY : HasDerivAt (fun s => loopCurve s 1)
      ((t - 1 / 2) * sin (phase t) + rad t * (cos (phase t) * (2 * π))) t :=
    ((hasDerivAt_rad t).mul (hasDerivAt_phase t).sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall loopCurve_apply_one)
  have e0 := hX.unique (hc 0)
  have e1 := hY.unique (hc 1)
  have hr := rad_pos t
  have hπ := pi_pos
  have key : ((t - 1 / 2) * cos (phase t) + rad t * (-sin (phase t) * (2 * π))) ^ 2 +
      ((t - 1 / 2) * sin (phase t) + rad t * (cos (phase t) * (2 * π))) ^ 2 =
      (t - 1 / 2) ^ 2 + (rad t * (2 * π)) ^ 2 := by
    nlinarith [cos_sq_add_sin_sq (phase t)]
  rw [e0, e1] at key
  have : 0 < (rad t * (2 * π)) ^ 2 := by positivity
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- Two parameters of `[0, 1]` give the same point of the loop only when they are equal or are
the two ends. -/
theorem eq_of_loopCurve_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : loopCurve t = loopCurve t') : t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have hr : rad t = rad t' := by rw [← norm_loopCurve, ← norm_loopCurve, h]
  have hX : rad t * cos (phase t) = rad t' * cos (phase t') := by
    rw [← loopCurve_apply_zero, ← loopCurve_apply_zero, h]
  have hY : rad t * sin (phase t) = rad t' * sin (phase t') := by
    rw [← loopCurve_apply_one, ← loopCurve_apply_one, h]
  rw [hr] at hX hY
  have hcos := mul_left_cancel₀ (rad_pos t').ne' hX
  have hsin := mul_left_cancel₀ (rad_pos t').ne' hY
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hπ := pi_pos
  have hk' : t - t' = k := by
    unfold phase at hk
    have : 2 * π * (t - t') = 2 * π * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hk1 : (k : ℝ) ≤ 1 := by linarith [ht.2, ht'.1]
  have hk2 : (-1 : ℝ) ≤ k := by linarith [ht.1, ht'.2]
  have hk1' : k ≤ 1 := by exact_mod_cast hk1
  have hk2' : -1 ≤ k := by exact_mod_cast hk2
  interval_cases k
  · push_cast at hk'
    exact Or.inr (Or.inl ⟨by linarith [ht.1, ht'.2], by linarith [ht.1, ht'.2]⟩)
  · push_cast at hk'
    exact Or.inl (by linarith)
  · push_cast at hk'
    exact Or.inr (Or.inr ⟨by linarith [ht.2, ht'.1], by linarith [ht.2, ht'.1]⟩)

/-! ### The loop in the disc -/

/-- The points of the loop at the parameters of `[0, 1]` lie in the closed disc. -/
theorem norm_loopCurve_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖loopCurve t‖ ≤ 1 := by
  rw [norm_loopCurve]
  exact rad_le_one ht

/-- The loop of the closed disc around its centre, from the marked point `(-1, 0)` to itself. -/
def loop (t : ℝ) : ClosedBall 2 :=
  ClosedBall.mk (loopCurve (clamp t)) (norm_loopCurve_le (clamp_mem t))

/-- The point of the plane under a point of the loop. -/
theorem loop_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (loop t).val = loopCurve t := by
  rw [loop, ClosedBall.val_mk, clamp_of_mem ht]

/-- The loop is smooth on `[0, 1]`. -/
theorem contMDiffOn_loop : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ loop (Icc 0 1) := by
  refine ClosedBall.contMDiffOn_of_val ?_
  exact contDiff_loopCurve.contMDiff.contMDiffOn.congr fun t ht => loop_val ht

/-- The loop has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_loop_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) loop (Icc 0 1) t ≠ 0 := by
  intro h0
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val (loop t) :=
    (ClosedBall.contMDiff_val (loop t)).mdifferentiableAt (by simp)
  have hloop : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) loop (Icc 0 1) t :=
    (contMDiffOn_loop t ht).mdifferentiableWithinAt (by simp)
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud
  have hchain := mfderiv_comp_mfderivWithin t hval hloop huniq
  rw [h0, ContinuousLinearMap.comp_zero] at hchain
  have hd : DifferentiableAt ℝ loopCurve t := contDiff_loopCurve.differentiable (by simp) t
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.val ∘ loop)
      (Icc 0 1) t = fderiv ℝ loopCurve t := by
    rw [mfderivWithin_eq_fderivWithin, ← hd.fderivWithin hud]
    exact fderivWithin_congr (fun s hs => loop_val hs) (loop_val ht)
  rw [h1] at hchain
  have h2 : fderiv ℝ loopCurve t 1 = 0 := DFunLike.congr_fun hchain (1 : ℝ)
  exact deriv_loopCurve_ne_zero t h2

/-- Two parameters of `[0, 1]` give the same point of the loop only when they are equal or are
the two ends. -/
theorem eq_of_loop_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : loop t = loop t') : t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) :=
  eq_of_loopCurve_eq ht ht' (by rw [← loop_val ht, ← loop_val ht', h])

/-- The loop meets the boundary circle exactly at its two ends. -/
theorem loop_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    loop t ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ t = 0 ∨ t = 1 := by
  rw [ClosedBall.boundary_eq]
  change ‖(loop t).val‖ = 1 ↔ _
  rw [loop_val ht, norm_loopCurve]
  unfold rad
  constructor
  · intro h
    have h2 : t * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- The loop starts at the marked point `(-1, 0)`. -/
theorem loop_zero : (loop 0).val 0 = -1 ∧ (loop 0).val 1 = 0 := by
  rw [loop_val ⟨le_rfl, zero_le_one⟩, loopCurve_apply_zero, loopCurve_apply_one]
  have e : phase 0 = -π := by
    unfold phase
    ring
  rw [e]
  simp [rad]

/-- The loop ends at the marked point `(-1, 0)`. -/
theorem loop_one : (loop 1).val 0 = -1 ∧ (loop 1).val 1 = 0 := by
  rw [loop_val ⟨zero_le_one, le_rfl⟩, loopCurve_apply_zero, loopCurve_apply_one]
  have e : phase 1 = π := by
    unfold phase
    ring
  rw [e]
  simp [rad]

/-- The two ends of the loop are the same point. -/
theorem loop_one_eq : loop 1 = loop 0 :=
  MarkedDisc.disc_ext (loop_one.1.trans loop_zero.1.symm) (loop_one.2.trans loop_zero.2.symm)

/-- The two ends of the loop are the marked point of the boundary circle. -/
theorem loop_zero_mem_marks : loop 0 ∈ marks :=
  Or.inr loop_zero

/-- The vertical band of half-width `1` over the loop, from the height `h₀` to the height `h₁`,
is a boundary tangle with both ends over the marked point of the circle, when the two heights
are further apart than the width of the band. -/
theorem isTangleParam_loop (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand loop (fun t => h₀ + (h₁ - h₀) * t) 1) := by
  rw [compl_opens]
  have e01 : |h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1)| = |h₀ - h₁| := by
    congr 1
    ring
  have e10 : |h₀ + (h₁ - h₀) * 1 - (h₀ + (h₁ - h₀) * 0)| = |h₀ - h₁| := by
    rw [abs_sub_comm, e01]
  refine isTangleParam_verticalArcs (γ := fun _ => loop)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => 1)
    (isBandFamily_fin_zero _ _) ?_ (fun _ => contMDiffOn_loop)
    (fun _ t ht => mfderivWithin_loop_ne_zero ht)
    (fun _ => (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
    (fun _ => zero_lt_one) ?_ (fun _ t ht => loop_mem_boundary_iff ht)
    (fun _ => ⟨loop_zero_mem_marks, loop_one_eq ▸ loop_zero_mem_marks⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' h
    rcases eq_of_loop_eq ht ht' h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      rw [e01]
      linarith
    · right
      rw [e10]
      linarith
  · intro j j' t ht t' ht' _
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      rw [e01]
      linarith
    · right
      rw [e10]
      linarith
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

/-- The loop around the centre, from the height `h₀` to the height `h₁`, as a tangle of the
marked disc. -/
def loopTangle (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    MarkedTangle (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) :=
  arcTangle (isTangleParam_loop h₀ h₁ hh) () ()

/-! ### The loop in the triangle -/

/-- The barycentric coordinates of the point of the triangle over the point of the loop at the
parameter `t`. -/
def liftCoord (t : ℝ) : Fin 3 → ℝ :=
  ![(1 - t) * rad t, t * rad t, 1 - rad t]

/-- For `0 < t < 1` the coordinates are positive. -/
theorem liftCoord_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : 0 < liftCoord t i := by
  have hr := rad_pos t
  fin_cases i
  · exact mul_pos (by linarith [ht.2]) hr
  · exact mul_pos ht.1 hr
  · change 0 < 1 - rad t
    unfold rad
    nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]

/-- For `0 < t < 1` the coordinates are those of a point of the ideal triangle. -/
theorem liftCoord_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : liftCoord t ∈ idealTriangle := by
  have hs : liftCoord t 0 + liftCoord t 1 + liftCoord t 2 = 1 := by
    simp only [liftCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => (liftCoord_pos ht i).le, hs, fun i => ?_⟩
  have h0 := liftCoord_pos ht 0
  have h1 := liftCoord_pos ht 1
  have h2 := liftCoord_pos ht 2
  fin_cases i
  · change liftCoord t 0 ≠ 1
    linarith
  · change liftCoord t 1 ≠ 1
    linarith
  · change liftCoord t 2 ≠ 1
    linarith

/-- The loop read in the ideal triangle: the point of the triangle over the point of the loop at
the parameter `t`, for `0 < t < 1`. -/
def lift (t : ℝ) : idealTriangle :=
  if h : t ∈ Ioo (0 : ℝ) 1 then ⟨liftCoord t, liftCoord_mem h⟩ else MarkedDisc.basePoint

/-- The barycentric coordinates of the lifted loop. -/
theorem lift_coe {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (lift t : Fin 3 → ℝ) = liftCoord t := by
  unfold lift
  rw [dif_pos ht]

/-- The lifted loop runs through the interior of the triangle. -/
theorem lift_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : 0 < (lift t : Fin 3 → ℝ) i := by
  rw [lift_coe ht]
  exact liftCoord_pos ht i

/-- The lifted loop does not cross itself. -/
theorem injOn_lift : InjOn lift (Ioo 0 1) := by
  intro t ht t' ht' h
  have h' : liftCoord t = liftCoord t' := by
    rw [← lift_coe ht, ← lift_coe ht', h]
  have e0 : (1 - t) * rad t = (1 - t') * rad t' := congrFun h' 0
  have e1 : t * rad t = t' * rad t' := congrFun h' 1
  have hr : rad t = rad t' := by linarith
  rw [hr] at e1
  exact mul_right_cancel₀ (rad_pos t').ne' e1

/-- The face map carries the lifted loop to the loop. -/
theorem toDisc_lift {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : toDisc (toSimplex (lift t)) = loop t := by
  have hr := rad_pos t
  have e : ang (lift t : Fin 3 → ℝ) = phase t := by
    rw [lift_coe ht]
    unfold ang phase liftCoord
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : t * rad t / ((1 - t) * rad t + t * rad t) = t := by
      field_simp
      ring
    rw [this]
  have es : (lift t : Fin 3 → ℝ) 0 + (lift t : Fin 3 → ℝ) 1 = rad t := by
    rw [lift_coe ht]
    simp only [liftCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine MarkedDisc.disc_ext ?_ ?_
  · rw [loop_val ⟨ht.1.le, ht.2.le⟩, loopCurve_apply_zero]
    change foldX (lift t : Fin 3 → ℝ) = _
    unfold foldX
    rw [e, es]
  · rw [loop_val ⟨ht.1.le, ht.2.le⟩, loopCurve_apply_one]
    change foldY (lift t : Fin 3 → ℝ) = _
    unfold foldY
    rw [e, es]

/-- The lifted loop leaves the vertex `0` of the triangle. -/
theorem tendsto_lift_zero :
    Filter.Tendsto (fun t => (lift t : Fin 3 → ℝ) 0) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun t : ℝ => (1 - t) * rad t := by
    unfold rad
    fun_prop
  have h2 := hc.tendsto 0
  have e : (1 - (0 : ℝ)) * rad 0 = 1 := by
    unfold rad
    ring
  rw [e] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe ht]
  rfl

/-- The lifted loop arrives at the vertex `1` of the triangle. -/
theorem tendsto_lift_one :
    Filter.Tendsto (fun t => (lift t : Fin 3 → ℝ) 1) (𝓝[<] 1) (𝓝 1) := by
  have hc : Continuous fun t : ℝ => t * rad t := by
    unfold rad
    fun_prop
  have h2 := hc.tendsto 1
  have e : (1 : ℝ) * rad 1 = 1 := by
    unfold rad
    ring
  rw [e] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe ht]
  rfl

/-- The vertical band over the loop lies over the image of the lifted loop under the face
map. -/
theorem verticalBand_loop_fst (η : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    (verticalBand loop η r (t, s)).1 = (triangulation.faceMap () (lift t) : ClosedBall 2) := by
  rw [faceMap_coe, toDisc_lift ht]
  rfl

/-! ### The corners of the folded triangle -/

/-- The glued corners of the folded triangle: the corner `0` is followed by the corner `1`, along
the radius, and the corner `2`, at the centre, is followed by itself. -/
theorem cornerGlued_iff (x y : Unit × Fin 3) :
    Surface.CornerGlued triangulation.side y x ↔
      (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 2 ∧ y.2 = 2) := by
  obtain ⟨⟨⟩, k⟩ := x
  obtain ⟨⟨⟩, l⟩ := y
  simp only [Surface.CornerGlued, triangulation_side, FoldedDisc.side]
  revert k l
  decide

/-- The chains of glued corners of the folded triangle: one leads from the corner `0` to the
corner `1`, both at the marked point of the circle, and the corner `2`, at the centre, forms a
cycle by itself. -/
theorem transGen_cornerGlued_iff (a b : Unit × Fin 3) :
    Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) a b ↔
      (a.2 = 0 ∧ b.2 = 1) ∨ (a.2 = 2 ∧ b.2 = 2) := by
  constructor
  · intro h
    induction h with
    | single h => exact (cornerGlued_iff _ _).1 h
    | tail _ h ih =>
      rcases (cornerGlued_iff _ _).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ih with ⟨-, h3⟩ | ⟨-, h3⟩
        · rw [h3] at h1
          exact absurd h1 (by decide)
        · rw [h3] at h1
          exact absurd h1 (by decide)
      · rcases ih with ⟨-, h3⟩ | ⟨h4, -⟩
        · rw [h3] at h1
          exact absurd h1 (by decide)
        · exact Or.inr ⟨h4, h2⟩
  · intro h
    exact Relation.TransGen.single ((cornerGlued_iff _ _).2 h)

/-- A chain of glued corners leads from the start of the side `0` of the folded triangle to its
end: both ends of the loop are at one marked point, and the start is clockwise to the end. -/
theorem transGen_cornerGlued :
    Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) ((), 0)
      ((), 0 + 1) :=
  (transGen_cornerGlued_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)

/-- No chain of glued corners leads back from the end of the side `0` of the folded triangle to
its start. -/
theorem not_transGen_cornerGlued :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) ((), 0 + 1)
      ((), 0) := by
  rw [transGen_cornerGlued_iff]
  decide

/-- No chain of glued corners joins the two ends of a side of the folded triangle that lies
along the radius: one end is at the marked point of the circle and the other at the centre. -/
theorem not_transGen_cornerGlued_of_side {k : Fin 3} (hk : triangulation.side () k = 1) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) ((), k)
        ((), k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) ((), k + 1)
        ((), k) := by
  rw [transGen_cornerGlued_iff, transGen_cornerGlued_iff]
  have hk' : (![0, 1, 1] : Fin 3 → Fin 2) k = 1 := hk
  revert hk'
  revert k
  decide

end MarkedLoop

end Skein
