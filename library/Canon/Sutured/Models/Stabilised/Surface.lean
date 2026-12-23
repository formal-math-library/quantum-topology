/-
The surface of the stabilised ball.
-/
import Canon.Lemmas.Manifold.LevelSurfaceComplex
import Canon.Sutured.Models.Stabilised.Gradient
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# The level surface of the stabilised ball

The differential of the level is non-zero on the level, as it is positive on the vertical vector
away from the centre and on `(x, -y, 0)` near it, off the axis.  Both vectors keep `x y`, so on
the level `(x y)²` has no extremum off the two planes `x = 0` and `y = 0`.  Hence every component
of the surface less circles in these planes reaches the boundary of the ball.

## Main definitions

* `Sutured.Stabilised.Surface`, `Sutured.Stabilised.inclusion`: the surface.

## Main results

* `Sutured.Stabilised.component_meets_boundary`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (contDiff_coord)

/-- The vertical unit vector. -/
def upVector : Space := !₂[0, 0, 1]

/-- The saddle vector `(x, -y, 0)` at a point. -/
def saddleVector (u : Space) : Space := !₂[u 0, -u 1, 0]

theorem hasDerivAt_add_smul_apply (u v : Space) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (u + t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)

/-- The derivative of `bend` in the direction `w`. -/
theorem hasDerivAt_bend_line (Y w : Space) :
    HasDerivAt (fun t : ℝ => bend (Y + t • w))
      (-(deriv nearWeight (axisSq Y) * (2 * (Y 0 * w 0 + Y 1 * w 1)) * dipIntegral (Y 2) +
          nearWeight (axisSq Y) * (dip (Y 2) * w 2)) +
        steepness * ((2 * (Y 0 * w 0 - Y 1 * w 1) * (1 + axisSq Y) -
          saddleFun Y * (2 * (Y 0 * w 0 + Y 1 * w 1))) / (1 + axisSq Y) ^ 2)) 0 := by
  have h := hasDerivAt_add_smul_apply Y w
  have hr : HasDerivAt (fun t : ℝ => axisSq (Y + t • w)) (2 * (Y 0 * w 0 + Y 1 * w 1)) 0 :=
    (((h 0).pow 2).add ((h 1).pow 2)).congr_deriv (by simp; ring)
  have hq : HasDerivAt (fun t : ℝ => saddleFun (Y + t • w)) (2 * (Y 0 * w 0 - Y 1 * w 1)) 0 :=
    (((h 0).pow 2).sub ((h 1).pow 2)).congr_deriv (by simp; ring)
  have hn := ((contDiff_nearWeight.differentiable (by simp) (axisSq (Y + (0 : ℝ) • w))).hasDerivAt
    ).comp (0 : ℝ) hr
  have hH := (hasDerivAt_dipIntegral ((Y + (0 : ℝ) • w) 2)).comp (0 : ℝ) (h 2)
  have hd : (1 : ℝ) + axisSq (Y + (0 : ℝ) • w) ≠ 0 := by linarith [axisSq_nonneg (Y + (0 : ℝ) • w)]
  refine ((hn.mul hH).neg.add ((hq.div (hr.const_add 1) hd).const_mul steepness)).congr_deriv ?_
  simp

/-- The derivative of the level in a direction. -/
theorem fderiv_level (u v : Space) :
    fderiv ℝ level u v = v 2 + scale * (deriv innerWeight (‖u‖ ^ 2) * (2 * inner ℝ u v) *
        bend (coord u) +
      innerWeight (‖u‖ ^ 2) *
        (-(deriv nearWeight (axisSq (coord u)) *
              (2 * (coord u 0 * coord v 0 + coord u 1 * coord v 1)) * dipIntegral (coord u 2) +
            nearWeight (axisSq (coord u)) * (dip (coord u 2) * coord v 2)) +
          steepness * ((2 * (coord u 0 * coord v 0 - coord u 1 * coord v 1) *
              (1 + axisSq (coord u)) -
            saddleFun (coord u) * (2 * (coord u 0 * coord v 0 + coord u 1 * coord v 1))) /
              (1 + axisSq (coord u)) ^ 2))) := by
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1 : HasDerivAt (fun t : ℝ => level (u + t • v)) (fderiv ℝ level u v) 0 :=
    ((contDiff_level.differentiable (by simp)) u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
  have hb : HasDerivAt (fun t : ℝ => bend (coord (u + t • v))) _ 0 :=
    (hasDerivAt_bend_line (coord u) (coord v)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [coord, smul_add, smul_comm t scale⁻¹])
  have hw : HasDerivAt (fun t : ℝ => innerWeight (‖u + t • v‖ ^ 2))
      (deriv innerWeight (‖u‖ ^ 2) * (2 * inner ℝ u v)) 0 := by
    have := ((contDiff_innerWeight.differentiable (by simp) (‖u + (0 : ℝ) • v‖ ^ 2)).hasDerivAt
      ).comp (0 : ℝ) hl.norm_sq
    simpa [Function.comp_def] using this
  rw [h1.unique ((hasDerivAt_add_smul_apply u v 2).add ((hw.mul hb).const_mul scale))]
  simp

theorem norm_sq_lt_one {u : Space} (h : ‖u‖ < 1) : ‖u‖ ^ 2 < 1 := by
  nlinarith [norm_nonneg u]

/-- Away from the centre the level increases upwards. -/
theorem fderiv_level_up_pos {u : Space} (h : 1 / 16 ≤ ‖u‖ ^ 2) (h1 : ‖u‖ < 1) :
    0 < fderiv ℝ level u upVector := by
  rw [fderiv_level]
  have hY := twenty_five_le (u := u) (by linarith)
  have hv := vertical_of_ge hY
  rw [vertical] at hv
  have hnd : nearWeight (axisSq (coord u)) * dip (coord u 2) = 0 := by linarith
  have hi : inner ℝ u upVector = u 2 := by simp [upVector, PiLp.inner_apply, Fin.sum_univ_three]
  have h0 : coord upVector 0 = 0 ∧ coord upVector 1 = 0 := by simp [coord_apply, upVector]
  rw [hi, h0.1, h0.2, ← mul_assoc (nearWeight _), hnd]
  simp only [upVector, Matrix.cons_val, mul_zero, zero_mul, add_zero, sub_zero, neg_zero, zero_div]
  have hz : |u 2| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    nlinarith [Sutured.Test.sq_two_le_norm_sq u, norm_sq_lt_one h1]
  have h3 : |deriv innerWeight (‖u‖ ^ 2) * (2 * u 2) * bend (coord u)| ≤
      slopeBound * 16 * 2 * (9 + steepness) := by
    have hK := slopeBound_nonneg
    have hs := thousand_le_steepness
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul (abs_deriv_innerWeight_le _) ?_ (by positivity) (by positivity))
      (abs_bend_le _) (abs_nonneg _) (by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 scale_pos.le
  nlinarith [scale_mul_le]

/-- Near the centre and off the axis the level increases along the saddle vector. -/
theorem fderiv_level_saddle_pos {u : Space} (h : ‖u‖ ^ 2 ≤ 1 / 16)
    (hr : 0 < axisSq (coord u)) : 0 < fderiv ℝ level u (saddleVector u) := by
  rw [fderiv_level, deriv_innerWeight_eq_zero (Or.inl h), innerWeight_of_le h]
  have h2 : saddleVector u 2 = 0 := by simp [saddleVector]
  have h0 : coord (saddleVector u) 0 = coord u 0 ∧ coord (saddleVector u) 1 = -coord u 1 ∧
      coord (saddleVector u) 2 = 0 := by
    simp [coord_apply, saddleVector, neg_div]
  rw [h2, h0.1, h0.2.1, h0.2.2, zero_mul, zero_mul, zero_add, zero_add, one_mul]
  refine mul_pos scale_pos ((saddleRate_pos hr).trans_eq ?_)
  simp only [axisSq, saddleFun]
  ring

theorem scale_mul_nine_le : scale * (9 + steepness) ≤ 1 / 100 := by
  have h := thousand_le_steepness
  have hK := slopeBound_nonneg
  rw [scale, inv_mul_eq_div,
    div_le_iff₀ (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith)))]
  nlinarith

/-- At the points of the level on the axis the differential of the level is not zero upwards. -/
theorem fderiv_level_up_ne_zero_of_axis {u : Space} (hl : level u = 0) (h0 : u 0 = 0)
    (h1 : u 1 = 0) : fderiv ℝ level u upVector ≠ 0 := by
  have hz : |u 2| ≤ 1 / 100 := by
    rw [level] at hl
    rw [show u 2 = -(scale * (innerWeight (‖u‖ ^ 2) * bend (coord u))) by linarith, abs_neg,
      abs_mul, abs_of_pos scale_pos, abs_mul, abs_of_nonneg (innerWeight_mem _).1]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le) scale_mul_nine_le
    exact (mul_le_mul (innerWeight_mem _).2 (abs_bend_le _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hs : ‖u‖ ^ 2 ≤ 1 / 16 := by
    rw [norm_sq_eq_coords, axisSq, h0, h1]
    nlinarith [sq_abs (u 2), abs_nonneg (u 2)]
  have hY : coord u 0 = 0 ∧ coord u 1 = 0 := by simp [coord_apply, h0, h1]
  have hr : axisSq (coord u) = 0 := by simp [axisSq, hY]
  rw [level_of_le hs, bend, hr, nearWeight_of_le zero_le_one, saddleFun, hY.1, hY.2,
    mul_eq_zero, or_iff_right scale_pos.ne'] at hl
  norm_num at hl
  intro h
  have hi : coord upVector 2 = 1 / scale ∧ coord upVector 0 = 0 ∧ coord upVector 1 = 0 := by
    simp [coord_apply, upVector]
  rw [fderiv_level, deriv_innerWeight_eq_zero (Or.inl hs), innerWeight_of_le hs, hr,
    nearWeight_of_le zero_le_one, hY.1, hY.2, hi.1, hi.2.1, hi.2.2] at h
  simp [upVector] at h
  have hd : dip (coord u 2) = 1 := by
    have hs' := scale_pos.ne'
    field_simp at h
    linarith
  rcases le_or_gt (coord u 2 ^ 2) 4 with h4 | h4
  · rw [dip_of_sq_le h4] at hd
    rw [dipIntegral_of_sq_le h4] at hl
    rcases sq_eq_one_iff.1 (show coord u 2 ^ 2 = 1 by linarith) with hc | hc <;>
      rw [hc] at hl <;> norm_num at hl
  · linarith [dip_lt_one_of_one_lt (show 1 < coord u 2 ^ 2 by linarith)]

/-- A vector on which the differential of the level does not vanish, along which `x y` is kept. -/
theorem exists_keeping_vector {u : Space} (h : ‖u‖ < 1) (hl : level u = 0) :
    fderiv ℝ level u upVector ≠ 0 ∨ fderiv ℝ level u (saddleVector u) ≠ 0 := by
  rcases (axisSq_nonneg (coord u)).eq_or_lt with hr | hr
  · have h' : coord u 0 ^ 2 + coord u 1 ^ 2 = 0 := hr.symm
    obtain ⟨h0, h1⟩ : coord u 0 = 0 ∧ coord u 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (coord u 0), sq_nonneg (coord u 1)]
    simp [coord_apply, scale_pos.ne'] at h0 h1
    exact Or.inl (fderiv_level_up_ne_zero_of_axis hl h0 h1)
  · rcases le_or_gt (‖u‖ ^ 2) (1 / 16) with hs | hs
    · exact Or.inr (fderiv_level_saddle_pos hs hr).ne'
    · exact Or.inl (fderiv_level_up_pos hs.le h).ne'

theorem fderiv_level_ne_zero {u : Space} (h : u ∈ Metric.ball (0 : Space) 1) (hl : level u = 0) :
    fderiv ℝ level u ≠ 0 := fun h0 => by
  rcases exists_keeping_vector (by simpa using h) hl with h1 | h1 <;> exact h1 (by rw [h0]; rfl)

/-- The surface: the level in the open ball. -/
abbrev Surface : Set Space := levelSurface level (Metric.ball 0 1)

theorem exists_structure :
    ∃ _ : ChartedSpace ℂ Surface, RiemannSurface Surface ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) ∞ (Subtype.val : Surface → Space) ∧
      (∀ z, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (Subtype.val : Surface → Space) z)) ∧
      (∀ z : Surface, ∀ Φ : ℂ →L[ℝ] Space,
        Φ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (Subtype.val : Surface → Space) z →
        ∀ v, 0 < fderiv ℝ level z.1 v →
          0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![v, Φ 1, Φ Complex.I]) ∧
      ∀ z : Surface, ∃ g : Space → ℂ, ContDiffAt ℝ ∞ g z.1 ∧
        ∀ᶠ q in 𝓝 z, chartAt ℂ z q = g q.1 :=
  exists_riemannSurface_regularLevel _ contDiff_level Metric.isOpen_ball
    fun _ hu hl => fderiv_level_ne_zero hu hl

/-- The charts of the surface. -/
instance surfaceCharts : ChartedSpace ℂ Surface := exists_structure.choose

/-- The surface is a Riemann surface. -/
instance surfaceRiemann : RiemannSurface Surface := exists_structure.choose_spec.1

theorem contMDiff_surface_val :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) ∞ (Subtype.val : Surface → Space) :=
  exists_structure.choose_spec.2.1

theorem norm_val_lt (z : Surface) : ‖(z : Space)‖ < 1 := by simpa using z.2.1

/-- The inclusion of the surface in the ball. -/
def inclusion (z : Surface) : ClosedBall 3 := ClosedBall.mk z.1 (norm_val_lt z).le

theorem isEmbedding_inclusion : Topology.IsEmbedding inclusion :=
  Topology.IsEmbedding.of_comp (Continuous.subtype_mk continuous_subtype_val _)
    ClosedBall.continuous_val Topology.IsEmbedding.subtypeVal

theorem contMDiff_inclusion : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ inclusion :=
  ClosedBall.contMDiff_mk (m := ⊤) contMDiff_surface_val _

theorem range_inclusion :
    range inclusion = {q | q ∈ (𝓡∂ 3).interior (ClosedBall 3) ∧ height q = 0} := by
  ext q
  rw [mem_ofPred_eq, height_eq_zero_iff, ClosedBall.interior_eq]
  refine ⟨?_, fun h => ⟨⟨q.val, by simpa using h.1, h.2⟩, ClosedBall.ext rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact ⟨norm_val_lt z, z.2.2⟩

theorem mvfderiv_val_inclusion (z : Surface) (a : ℂ) :
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Space) (inclusion z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z a) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (Subtype.val : Surface → Space) z a := by
  have h := mfderiv_comp (I' := 𝓡∂ 3) z
    ((ClosedBall.contMDiff_val (n := 3) (inclusion z)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion z).mdifferentiableAt (by simp))
  exact (congrArg (fun L => L a) h).symm

theorem injective_mfderiv_inclusion (z : Surface) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z) := fun a b h => by
  exact exists_structure.choose_spec.2.2.1 z
    ((mvfderiv_val_inclusion z a).symm.trans ((congrArg _ h).trans (mvfderiv_val_inclusion z b)))

theorem fderiv_level_ambientField (u : Space) :
    fderiv ℝ level u (ambientField u) = levelRate u := by
  have hl : HasDerivAt (fun t : ℝ => u + t • ambientField u) (ambientField u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ambientField u)).const_add u
  have h1 : HasDerivAt (fun t : ℝ => level (u + t • ambientField u))
      (fderiv ℝ level u (ambientField u)) 0 :=
    ((contDiff_level.differentiable (by simp)) u).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
  have h2 := hasDerivWithinAt_level (c := fun t : ℝ => u + t • ambientField u) (s := univ) (t := 0)
    (by simpa using hl.hasDerivWithinAt (s := univ))
  rw [h1.unique (hasDerivWithinAt_univ.1 h2)]
  simp

theorem field_ne_zero_of_mem (z : Surface) : ambientField z.1 ≠ 0 := fun h => by
  obtain ⟨a, b, c⟩ := (ambientField_eq_zero_iff (norm_val_lt z).le).1 h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 c with c | c
  · have := z.2.2
    rw [show z.1 = axisPoint 1 by ext i; fin_cases i <;> simp [axisPoint, a, b, c],
      level_axisPoint (by norm_num)] at this
    linarith [scale_pos]
  · have := z.2.2
    rw [show z.1 = axisPoint (-1) by ext i; fin_cases i <;> simp [axisPoint, a, b, c],
      level_axisPoint (by norm_num)] at this
    linarith [scale_pos]

/-- The field followed by a complex basis of the surface is positive. -/
theorem positive_inclusion (z : Surface) :
    IsPositiveFrame (ClosedBall.orientation 3) (inclusion z)
      ![field (inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z Complex.I] := by
  refine Sutured.Test.exists_basis_orientation_eq _ ?_
  have h := exists_structure.choose_spec.2.2.2.1 z _ rfl (ambientField z.1)
    (by rw [fderiv_level_ambientField]; exact levelRate_pos (norm_val_lt z).le (field_ne_zero_of_mem z))
  convert h using 2
  funext i
  fin_cases i
  exacts [mvfderiv_val_field _, mvfderiv_val_inclusion z 1, mvfderiv_val_inclusion z Complex.I]

/-! ### Components reach the boundary -/

theorem eventually_mem_of_nhds {U : Set Surface} {z : Surface} (hU : U ∈ 𝓝 z) :
    ∀ᶠ u in 𝓝[{u | level u = level z.1}] z.1, ∃ w ∈ U, (w : Space) = u := by
  have hset : Surface = {u | level u = level z.1} ∩ Metric.ball 0 1 := by
    ext u; simp [z.2.2, and_comm]
  have h1 : 𝓝[Surface] z.1 = 𝓝[{u | level u = level z.1}] z.1 :=
    (congrArg (fun s : Set Space => 𝓝[s] (z.1 : Space)) hset).trans (nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds z.2.1)))
  rw [← h1, ← map_nhds_subtype_val, eventually_map]
  exact eventually_of_mem hU fun w hw => ⟨w, hw, rfl⟩

/-- A function kept by the vertical and by the saddle vector, with non-zero differential, has no
extremum on the level. -/
theorem not_isLocalExtrOn {φ : Space → ℝ} {φ' : Space →L[ℝ] ℝ} {z : Surface}
    (hφ : HasStrictFDerivAt φ φ' z.1) (h3 : φ' upVector = 0) (hv : φ' (saddleVector z.1) = 0)
    {w : Space} (hw : φ' w ≠ 0) : ¬IsLocalExtrOn φ {u | level u = level z.1} z.1 := fun h => by
  obtain ⟨a, b, hab, he⟩ := h.exists_multipliers_of_hasStrictFDerivAt_1d
    (contDiff_level.contDiffAt.hasStrictFDerivAt (by simp)) hφ
  have e : ∀ v, a * fderiv ℝ level z.1 v + b * φ' v = 0 := fun v =>
    congrArg (fun L : StrongDual ℝ Space => L v) he
  have ha : a = 0 := by
    rcases exists_keeping_vector (norm_val_lt z) z.2.2 with h | h
    · exact (mul_eq_zero.1 (by simpa [h3] using e upVector)).resolve_right h
    · exact (mul_eq_zero.1 (by simpa [hv] using e (saddleVector z.1))).resolve_right h
  refine hab (Prod.ext ha ?_)
  exact (mul_eq_zero.1 (by simpa [ha] using e w)).resolve_right hw

theorem hasStrictFDerivAt_coord (i : Fin 3) (u : Space) :
    HasStrictFDerivAt (fun v : Space => v i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) u :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasStrictFDerivAt

/-- No open piece of the surface lies in the planes `x = 0` and `y = 0`. -/
theorem exists_mul_ne_zero {U : Set Surface} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, z.1 0 * z.1 1 ≠ 0 := by
  by_contra hcon
  have h : ∀ z ∈ U, z.1 0 * z.1 1 = 0 := fun z hz => by
    by_contra h
    exact hcon ⟨z, hz, h⟩
  -- a coordinate that vanishes near a point is an extremum there
  have flat : ∀ (i : Fin 3) (z : Surface), i ≠ 2 → z.1 i = 0 →
      (∀ᶠ w in 𝓝 z, w.1 i = 0) → False := fun i z hi hz hev => by
    refine not_isLocalExtrOn (hasStrictFDerivAt_coord i z.1) ?_ ?_
      (w := EuclideanSpace.single i 1) (by simp) (Or.inl ?_)
    · fin_cases i <;> simp [upVector] at hi ⊢
    · fin_cases i <;> simp [saddleVector] at hi hz ⊢ <;> exact hz
    · filter_upwards [eventually_mem_of_nhds hev] with u ⟨w, hw, hwu⟩
      show z.1 i ≤ u i
      rw [hz, ← hwu, hw]
  obtain ⟨z, hz⟩ := hne
  have hc : ∀ i : Fin 3, Continuous fun w : Surface => w.1 i := fun i =>
    (contDiff_coord i).continuous.comp continuous_subtype_val
  by_cases hx : ∃ w ∈ U, w.1 0 ≠ 0
  · obtain ⟨w, hw, hw0⟩ := hx
    refine flat 1 w (by decide) ((mul_eq_zero.1 (h w hw)).resolve_left hw0) ?_
    filter_upwards [hU.mem_nhds hw, (hc 0).continuousAt.eventually_ne hw0] with v hv hv0
    exact (mul_eq_zero.1 (h v hv)).resolve_left hv0
  · have hx' : ∀ w ∈ U, w.1 0 = 0 := fun w hw => by
      by_contra h
      exact hx ⟨w, hw, h⟩
    exact flat 0 z (by decide) (hx' z hz) ((hU.eventually_mem hz).mono hx')

/-- **Reaching the boundary.** Every component of the surface less a closed set in the planes
`x = 0` and `y = 0` has a limit point on the boundary of the ball. -/
theorem component_meets_boundary {C : Set Surface} (hC : IsClosed C)
    (hsub : ∀ z ∈ C, z.1 0 * z.1 1 = 0) {p : Surface} (hp : p ∉ C) :
    (closure (inclusion '' connectedComponentIn Cᶜ p) ∩
      (𝓡∂ 3).boundary (ClosedBall 3)).Nonempty := by
  have : LocallyConnectedSpace Surface := ChartedSpace.locallyConnectedSpace ℂ Surface
  set U := connectedComponentIn Cᶜ p
  have hUo : IsOpen U := hC.isOpen_compl.connectedComponentIn
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set K := closure (inclusion '' U)
  have hK : ∀ q ∈ K, ∃ w : Surface, inclusion w = q := fun q hq => by
    have h1 : ‖q.val‖ < 1 := by
      refine lt_of_le_of_ne q.norm_val_le fun h => ?_
      have : q ∈ K ∩ (𝓡∂ 3).boundary (ClosedBall 3) :=
        ⟨hq, by rw [ClosedBall.boundary_eq]; exact h⟩
      rw [hne] at this
      exact this
    have h2 : level q.val = 0 := by
      refine closure_minimal ?_ (isClosed_eq
        (contDiff_level.continuous.comp ClosedBall.continuous_val) continuous_const) hq
      rintro _ ⟨w, -, rfl⟩
      exact w.2.2
    exact ⟨⟨q.val, by simpa using h1, h2⟩, ClosedBall.ext rfl⟩
  have hfc : Continuous fun q : ClosedBall 3 => (q.val 0 * q.val 1) ^ 2 :=
    (((contDiff_coord 0).continuous.mul (contDiff_coord 1).continuous).pow 2).comp
      ClosedBall.continuous_val
  obtain ⟨q, hqK, hmax⟩ := (isClosed_closure (s := inclusion '' U)).isCompact.exists_isMaxOn
    ⟨inclusion p, subset_closure (mem_image_of_mem _ (mem_connectedComponentIn hp))⟩
    hfc.continuousOn
  obtain ⟨z, rfl⟩ := hK q hqK
  obtain ⟨w₀, hw₀, hw₀'⟩ := exists_mul_ne_zero hUo ⟨p, mem_connectedComponentIn hp⟩
  have hle : ∀ w ∈ U, (w.1 0 * w.1 1) ^ 2 ≤ (z.1 0 * z.1 1) ^ 2 := fun w hw =>
    hmax (subset_closure (mem_image_of_mem _ hw))
  have hz0 : z.1 0 * z.1 1 ≠ 0 := fun h => by
    have h1 := hle w₀ hw₀
    rw [h, zero_pow two_ne_zero] at h1
    exact hw₀' (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  have hzC : z ∉ C := fun h => hz0 (hsub z h)
  have hzU : z ∈ U := by
    have hzcl : z ∈ closure U := by
      rw [isEmbedding_inclusion.isInducing.closure_eq_preimage_closure_image]
      exact hqK
    obtain ⟨v, hv, hvU⟩ := mem_closure_iff.1 hzcl _ hC.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzC)
    show z ∈ connectedComponentIn Cᶜ p
    rw [connectedComponentIn_eq hvU, ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hzC
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 hz0
  have hd : HasStrictFDerivAt (fun u : Space => (u 0 * u 1) ^ 2) _ z.1 :=
    ((hasStrictFDerivAt_coord 0 z.1).mul (hasStrictFDerivAt_coord 1 z.1)).pow 2
  refine not_isLocalExtrOn hd ?_ ?_ (w := EuclideanSpace.single 0 1) ?_ (Or.inr ?_)
  · simp [upVector]
  · simp [saddleVector]
    ring_nf
  · simp [hx, hy]
  · filter_upwards [eventually_mem_of_nhds (hUo.mem_nhds hzU)] with u ⟨w, hw, hwu⟩
    rw [← hwu]
    exact hle w hw

end Sutured.Stabilised
