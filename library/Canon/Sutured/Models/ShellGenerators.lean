/-
The Spin^c structures of the generators of the crossed diagrams of the shell.
-/
import Canon.Sutured.Models.ShellDiagram
import Canon.Sutured.Models.ShellTrajectoryBall

/-!
# Generators of the crossed diagrams

The diagram `(a, 0)` has the generators at `± i`.  The trajectory through the crossing `σ i` is
the half meridian on the side `σ` of the middle sphere.  Inside the ball about it the field is
changed by a multiple of a rotation against the field along that half meridian, which removes
both zeros.

## Main results

* `Sutured.Shell.exists_generator_crossed`, `Sutured.Shell.eq_crossing_of_generator`,
  `Sutured.Shell.exists_isGeneratorSpinc_crossed`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

namespace Sutured.Shell

/-- The change of the field about the half meridian on the side `σ`, before weighting. -/
def extraField (a σ : ℝ) (x : Space) : Space :=
  (-2 * σ) • !₂[0, -x 2, x 1] +
    (a * level x) • (‖x‖ • EuclideanSpace.single 0 1 - dirCoord 0 x • x) +
    (a * dirCoord 0 x / (2 * ‖x‖ ^ 2)) • x

/-- The field with the zeros removed on the side `σ`. -/
def cancelledField (a σ : ℝ) (x : Space) : Space :=
  ambientField a 0 x + weight σ x • extraField a σ x

/-- The change before weighting is smooth off the origin. -/
theorem contDiffAt_extraField (a σ : ℝ) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (extraField a σ) x := by
  have h0 := contDiffAt_dirCoord 0 hx
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x := contDiffAt_norm ℝ hx
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : Space => y i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hrot : ContDiff ℝ ∞ fun y : Space => (!₂[0, -y 2, y 1] : Space) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_const, (hp 2).neg, hp 1]
  have h1 : ContDiffAt ℝ ∞ (fun y : Space => (-2 * σ) • (!₂[0, -y 2, y 1] : Space)) x :=
    (hrot.const_smul _).contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun y : Space => a * level y) x :=
    contDiffAt_const.mul contDiff_level.contDiffAt
  have hv : ContDiffAt ℝ ∞
      (fun y : Space => ‖y‖ • (EuclideanSpace.single 0 1 : Space) - dirCoord 0 y • y) x :=
    (hn.smul contDiffAt_const).sub (h0.smul contDiffAt_id)
  have hc : ContDiffAt ℝ ∞ (fun y : Space => a * dirCoord 0 y / (2 * ‖y‖ ^ 2)) x :=
    (contDiffAt_const.mul h0).div (contDiffAt_const.mul (hn.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hx)))
  exact (h1.add (hl.smul hv)).add (hc.smul contDiffAt_id)

/-- The radial part of the change. -/
theorem inner_extraField (a σ : ℝ) {x : Space} (hx : x ≠ 0) :
    ⟪x, extraField a σ x⟫ = a * dirCoord 0 x / 2 := by
  have hn := norm_ne_zero_iff.2 hx
  have h0 : ⟪x, (!₂[0, -x 2, x 1] : Space)⟫ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp only [extraField, inner_add_right, real_inner_smul_right, inner_sub_right, h0,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, conj_trivial, one_mul, dirCoord]
  field_simp
  ring

/-- The change of the field is smooth off the origin. -/
theorem contDiffAt_cancelledField (a σ : ℝ) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (cancelledField a σ) x := by
  exact (contDiffAt_ambientField a 0 hx).add
    ((contDiffAt_weight σ hx).smul (contDiffAt_extraField a σ hx))

/-- The derivative of the twist is not negative. -/
theorem sideTwist_nonneg (z : ℝ) : 0 ≤ sideTwist z := by
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  refine Monotone.deriv_nonneg fun u v huv => ?_
  simp only [turn]
  linarith [Real.smoothTransition.monotone (show u + 1 / 2 ≤ v + 1 / 2 by linarith)]

/-- The sign of the motion between the spheres is that of `z`. -/
theorem mul_push_nonneg (z : ℝ) : 0 ≤ z * push z := by
  rcases le_total z 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (push_nonpos h)
  · have h1 := push_nonpos (neg_nonpos.2 h)
    rw [push_neg] at h1
    exact mul_nonneg h (by linarith)

/-- With the extra field the field has no zero. -/
theorem cancelledField_ne_zero {a σ : ℝ} (ha : a ≠ 0) (hσ : σ ^ 2 = 1) (p : Shell) :
    cancelledField a σ p.val ≠ 0 := by
  intro h
  set x := p.val with hxdef
  have hx : x ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set φ := weight σ x with hφdef
  set X := dirCoord 0 x with hX
  set Y := dirCoord 1 x with hY
  set Z := axial x with hZ
  set s := level x with hs
  have hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = 1 := sum_dirCoord_sq hx
  have hcoord : x 0 = X * ‖x‖ ∧ x 1 = Y * ‖x‖ ∧ x 2 = Z * ‖x‖ := by
    simp [X, Y, Z, axial, dirCoord, div_mul_cancel₀ _ hn]
  rcases (weight_nonneg σ x).eq_or_lt with hφ | hφ
  · rw [cancelledField, ← hφ, zero_smul, add_zero, ambientField_eq_zero_iff a 0 hx] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [weight_eq_one h1 (by simp [dirCoord, h2]) (by simp [dirCoord, h3])] at hφ
    exact zero_ne_one hφ
  -- the radial component
  have hR : levelRate a 0 x + φ * (a * X) = 0 := by
    have h0 := congrArg (fun v : Space => ⟪x, v⟫) h
    simp only [cancelledField, inner_add_right, real_inner_smul_right, inner_zero_right,
      inner_ambientField a 0 hx, inner_extraField a σ hx, ← hφdef, ← hX] at h0
    linarith
  have hc : ∀ i : Fin 3, ‖x‖ * (if i = 2 then 1 else 0) - Z * x i +
      φ * ((-2 * σ) * (!₂[0, -x 2, x 1] : Space) i +
        (a * s) * (‖x‖ * (if i = 0 then 1 else 0) - X * x i)) = 0 := fun i => by
    have h0 := congrArg (fun v : Space => v i) h
    simp only [cancelledField, extraField, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ambientField_apply, ← hX, ← hs, ← hφdef, ← hZ,
      PiLp.zero_apply] at h0
    have hl : levelRate a 0 x = -(φ * (a * X)) := by linarith
    rw [hl] at h0
    refine Eq.trans ?_ h0
    ring
  have e0 : -(Z * X) + φ * (a * s * (1 - X ^ 2)) = 0 := by
    have := hc 0
    simp [hcoord.1] at this
    exact mul_right_cancel₀ hn (by rw [zero_mul]; linear_combination this)
  have e1 : -(Z * Y) + φ * (2 * σ * Z - a * s * X * Y) = 0 := by
    have := hc 1
    simp [hcoord.2.1, hcoord.2.2] at this
    exact mul_right_cancel₀ hn (by rw [zero_mul]; linear_combination this)
  have e2 : 1 - Z ^ 2 + φ * (-2 * σ * Y - a * s * X * Z) = 0 := by
    have := hc 2
    simp [hcoord.2.1, hcoord.2.2] at this
    exact mul_right_cancel₀ hn (by rw [zero_mul]; linear_combination this)
  have hR' : s * push Z + (1 - s ^ 2) * (a * X * sideTwist Z) + φ * (a * X) = 0 := by
    rw [← hR, levelRate, twistRate]
    ring
  have hτ := sideTwist_nonneg Z
  have hs1 : 0 ≤ 1 - s ^ 2 := by
    linarith [(sq_le_one_iff_abs_le_one _).2 (abs_level_val_le p)]
  have hone : σ * Y ≥ 0 → s = 0 → X = 0 → φ = 1 := fun hy h1 h2 => weight_eq_one h1 h2 hy
  rcases eq_or_ne Z 0 with hz | hz
  · have hs0 : s = 0 := by
      by_contra hne
      have hX1 : 1 - X ^ 2 = 0 := by
        simpa [hz, show φ ≠ 0 from hφ.ne', ha, hne] using e0
      have hY0 : Y = 0 := by
        have : Y ^ 2 = 0 := by rw [hz] at hsum; linarith
        exact sq_eq_zero_iff.1 this
      simp [hz, hY0] at e2
    have hX0 : X = 0 := by
      rw [hs0] at hR'
      have : a * X * (sideTwist Z + φ) = 0 := by linear_combination hR'
      rcases mul_eq_zero.1 this with h' | h'
      · exact (mul_eq_zero.1 h').resolve_left ha
      · linarith
    rw [hz, hs0] at e2
    have hy : 0 < σ * Y := by nlinarith
    rw [hone hy.le hs0 hX0] at e2
    rw [hz, hX0] at hsum
    nlinarith
  · have hY2 : Y = 2 * σ * φ * (1 - X ^ 2) := by
      have : Z * (Y - 2 * σ * φ * (1 - X ^ 2)) = 0 := by
        linear_combination (-(1 - X ^ 2)) * e1 - (X * Y) * e0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hz)
    rcases eq_or_ne X 0 with hX0 | hX0
    · have hs0 : s = 0 := by simpa [hX0, show φ ≠ 0 from hφ.ne', ha] using e0
      have hy : σ * Y = 2 * φ := by rw [hY2, hX0]; linear_combination (2 * φ) * hσ
      have h1 := hone (by linarith) hs0 hX0
      have : Y ^ 2 = 4 := by rw [hY2, hX0, h1]; linear_combination 4 * hσ
      rw [hX0] at hsum
      linarith [sq_nonneg Z]
    · have hX1 : 0 < 1 - X ^ 2 := by nlinarith [sq_nonneg Y, sq_pos_of_ne_zero hz]
      have h1 : 0 ≤ (a * X * s * push Z) * (φ * (1 - X ^ 2)) := by
        rw [show (a * X * s * push Z) * (φ * (1 - X ^ 2)) = X ^ 2 * (Z * push Z) by
          linear_combination (X * push Z) * e0]
        exact mul_nonneg (sq_nonneg _) (mul_push_nonneg Z)
      have h2 := nonneg_of_mul_nonneg_left h1 (mul_pos hφ hX1)
      have h3 : 0 < φ * (a * X) ^ 2 := mul_pos hφ (sq_pos_of_ne_zero (mul_ne_zero ha hX0))
      have h4 : a * X * s * push Z + (1 - s ^ 2) * (a * X) ^ 2 * sideTwist Z +
          φ * (a * X) ^ 2 = 0 := by linear_combination (a * X) * hR'
      linarith [mul_nonneg (mul_nonneg hs1 (sq_nonneg (a * X))) hτ]

/-- Off the ball the field is not changed. -/
theorem cancelledField_eq_of_not_mem (a : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {p : Shell}
    (hp : p ∉ meridianBall σ hσ) : vector (cancelledField a σ) p = field a 0 p := by
  have h0 : weight σ p.val = 0 :=
    (weight_nonneg σ p.val).eq_or_lt.elim Eq.symm fun h =>
      absurd (mem_meridianBall_of_weight_pos hσ h) hp
  unfold field vector
  rw [cancelledField, h0, zero_smul, add_zero]

/-- The field with the zeros removed is a field of a `Spin^c` structure. -/
theorem isBoundaryCompatible_cancelledField {a σ : ℝ} (ha : a ≠ 0) (hσ : σ ^ 2 = 1) :
    sutures.IsBoundaryCompatible fun p => vector (cancelledField a σ) p := by
  refine ⟨(contMDiff_vector fun x hx => contDiffAt_cancelledField a σ hx).continuous,
    fun p h => cancelledField_ne_zero ha hσ p ?_, fun p => ?_, rfl⟩
  · rw [← mvfderiv_vector (cancelledField a σ) p]
    exact (congrArg _ h).trans (map_zero _)
  · by_cases hp : p ∈ (𝓡∂ 3).boundary Shell
    · have h0 : weight σ p.val = 0 := by
        refine (weight_nonneg σ p.val).eq_or_lt.elim Eq.symm fun h => ?_
        have := (of_weight_pos h).1
        rcases (mem_boundary_iff p).1 hp with h' | h' <;>
          nlinarith [sq_nonneg (dirCoord 0 p.val)]
      have he : vector (cancelledField a σ) p = field a 0 p := by
        unfold field vector
        rw [cancelledField, h0, zero_smul, add_zero]
      show sutures.IsBoundaryVector p (vector (cancelledField a σ) p)
      rw [he]
      exact isBoundaryVector_field a 0 p
    · refine ⟨fun h => absurd ((mem_rPlus_sutures p).1 h.1).1 hp,
        fun h => absurd ((mem_rMinus_sutures p).1 h.1).1 hp, fun i z t _ h => ?_⟩
      exact absurd (h ▸ collar_mem_boundary i (z, t)) hp

/-- The point of the middle sphere at time `t` on the trajectory through `σ i`. -/
def crossingCurve {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) : Shell :=
  mk (Real.sqrt 2 • !₂[0, σ / Real.cosh t, Real.tanh t]) (by
    have h : ‖(!₂[0, σ / Real.cosh t, Real.tanh t] : Space)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs, div_pow, hσ, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos t).ne']
      linear_combination -(Real.cosh_sq_sub_sinh_sq t)
    show 0 ≤ gauge _
    rw [gauge, level, norm_smul, h, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt two_pos.le]
    norm_num)

/-- The norm of a point of the trajectory. -/
theorem norm_crossingCurve {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    ‖(crossingCurve hσ t).val‖ = Real.sqrt 2 := by
  refine (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt two_pos.le]
  simp [crossingCurve, sq_abs, mul_pow, div_pow, hσ, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  linear_combination -(Real.cosh_sq_sub_sinh_sq t)

/-- The level and the direction along the trajectory. -/
theorem crossingCurve_coords {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    level (crossingCurve hσ t).val = 0 ∧ dirCoord 0 (crossingCurve hσ t).val = 0 ∧
      dirCoord 1 (crossingCurve hσ t).val = σ / Real.cosh t ∧
      axial (crossingCurve hσ t).val = Real.tanh t := by
  have h := norm_crossingCurve hσ t
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨by rw [level, h, Real.sq_sqrt two_pos.le, sub_self], ?_, ?_, ?_⟩ <;>
    simp only [axial, dirCoord, h] <;> simp [crossingCurve, h2]

/-- It is a trajectory of the field. -/
theorem isMIntegralCurve_crossingCurve (a : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsMIntegralCurve (crossingCurve hσ) (field a 0) := by
  suffices hon : IsMIntegralCurveOn (crossingCurve hσ) (vector (ambientField a 0)) univ from
    fun t => (hon t trivial).hasMFDerivAt univ_mem
  rw [isMIntegralCurveOn_iff]
  intro t _
  obtain ⟨hs, h0, -, hz⟩ := crossingCurve_coords hσ t
  have hrate : levelRate a 0 (crossingCurve hσ t).val = 0 := by
    simp [levelRate, twistRate, hs, h0]
  have hc := Real.cosh_pos t
  have hsech : HasDerivAt (fun r => (Real.cosh r)⁻¹) (-(Real.tanh t * (Real.cosh t)⁻¹)) t := by
    refine ((Real.hasDerivAt_cosh t).inv hc.ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun r i => (crossingCurve hσ r).val i) (hasDerivAt_pi.2 fun i => ?_)).hasDerivWithinAt
  show HasDerivAt (fun r => (crossingCurve hσ r).val i)
    (ambientField a 0 (crossingCurve hσ t).val i) t
  rw [ambientField_apply, hrate, hz, norm_crossingCurve]
  fin_cases i
  · simpa [crossingCurve] using hasDerivAt_const t (0 : ℝ)
  · refine (((hsech.const_mul σ).const_mul (Real.sqrt 2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    · simp [crossingCurve]; ring
    · simp [crossingCurve, div_eq_mul_inv]
  · refine (((hasDerivAt_tanh t).const_mul (Real.sqrt 2)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    · simp [crossingCurve]; ring
    · simp [crossingCurve]

/-- The crossing `σ i` of the diagram `(a, 0)`. -/
def crossing {σ : ℝ} (hσ : σ ^ 2 = 1) : Equator :=
  ⟨(σ : ℂ) * Complex.I, mul_ne_zero
    (Complex.ofReal_ne_zero.2 fun h => by simp [h] at hσ) Complex.I_ne_zero⟩

/-- The trajectory passes through the crossing at time zero. -/
theorem crossingCurve_zero {σ : ℝ} (hσ : σ ^ 2 = 1) :
    crossingCurve hσ 0 = equator (crossing hσ) := by
  refine Shell.ext ?_
  have hq : Complex.normSq (crossing hσ : ℂ) = 1 := by
    simp [crossing, Complex.normSq_apply, ← pow_two, hσ]
  rw [val_equator, equatorPoint, hq, crossingCurve, val_mk, stretch]
  norm_num
  rw [flat_apply]
  simp [crossing]

/-- Each of `± i` is a generator of the crossed diagram. -/
theorem exists_generator_crossed {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ x : (diagram a 0 h).Generator,
      (x : (diagram a 0 h).SymProduct) = SymmetricProductSpace.mk fun _ => crossing hσ := by
  have hmem : crossing hσ ∈ Manifold3.circleSet (diagram a 0 h).lower ∩
      Manifold3.circleSet (diagram a 0 h).upper := by
    rw [circleSet_inter_eq h]
    show (crossing hσ : ℂ) = Complex.I ∨ (crossing hσ : ℂ) = -Complex.I
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp [crossing]
  obtain ⟨hl, hu⟩ := hmem
  obtain ⟨i, hl⟩ := mem_iUnion.1 hl
  obtain ⟨j, hu⟩ := mem_iUnion.1 hu
  exact ⟨⟨SymmetricProductSpace.mk fun _ => crossing hσ,
    ⟨fun _ => crossing hσ, fun k => (Subsingleton.elim (α := Fin 1) i k) ▸ hl, rfl⟩,
    ⟨fun _ => crossing hσ, fun k => (Subsingleton.elim (α := Fin 1) j k) ▸ hu, rfl⟩⟩, rfl⟩

/-- There are no other generators. -/
theorem eq_crossing_of_generator {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) (x : (diagram a 0 h).Generator) :
    ∃ (σ : ℝ) (hσ : σ ^ 2 = 1),
      (x : (diagram a 0 h).SymProduct) = SymmetricProductSpace.mk fun _ => crossing hσ := by
  obtain ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩ := x.2
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  have hone : ∀ k : Fin (diagram a 0 h).size, p k = p (0 : Fin 1) := fun k =>
    congrArg p (Subsingleton.elim (α := Fin 1) k 0)
  have hmem : p (0 : Fin 1) ∈ Manifold3.circleSet (diagram a 0 h).lower ∩
      Manifold3.circleSet (diagram a 0 h).upper :=
    ⟨mem_iUnion.2 ⟨(0 : Fin 1), hp _⟩, mem_iUnion.2 ⟨(0 : Fin 1), hone (τ (0 : Fin 1)) ▸ hq _⟩⟩
  rw [circleSet_inter_eq h] at hmem
  rcases hmem with hm | hm
  · refine ⟨1, one_pow 2, hpx.symm.trans (congrArg _ (funext fun k => (hone k).trans ?_))⟩
    exact Subtype.ext (hm.trans (by simp [crossing]))
  · refine ⟨-1, by norm_num, hpx.symm.trans (congrArg _ (funext fun k => (hone k).trans ?_))⟩
    exact Subtype.ext (hm.trans (by simp [crossing]))

/-- The crossings on the two sides give different generators. -/
theorem mk_crossing_ne {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) :
    (SymmetricProductSpace.mk fun _ => crossing (one_pow 2) : (diagram a 0 h).SymProduct) ≠
      SymmetricProductSpace.mk fun _ => crossing (σ := -1) (by norm_num) := fun he => by
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
  have := congrArg (fun w : Equator => (w : ℂ).im) (congrFun hτ (0 : Fin 1))
  change (crossing (σ := -1) (by norm_num) : ℂ).im = (crossing (one_pow 2) : ℂ).im at this
  simp [crossing] at this
  norm_num at this

/-- Each of the two generators of a crossed diagram has a `Spin^c` structure: the class of the
field with the two zeros cancelled along its trajectory. -/
theorem isGeneratorSpinc_crossed {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (x : (diagram a 0 h).Generator)
    (hx : (x : (diagram a 0 h).SymProduct) = SymmetricProductSpace.mk fun _ => crossing hσ) :
    ∃ s, (diagram a 0 h).IsGeneratorSpinc x s := by
  have ha : a ≠ 0 := fun ha => h (by rw [ha])
  refine ⟨_, fun _ => crossing hσ, fun _ => meridianBall σ hσ, fun _ => crossingCurve hσ, hx.symm,
    fun _ => isInteriorBall_meridianBall hσ,
    fun k l hkl => absurd (Subsingleton.elim (α := Fin 1) k l) hkl,
    fun _ => ⟨isMIntegralCurve_crossingCurve a hσ, crossingCurve_zero hσ, ?_⟩,
    fun p => vector (cancelledField a σ) p, isBoundaryCompatible_cancelledField ha hσ,
    fun p hp => ?_, rfl⟩
  · refine closure_subset_interior_meridianBall hσ ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨hs, h0, h1, -⟩ := crossingCurve_coords hσ t
    refine ⟨hs, h0, ?_⟩
    rw [h1, ← mul_div_assoc, ← pow_two, hσ]
    exact (one_div_pos.2 (Real.cosh_pos t)).le
  · exact cancelledField_eq_of_not_mem a hσ fun hm =>
      hp (mem_iUnion.2 ⟨(0 : Fin 1), hm⟩)

/-- A crossed diagram has a generator with a `Spin^c` structure. -/
theorem exists_isGeneratorSpinc_crossed {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) :
    ∃ x s, (diagram a 0 h).IsGeneratorSpinc x s := by
  obtain ⟨x, hx⟩ := exists_generator_crossed h (σ := 1) (one_pow 2)
  exact ⟨x, isGeneratorSpinc_crossed h (one_pow 2) x hx⟩

end Sutured.Shell
