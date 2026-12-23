/-
The shell with one suture on each sphere.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Sutured.Models.BallExample
import Canon.Sutured.Models.ShellManifold

/-!
# The shell with two sutures

Each of the two boundary spheres of the shell carries one suture along its equator; on either
sphere `R₊` is the upper cap and `R₋` the lower one.  The outer suture runs counterclockwise seen
from above and the inner one clockwise, as the two spheres have opposite boundary orientations.
The result is balanced.

## Main definitions

* `Sutured.Shell.sutures`: the sutured structure on the shell.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold Filter
open Sutured.Test (bandPoint norm_bandPoint bandPoint_apply_two contMDiff_bandPoint)

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'

/-- The radii of the two spheres, the outer one first. -/
def radius (i : Fin 2) : ℝ := if i = 0 then Real.sqrt 3 else 1

/-- The sign of the level on the two spheres. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The circle, reversed on the inner sphere. -/
def turned (i : Fin 2) : Circle ≃ₜ Circle :=
  if i = 0 then Homeomorph.refl Circle else Homeomorph.inv Circle

theorem radius_pos (i : Fin 2) : 0 < radius i := by
  unfold radius; split_ifs <;> positivity

theorem side_mul_side (i : Fin 2) : side i * side i = 1 := by
  unfold side; split_ifs <;> norm_num

theorem radius_injective : Function.Injective radius := by
  have h : Real.sqrt 3 ≠ 1 := fun h => by norm_num at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [radius] at hij ⊢ <;>
    first | exact h hij | exact h hij.symm

theorem re_turned (i : Fin 2) (z : Circle) : (turned i z : ℂ).re = (z : ℂ).re := by
  unfold turned; split_ifs <;> simp [Circle.coe_inv_eq_conj]

theorem im_turned (i : Fin 2) (z : Circle) : (turned i z : ℂ).im = side i * (z : ℂ).im := by
  unfold turned side; split_ifs <;> simp [Circle.coe_inv_eq_conj]

theorem turned_mul_exp (i : Fin 2) (z : Circle) (s : ℝ) :
    turned i (z * Circle.exp s) = turned i z * Circle.exp (side i * s) := by
  unfold turned side; split_ifs <;> simp [mul_comm]

theorem contMDiff_turned (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 1) ∞ (turned i) := by
  unfold turned
  split_ifs
  · exact contMDiff_id
  · exact contMDiff_inv _ _

/-- The point of space at the parameters `p` of the collar of the suture `i`. -/
def collarPoint (i : Fin 2) (p : Circle × ℝ) : Space :=
  radius i • bandPoint (turned i p.1, p.2)

theorem norm_collarPoint (i : Fin 2) (p : Circle × ℝ) : ‖collarPoint i p‖ = radius i := by
  rw [collarPoint, norm_smul, norm_bandPoint, mul_one, Real.norm_of_nonneg (radius_pos i).le]

theorem collarPoint_two (i : Fin 2) (p : Circle × ℝ) :
    collarPoint i p 2 = radius i * (p.2 / Real.sqrt (1 + p.2 ^ 2)) := by
  simp [collarPoint, bandPoint_apply_two]

theorem level_of_norm_eq {x : Space} {i : Fin 2} (h : ‖x‖ = radius i) : level x = side i := by
  rw [level, h]
  unfold radius side
  split_ifs <;> norm_num

theorem norm_eq_radius_iff {x : Space} {i : Fin 2} : ‖x‖ = radius i ↔ level x = side i := by
  refine ⟨level_of_norm_eq, fun h => ?_⟩
  have h2 : ‖x‖ ^ 2 = radius i ^ 2 := by
    have h0 := level_of_norm_eq (x := radius i • EuclideanSpace.single 0 (1 : ℝ)) (i := i)
      (by simp [norm_smul, abs_of_pos (radius_pos i)])
    unfold level at h h0
    rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (radius_pos i).le] at h0
    linarith
  exact (pow_left_inj₀ (norm_nonneg x) (radius_pos i).le two_ne_zero).1 h2

theorem mem_boundary_iff_exists_radius (p : Shell) :
    p ∈ (𝓡∂ 3).boundary Shell ↔ ∃ i, ‖p.val‖ = radius i := by
  rw [mem_boundary_iff, Fin.exists_fin_two, norm_eq_radius_iff, norm_eq_radius_iff]
  simp [side]

theorem mem_carrier_of_norm_eq {x : Space} {i : Fin 2} (h : ‖x‖ = radius i) : x ∈ carrier := by
  show 0 ≤ gauge x
  rw [gauge, level_of_norm_eq h, sq, side_mul_side, sub_self]

/-- The collar of the suture `i`. -/
def collar (i : Fin 2) (p : Circle × ℝ) : Shell :=
  mk (collarPoint i p) (mem_carrier_of_norm_eq (norm_collarPoint i p))

theorem contMDiff_collar (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (collar i) := by
  refine contMDiff_mk ?_
  exact (contDiff_id.const_smul (radius i)).comp_contMDiff
    (contMDiff_bandPoint.comp (((contMDiff_turned i).comp contMDiff_fst).prodMk contMDiff_snd))

theorem isEmbedding_collar (i : Fin 2) : Topology.IsEmbedding (collar i) := by
  have h1 : Topology.IsEmbedding bandPoint := by
    exact ClosedBall.isEmbedding_val.comp Sutured.Test.band_isEmbedding
  have h2 : Topology.IsEmbedding (collarPoint i) :=
    ((Homeomorph.smulOfNeZero (radius i) (radius_pos i).ne').isEmbedding.comp
      (h1.comp ((turned i).isEmbedding.prodMap Topology.IsEmbedding.id)))
  exact h2.codRestrict carrier fun p => mem_carrier_of_norm_eq (norm_collarPoint i p)

/-- The height of a point relative to the radius of its sphere. -/
def latitude (p : Shell) : ℝ := p.val 2 / ‖p.val‖

theorem continuous_latitude : Continuous latitude :=
  ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp continuous_val).div
    continuous_val.norm fun p => (norm_val_pos p).ne'

theorem latitude_collar (i : Fin 2) (p : Circle × ℝ) :
    latitude (collar i p) = p.2 / Real.sqrt (1 + p.2 ^ 2) := by
  rw [latitude, collar, val_mk, norm_collarPoint, collarPoint_two,
    mul_div_cancel_left₀ _ (radius_pos i).ne']

theorem latitude_collar_lt_iff (i : Fin 2) (p : Circle × ℝ) (t : ℝ) :
    latitude (collar i p) < t / Real.sqrt (1 + t ^ 2) ↔ p.2 < t := by
  rw [latitude_collar]
  exact Sutured.Test.strictMono_heightFun.lt_iff_lt

theorem heightFun_neg_one : (-1 : ℝ) / Real.sqrt (1 + (-1) ^ 2) = -(Real.sqrt 2)⁻¹ := by
  rw [neg_sq, one_pow, neg_div, one_div, one_add_one_eq_two]

/-- The caps of the two spheres above latitude `1/√2` for `σ = 1`, below `-1/√2` for `σ = -1`. -/
def caps (σ : ℝ) : Set Shell :=
  {p | p ∈ (𝓡∂ 3).boundary Shell ∧ (Real.sqrt 2)⁻¹ ≤ σ * latitude p}

theorem isClosed_caps (σ : ℝ) : IsClosed (caps σ) :=
  ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).inter
    (isClosed_le continuous_const (continuous_const.mul continuous_latitude))

theorem collar_mem_boundary (i : Fin 2) (p : Circle × ℝ) :
    collar i p ∈ (𝓡∂ 3).boundary Shell :=
  (mem_boundary_iff_exists_radius _).2 ⟨i, norm_collarPoint i p⟩

theorem collar_mem_caps_one (i : Fin 2) (p : Circle × ℝ) : collar i p ∈ caps 1 ↔ 1 ≤ p.2 := by
  show _ ∧ _ ↔ _
  rw [and_iff_right (collar_mem_boundary i p), one_mul, latitude_collar,
    ← Sutured.Test.heightFun_one]
  exact Sutured.Test.strictMono_heightFun.le_iff_le

theorem collar_mem_caps_neg (i : Fin 2) (p : Circle × ℝ) :
    collar i p ∈ caps (-1) ↔ p.2 ≤ -1 := by
  show _ ∧ _ ↔ _
  rw [and_iff_right (collar_mem_boundary i p), neg_one_mul, latitude_collar, le_neg,
    ← heightFun_neg_one]
  exact Sutured.Test.strictMono_heightFun.le_iff_le (b := -1)

theorem exists_collar_eq {p : Shell} {i : Fin 2} (hp : ‖p.val‖ = radius i)
    (h : |latitude p| < 1) : ∃ q, collar i q = p := by
  have hsq : p.val 2 ^ 2 < ‖p.val‖ ^ 2 := by
    rw [← sq_abs]
    refine pow_lt_pow_left₀ ?_ (abs_nonneg _) two_ne_zero
    rw [latitude, abs_div, abs_norm, div_lt_one (norm_val_pos p)] at h
    exact h
  have hs : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = ‖p.val‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  set r := Real.sqrt (p.val 0 ^ 2 + p.val 1 ^ 2) with hr
  have hrr : r ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by linarith)
  let w : ℂ := ⟨p.val 0 / r, p.val 1 / r⟩
  have hw : w ∈ Submonoid.unitSphere ℂ := by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, w]
    rw [Complex.norm_eq_sqrt_sq_add_sq, div_pow, div_pow, ← add_div, ← hrr,
      div_self (pow_pos hrpos 2).ne', Real.sqrt_one]
  set z₀ : Circle := ⟨w, hw⟩ with hz₀
  refine ⟨((turned i).symm z₀, p.val 2 / r), Shell.ext ?_⟩
  have hsqrt : Real.sqrt (1 + (p.val 2 / r) ^ 2) = radius i / r := by
    rw [show 1 + (p.val 2 / r) ^ 2 = (radius i / r) ^ 2 by
      rw [← hp, div_pow, div_pow, eq_div_iff (pow_pos hrpos 2).ne', add_mul, one_mul,
        div_mul_cancel₀ _ (pow_pos hrpos 2).ne']
      linarith, Real.sqrt_sq (div_nonneg (radius_pos i).le hrpos.le)]
  have hri := (radius_pos i).ne'
  show collarPoint i _ = p.val
  ext j
  fin_cases j <;> simp [collarPoint, bandPoint, hsqrt, (turned i).apply_symm_apply] <;>
    field_simp <;> simp [hz₀, w] <;> field_simp

/-- The velocity of a curve in the shell, seen in space. -/
theorem mvfderiv_val_velocity {c : ℝ → Shell} {s₀ : ℝ} {p : Shell} (hc0 : c s₀ = p)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀) {w : Space}
    (hw : HasDerivAt (fun s => (c s).val) w s₀) :
    mvfderiv (𝓡∂ 3) val p (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_val (c s₀)).mdifferentiableAt (by simp)) hc
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) (val ∘ c) s₀ = fderiv ℝ (val ∘ c) s₀ := mfderiv_eq_fderiv
  have h3 := congrArg (fun L => L (1 : ℝ)) h1
  simp only [mvfderiv] at h3
  rw [hc0] at h3
  refine h3.symm.trans ?_
  rw [h2]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)

/-- The velocity of a collar along the circle, in space. -/
def collarTurn (i : Fin 2) (z : Circle) (t : ℝ) : Space :=
  (radius i * (Real.sqrt (1 + t ^ 2))⁻¹) • !₂[-(z : ℂ).im, side i * (z : ℂ).re, 0]

/-- The velocity of a collar upwards, in space. -/
def collarRise (i : Fin 2) (z : Circle) (t : ℝ) : Space :=
  (radius i * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3) •
    !₂[-(t * (turned i z : ℂ).re), -(t * (turned i z : ℂ).im), 1]

theorem hasDerivAt_collarPoint_turn (i : Fin 2) (z : Circle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => collarPoint i (z * Circle.exp s, t)) (collarTurn i z t) 0 := by
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  set σ := side i
  set ρ := radius i
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hσ : σ * σ = 1 := side_mul_side i
  refine Sutured.Test.hasDerivAt_euclidean fun j => ?_
  have hc : HasDerivAt (fun s : ℝ => Real.cos (σ * s)) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (σ * s)) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).sin
  fin_cases j
  · have := ((hc.const_mul x).sub (hs.const_mul (σ * y))).const_mul (ρ * r)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    · simp [collarTurn, x, y, ρ, r]
      left
      linear_combination (z : ℂ).im * hσ
    · simp [collarPoint, bandPoint, turned_mul_exp, re_turned, im_turned, x, y, σ, ρ, r,
        Circle.coe_exp, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re]
      ring
  · have := ((hs.const_mul x).add (hc.const_mul (σ * y))).const_mul (ρ * r)
    refine (this.congr_deriv (show _ = ρ * r * (σ * x) by ring)
      |>.congr_deriv (by simp [collarTurn, x, ρ, r, σ])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [collarPoint, bandPoint, turned_mul_exp, re_turned, im_turned, x, y, σ, ρ, r,
      Circle.coe_exp, -Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_im]
    ring
  · simpa [collarPoint, collarTurn, bandPoint, ρ, r] using
      hasDerivAt_const (0 : ℝ) (ρ * (r * t))

theorem hasDerivAt_collarPoint_rise (i : Fin 2) (z : Circle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => collarPoint i (z, s)) (collarRise i z t) t := by
  refine Sutured.Test.hasDerivAt_euclidean fun j => ?_
  have h := Sutured.Test.hasDerivAt_sqrt_inv t
  have hr2 : (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  fin_cases j
  · refine ((h.mul_const (turned i z : ℂ).re).const_mul (radius i)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp [collarRise]; ring
    · simp [collarPoint, bandPoint]
  · refine ((h.mul_const (turned i z : ℂ).im).const_mul (radius i)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp [collarRise]; ring
    · simp [collarPoint, bandPoint]
  · refine ((h.mul (hasDerivAt_id t)).const_mul (radius i)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp [collarRise]
      left
      rw [← inv_pow]
      linear_combination (-(Real.sqrt (1 + t ^ 2))⁻¹) * hr2
    · simp [collarPoint, bandPoint]

/-- A vector with positive product with the position times the side, followed by the two
velocities of a collar, has positive determinant. -/
theorem det_collar_pos (i : Fin 2) (z : Circle) (t : ℝ) {u : Space}
    (hu : 0 < side i * ⟪collarPoint i (z, t), u⟫) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![u, collarTurn i z t, collarRise i z t] := by
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hrpos : 0 < r := by positivity
  have hxy : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have hσ := side_mul_side i
  have hu' : 0 < side i * (radius i * r) *
      (u 0 * (z : ℂ).re + u 1 * (side i * (z : ℂ).im) + u 2 * t) := by
    refine hu.trans_eq ?_
    simp [collarPoint, bandPoint, re_turned, im_turned, r, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, collarTurn, collarRise, re_turned, im_turned, ← hr]
  refine (mul_pos (mul_pos (radius_pos i) (pow_pos hrpos 3)) hu').trans_eq ?_
  linear_combination (radius i ^ 2 * r ^ 4 * u 1 * (z : ℂ).im) * hσ -
    (radius i ^ 2 * side i * r ^ 4 * t * u 2) * hxy

/-- An outward vector, the velocity along the collar and the velocity upwards make a positive
frame. -/
theorem positive_collar (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (collar i (z, t)) ν) :
    IsPositiveFrame orientation (collar i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos _ ?_
  have hA : mvfderiv (𝓡∂ 3) val (collar i (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      collarTurn i z t :=
    mvfderiv_val_velocity (by simp)
      ((((contMDiff_collar i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp))
      (hasDerivAt_collarPoint_turn i z t)
  have hB : mvfderiv (𝓡∂ 3) val (collar i (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)) = collarRise i z t :=
    mvfderiv_val_velocity (c := fun s : ℝ => collar i (z, s)) (s₀ := t) rfl
      ((((contMDiff_collar i).comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
        (by simp))
      (hasDerivAt_collarPoint_rise i z t)
  have hb : gauge (collar i (z, t)).val = 0 :=
    (isBoundaryPoint_iff _).1 (collar_mem_boundary i (z, t))
  have hN := (isOutwardPointing_iff hb ν).1 hν
  rw [show level (collar i (z, t)).val = side i from
    level_of_norm_eq (norm_collarPoint i _)] at hN
  refine (det_collar_pos i z t hN).trans_eq (congrArg _ ?_)
  funext j
  fin_cases j
  exacts [rfl, hA.symm, hB.symm]

theorem range_collar_subset (i : Fin 2) : range (collar i) ⊆ (𝓡∂ 3).boundary Shell := by
  rintro _ ⟨p, rfl⟩
  exact collar_mem_boundary i p

theorem disjoint_range_collar :
    Pairwise fun i j => Disjoint (range (collar i)) (range (collar j)) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro x ⟨p, hp⟩ ⟨q, hq⟩
  have h : collarPoint i p = collarPoint j q := congrArg val (hp.trans hq.symm)
  have h' := congrArg norm h
  rw [norm_collarPoint, norm_collarPoint] at h'
  exact hij (radius_injective h')

theorem inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < (1 : ℝ) :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_sqrt_two)

theorem exists_collar_eq_of_mem_boundary {p : Shell} (hp : p ∈ (𝓡∂ 3).boundary Shell)
    (h : |latitude p| ≤ (Real.sqrt 2)⁻¹) : ∃ i q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ collar i q = p ∧
      (|latitude p| < (Real.sqrt 2)⁻¹ → q.2 ∈ Ioo (-1 : ℝ) 1) := by
  obtain ⟨i, hi⟩ := (mem_boundary_iff_exists_radius p).1 hp
  obtain ⟨q, rfl⟩ := exists_collar_eq hi (h.trans_lt inv_sqrt_two_lt_one)
  rw [latitude_collar, ← Sutured.Test.heightFun_one, abs_le] at h
  refine ⟨i, q, ⟨?_, Sutured.Test.strictMono_heightFun.le_iff_le.1 h.2⟩, rfl, fun h' => ?_⟩
  · refine Sutured.Test.strictMono_heightFun.le_iff_le.1 ?_
    rw [← neg_div] at h
    simpa using h.1
  · rw [latitude_collar, ← Sutured.Test.heightFun_one, abs_lt] at h'
    refine ⟨Sutured.Test.strictMono_heightFun.lt_iff_lt.1 ?_,
      Sutured.Test.strictMono_heightFun.lt_iff_lt.1 h'.2⟩
    rw [← neg_div] at h'
    simpa using h'.1

/-- The shell with one suture along the equator of each sphere. -/
def sutures : SuturedManifold orientation where
  numAnnuli := 2
  collar i := ⟨collar i, contMDiff_collar i⟩
  collar_isEmbedding := isEmbedding_collar
  collar_subset := range_collar_subset
  collar_disjoint := disjoint_range_collar
  tori := ∅
  rPlus := caps 1
  rMinus := caps (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_caps _
  isClosed_rMinus := isClosed_caps _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    ext x
    constructor
    · intro hx
      by_cases h : |latitude x| < (Real.sqrt 2)⁻¹
      · obtain ⟨i, q, -, rfl, hq⟩ := exists_collar_eq_of_mem_boundary hx h.le
        exact Or.inr (mem_iUnion.2 ⟨i, q, hq h, rfl⟩)
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ⟨hx, by simpa using h'⟩, Or.inr ⟨hx, by simpa using h'⟩]
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact collar_mem_boundary i p]
  mem_rPlus_iff := collar_mem_caps_one
  mem_rMinus_iff := collar_mem_caps_neg
  positive := positive_collar

theorem numAnnuli_sutures : sutures.numAnnuli = 2 := rfl

theorem mem_rPlus_sutures (p : Shell) :
    p ∈ sutures.rPlus ↔ p ∈ (𝓡∂ 3).boundary Shell ∧ (Real.sqrt 2)⁻¹ ≤ latitude p := by
  simp [sutures, caps]

theorem mem_rMinus_sutures (p : Shell) :
    p ∈ sutures.rMinus ↔ p ∈ (𝓡∂ 3).boundary Shell ∧ latitude p ≤ -(Real.sqrt 2)⁻¹ := by
  simp [sutures, caps, le_neg]

theorem mem_annuli_sutures (p : Shell) :
    p ∈ sutures.annuli ↔ p ∈ (𝓡∂ 3).boundary Shell ∧ |latitude p| ≤ (Real.sqrt 2)⁻¹ := by
  constructor
  · intro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    change Fin 2 at i
    refine ⟨collar_mem_boundary i q, ?_⟩
    show |latitude (collar i q)| ≤ _
    rw [latitude_collar, ← Sutured.Test.heightFun_one, abs_le, ← neg_div]
    refine ⟨?_, Sutured.Test.strictMono_heightFun.monotone hq.2⟩
    simpa using Sutured.Test.strictMono_heightFun.monotone hq.1
  · rintro ⟨hp, h⟩
    obtain ⟨i, q, hq, rfl, -⟩ := exists_collar_eq_of_mem_boundary hp h
    exact mem_iUnion.2 ⟨i, q, hq, rfl⟩

theorem suture_sutures_val (i : Fin 2) (z : Circle) :
    (sutures.suture i z).val = radius i • !₂[(z : ℂ).re, side i * (z : ℂ).im, 0] := by
  ext j
  fin_cases j <;> simp [SuturedManifold.suture, sutures, collar, collarPoint, bandPoint,
    re_turned, im_turned]

/-- The reflection of the shell in the horizontal plane. -/
def reflect : Shell ≃ₜ Shell where
  toFun p := mk !₂[p.val 0, p.val 1, -p.val 2] (by
    show 0 ≤ gauge _
    refine le_of_le_of_eq (show (0 : ℝ) ≤ gauge p.val from p.2) ?_
    simp [gauge, level, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
  invFun p := mk !₂[p.val 0, p.val 1, -p.val 2] (by
    show 0 ≤ gauge _
    refine le_of_le_of_eq (show (0 : ℝ) ≤ gauge p.val from p.2) ?_
    simp [gauge, level, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])
  left_inv p := by ext j; fin_cases j <;> simp
  right_inv p := by ext j; fin_cases j <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    have h := fun k : Fin 3 =>
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp continuous_val
    fin_cases j
    exacts [h 0, h 1, (h 2).neg]
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    have h := fun k : Fin 3 =>
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp continuous_val
    fin_cases j
    exacts [h 0, h 1, (h 2).neg]

theorem val_reflect (p : Shell) : (reflect p).val = !₂[p.val 0, p.val 1, -p.val 2] := rfl

theorem norm_reflect (p : Shell) : ‖(reflect p).val‖ = ‖p.val‖ := by
  simp [val_reflect, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem image_reflect_caps : reflect '' caps 1 = caps (-1) := by
  have h : ∀ σ p, p ∈ caps σ → reflect p ∈ caps (-σ) := by
    rintro σ p ⟨hp, hl⟩
    obtain ⟨i, hi⟩ := (mem_boundary_iff_exists_radius p).1 hp
    refine ⟨(mem_boundary_iff_exists_radius _).2 ⟨i, (norm_reflect p).trans hi⟩, ?_⟩
    rw [latitude, norm_reflect]
    simpa [val_reflect, latitude, neg_div] using hl
  refine subset_antisymm (image_subset_iff.2 fun p hp => h 1 p hp) fun p hp => ?_
  refine ⟨reflect p, by simpa using h (-1) p hp, ?_⟩
  exact reflect.symm_apply_apply p

theorem exists_collar_mem_component {p : Shell} (hp : p ∈ (𝓡∂ 3).boundary Shell) :
    ∃ i, collar i (1, 0) ∈ connectedComponentIn ((𝓡∂ 3).boundary Shell) p := by
  obtain ⟨i, hi⟩ := (mem_boundary_iff_exists_radius p).1 hp
  refine ⟨i, ?_⟩
  have hS : IsPreconnected (val ⁻¹' Metric.sphere (0 : Space) (radius i)) := by
    rw [← isEmbedding_val.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · refine (isConnected_sphere ?_ (0 : Space) (radius_pos i).le).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    · intro v hv
      exact ⟨mk v (mem_carrier_of_norm_eq (mem_sphere_zero_iff_norm.1 hv)), rfl⟩
  refine hS.subset_connectedComponentIn (by simp [hi]) (fun q hq => ?_) ?_
  · exact (mem_boundary_iff_exists_radius q).2 ⟨i, mem_sphere_zero_iff_norm.1 hq⟩
  · simp [collar, norm_collarPoint]

theorem connectedComponent_meets_boundary (p : Shell) :
    (connectedComponent p ∩ (𝓡∂ 3).boundary Shell).Nonempty := by
  set n := ‖p.val‖
  have hn : 0 < n := norm_val_pos p
  have hl : ∀ a ∈ Icc n (Real.sqrt 3), (a / n) • p.val ∈ carrier := by
    intro a ha
    have h0 : ‖(a / n) • p.val‖ = a := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hn.le.trans ha.1) hn.le),
        div_mul_cancel₀ _ hn.ne']
    show 0 ≤ gauge _
    rw [gauge, level, h0]
    have h1 := (abs_le.1 (abs_level_val_le p)).1
    unfold level at h1
    have h2 : a ^ 2 ≤ 3 := by
      have := pow_le_pow_left₀ (hn.le.trans ha.1) ha.2 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    have h3 : n ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hn.le ha.1 2
    nlinarith
  have hn3 : n ≤ Real.sqrt 3 := by
    have h1 := (abs_le.1 (abs_level_val_le p)).2
    unfold level at h1
    exact Real.le_sqrt_of_sq_le (by linarith)
  let c : Icc n (Real.sqrt 3) → Shell := fun a => mk ((a.1 / n) • p.val) (hl a a.2)
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have : PreconnectedSpace (Icc n (Real.sqrt 3)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨c ⟨Real.sqrt 3, hn3, le_rfl⟩, (isPreconnected_range hc).subset_connectedComponent
    ⟨⟨n, le_rfl, hn3⟩, Shell.ext (by simp [c, div_self hn.ne'])⟩ (mem_range_self _), ?_⟩
  refine (mem_boundary_iff_exists_radius _).2 ⟨0, ?_⟩
  simp [c, radius, norm_smul, abs_of_pos hn]
  rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
  exact div_mul_cancel₀ _ hn.ne'

/-- The shell with two sutures is balanced. -/
theorem isBalanced_sutures : sutures.IsBalanced := by
  refine ⟨connectedComponent_meets_boundary,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      ((reflect.image (caps 1)).trans (Homeomorph.setCongr image_reflect_caps)), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_collar_mem_component hx
  exact ⟨_, hi, (mem_annuli_sutures _).2 ⟨collar_mem_boundary i _, by simp [latitude_collar]⟩⟩

end Sutured.Shell
