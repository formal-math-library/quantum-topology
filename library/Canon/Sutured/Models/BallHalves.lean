import Canon.Manifold.Orientation.Sum
import Canon.Sutured.Models.BallBands

/-!
# The two sides of the equatorial disc

The ball maps homeomorphically onto each of the two parts `c ≤ ± q₂` of itself, where
`c = 1 / √5` is the height of the band at `± 1/2`, by a map smooth with positive Jacobian in the
interior.

## Main definitions

* `Sutured.Test.halfMap`: the map onto one side.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- A sign as a real number. -/
def signVal (σ : ℤˣ) : ℝ := ((σ : ℤ) : ℝ)

theorem signVal_cases (σ : ℤˣ) : signVal σ = 1 ∨ signVal σ = -1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signVal]

theorem signVal_mul_self (σ : ℤˣ) : signVal σ * signVal σ = 1 := by
  rcases signVal_cases σ with h | h <;> rw [h] <;> norm_num

/-- The height of the plane that cuts off a side. -/
def cutHeight : ℝ := bandHeight 2⁻¹

theorem sq_cutHeight : cutHeight ^ 2 = 1 / 5 := by
  rw [cutHeight, sq_bandHeight]; norm_num

theorem cutHeight_pos : 0 < cutHeight := by
  rw [cutHeight, ← bandHeight_zero, bandHeight_lt_iff]; norm_num

/-- The parameter of the upper edge of the annulus of the upper side. -/
def sideWidth : ℝ := Real.sqrt (3 / 5)

theorem sideWidth_pos : 0 < sideWidth := by unfold sideWidth; positivity

theorem sq_bandHeight_sideWidth : bandHeight sideWidth ^ 2 = 3 / 8 := by
  rw [sq_bandHeight, sideWidth, Real.sq_sqrt (by norm_num)]; norm_num

/-- The squared distance from the axis. -/
def axisSq (u : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The height of the sphere over the image of a point. -/
def topHeight (u : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (1 - 4 / 5 * axisSq u)

/-- Half the thickness of a side over a point, divided by `1 - r²`. -/
def sideGain (u : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 / 5 / (topHeight u + cutHeight)

/-- The map of space onto a side, in coordinates. -/
def halfPoint (σ : ℤˣ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * cutHeight * u 0, 2 * cutHeight * u 1, signVal σ * cutHeight +
    sideGain u * (u 2 * Real.sqrt (1 - axisSq u) + signVal σ * (1 - axisSq u))]

theorem axisSq_add_sq_le {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    axisSq u + u 2 ^ 2 ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) u
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
  have : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  rw [axisSq]; linarith

theorem sq_topHeight {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    topHeight u ^ 2 = 1 - 4 / 5 * axisSq u :=
  Real.sq_sqrt (by nlinarith [axisSq_add_sq_le hu, sq_nonneg (u 2)])

theorem cutHeight_le_topHeight {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    cutHeight ≤ topHeight u := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_cutHeight, axisSq_add_sq_le hu, sq_nonneg (u 2)]

theorem sideGain_pos {u : EuclideanSpace ℝ (Fin 3)} : 0 < sideGain u := by
  have := cutHeight_pos
  have : 0 ≤ topHeight u := Real.sqrt_nonneg _
  unfold sideGain; positivity

/-- Twice the gain times `1 - r²` is the thickness of the side. -/
theorem two_mul_sideGain_mul {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    2 * sideGain u * (1 - axisSq u) = topHeight u - cutHeight := by
  have := cutHeight_pos
  have := cutHeight_le_topHeight hu
  have h := sq_topHeight hu
  have hne : topHeight u + cutHeight ≠ 0 := by linarith
  rw [sideGain, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hne]
  nlinarith [sq_cutHeight]

theorem halfPoint_apply_two (σ : ℤˣ) (u : EuclideanSpace ℝ (Fin 3)) :
    halfPoint σ u 2 = signVal σ * cutHeight +
      sideGain u * (u 2 * Real.sqrt (1 - axisSq u) + signVal σ * (1 - axisSq u)) := by
  simp [halfPoint]

theorem axisSq_halfPoint (σ : ℤˣ) (u : EuclideanSpace ℝ (Fin 3)) :
    halfPoint σ u 0 ^ 2 + halfPoint σ u 1 ^ 2 = 4 / 5 * axisSq u := by
  simp [halfPoint, axisSq]
  linear_combination (4 * (u 0 ^ 2 + u 1 ^ 2)) * sq_cutHeight

/-- The image of a point of the ball lies between the plane and the sphere. -/
theorem signVal_mul_halfPoint_mem {σ : ℤˣ} {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    signVal σ * halfPoint σ u 2 ∈ Icc cutHeight (topHeight u) := by
  have h := axisSq_add_sq_le hu
  set w := Real.sqrt (1 - axisSq u)
  have hw2 : w ^ 2 = 1 - axisSq u := Real.sq_sqrt (by nlinarith [sq_nonneg (u 2)])
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hs := signVal_mul_self σ
  have he : signVal σ * halfPoint σ u 2 =
      cutHeight + sideGain u * (w * (signVal σ * u 2 + w)) := by
    rw [halfPoint_apply_two]
    linear_combination (cutHeight + sideGain u * (1 - axisSq u)) * hs - sideGain u * hw2
  have h2 : |signVal σ * u 2| ≤ w := by
    refine abs_le_of_sq_le_sq ?_ hw
    rw [mul_pow, sq (signVal σ), hs, one_mul, hw2]; linarith
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have hg := sideGain_pos (u := u)
  have ht := two_mul_sideGain_mul hu
  rw [he]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hg.le (mul_nonneg hw (by linarith))), ?_⟩
  have hle := mul_le_mul_of_nonneg_left h4 hw
  nlinarith [mul_le_mul_of_nonneg_left hle hg.le]

theorem sq_halfPoint_two_le {σ : ℤˣ} {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    halfPoint σ u 2 ^ 2 ≤ 1 - 4 / 5 * axisSq u := by
  obtain ⟨h1, h2⟩ := signVal_mul_halfPoint_mem (σ := σ) hu
  rw [← sq_topHeight hu, show halfPoint σ u 2 ^ 2 = (signVal σ * halfPoint σ u 2) ^ 2 by
    rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul]]
  exact pow_le_pow_left₀ (cutHeight_pos.le.trans h1) h2 2

theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) v
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h

theorem norm_halfPoint_le {σ : ℤˣ} {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    ‖halfPoint σ u‖ ≤ 1 := by
  have h := norm_sq_eq (halfPoint σ u)
  rw [axisSq_halfPoint] at h
  nlinarith [sq_halfPoint_two_le (σ := σ) hu, norm_nonneg (halfPoint σ u)]

/-- The map of the ball onto the side `σ`. -/
def halfMap (σ : ℤˣ) (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (halfPoint σ p.val) (norm_halfPoint_le p.norm_val_le)

theorem continuous_halfPoint (σ : ℤˣ) : Continuous (halfPoint σ) := by
  have hden : ∀ u, topHeight u + cutHeight ≠ 0 := fun u =>
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) cutHeight_pos).ne'
  have hc : ∀ i : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => u i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have ha : Continuous axisSq := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hg : Continuous sideGain :=
    continuous_const.div (((continuous_const.sub (continuous_const.mul ha)).sqrt).add
      continuous_const) hden
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)
  fin_cases i
  exacts [continuous_const.mul (hc 0), continuous_const.mul (hc 1), continuous_const.add
    (hg.mul (((hc 2).mul (continuous_const.sub ha).sqrt).add
      (continuous_const.mul (continuous_const.sub ha))))]

theorem continuous_halfMap (σ : ℤˣ) : Continuous (halfMap σ) :=
  ((continuous_halfPoint σ).comp ClosedBall.continuous_val).subtype_mk _

theorem injective_halfMap (σ : ℤˣ) : Function.Injective (halfMap σ) := by
  intro p q h
  have h' : halfPoint σ p.val = halfPoint σ q.val := congrArg ClosedBall.val h
  have hc := cutHeight_pos
  have h0 : p.val 0 = q.val 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    simpa [halfPoint, hc.ne'] using this
  have h1 : p.val 1 = q.val 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    simpa [halfPoint, hc.ne'] using this
  have ha : axisSq q.val = axisSq p.val := by simp [axisSq, h0, h1]
  have h2 : p.val 2 = q.val 2 := by
    rcases eq_or_lt_of_le (show axisSq p.val ≤ 1 by
        nlinarith [axisSq_add_sq_le p.norm_val_le, sq_nonneg (p.val 2)]) with h1' | h1'
    · have e1 := axisSq_add_sq_le p.norm_val_le
      have e2 := axisSq_add_sq_le q.norm_val_le
      rw [ha] at e2
      rw [sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg (p.val 2))),
        sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg (q.val 2)))]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
      simp only [halfPoint_apply_two, sideGain, topHeight, ha] at this
      have hg : (0 : ℝ) < 2 / 5 / (Real.sqrt (1 - 4 / 5 * axisSq p.val) + cutHeight) := by positivity
      have hw : 0 < Real.sqrt (1 - axisSq p.val) := Real.sqrt_pos.2 (by linarith)
      exact mul_right_cancel₀ hw.ne' (add_right_cancel
        (mul_left_cancel₀ hg.ne' (add_left_cancel this)))
  refine ClosedBall.ext ?_
  ext i; fin_cases i
  exacts [h0, h1, h2]

theorem isEmbedding_halfMap (σ : ℤˣ) : Topology.IsEmbedding (halfMap σ) :=
  ((continuous_halfMap σ).isClosedEmbedding (injective_halfMap σ)).isEmbedding

/-- The map is onto its side. -/
theorem range_halfMap (σ : ℤˣ) :
    range (halfMap σ) = {q | cutHeight ≤ signVal σ * q.val 2} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact (signVal_mul_halfPoint_mem p.norm_val_le).1
  · intro hq
    have hc := cutHeight_pos
    have hs := signVal_mul_self σ
    have hn := norm_sq_eq q.val
    have hn1 : ‖q.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) q.norm_val_le
    set y := signVal σ * q.val 2 with hy
    have hyq : q.val 2 ^ 2 = y ^ 2 := by rw [hy, mul_pow, sq (signVal σ), hs, one_mul]
    set r := (q.val 0 ^ 2 + q.val 1 ^ 2) * (5 / 4) with hr
    have hy5 : 1 / 5 ≤ y ^ 2 := sq_cutHeight ▸ pow_le_pow_left₀ hc.le hq 2
    have hr1 : r ≤ 1 := by rw [hr]; linarith
    set T := Real.sqrt (1 - 4 / 5 * r)
    have hT : T ^ 2 = 1 - 4 / 5 * r := Real.sq_sqrt (by linarith)
    have hyT : y ≤ T := Real.le_sqrt_of_sq_le (by rw [hr]; linarith)
    set g := 2 / 5 / (T + cutHeight) with hg
    have hT0 : 0 ≤ T := Real.sqrt_nonneg _
    have hg0 : 0 < g := by rw [hg]; positivity
    have hTg : 2 * g * (1 - r) = T - cutHeight := by
      rw [hg, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (by linarith : T + cutHeight ≠ 0)]
      nlinarith [sq_cutHeight]
    set w := Real.sqrt (1 - r)
    have hw2 : w ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    -- the height in the ball
    obtain ⟨v, hv, hvy⟩ : ∃ v : ℝ, v ^ 2 ≤ 1 - r ∧
        cutHeight + g * (signVal σ * v * w + (1 - r)) = y := by
      rcases eq_or_lt_of_le hr1 with h1 | h1
      · refine ⟨0, by simp [h1], ?_⟩
        have : T = cutHeight := by nlinarith
        simp [h1]
        linarith [show cutHeight ≤ y from hq]
      · have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
        set e := (y - cutHeight) / g - (1 - r)
        have he1 : -(1 - r) ≤ e := by
          have : 0 ≤ (y - cutHeight) / g :=
            div_nonneg (by linarith [show cutHeight ≤ y from hq]) hg0.le
          simp only [e]; linarith
        have he2 : e ≤ 1 - r := by
          have : (y - cutHeight) / g ≤ 2 * (1 - r) := by rw [div_le_iff₀ hg0]; nlinarith
          simp only [e]; linarith
        refine ⟨signVal σ * (e / w), ?_, ?_⟩
        · rw [mul_pow, sq (signVal σ), hs, one_mul, div_pow, hw2, div_le_iff₀ (by linarith)]
          nlinarith
        · rw [show signVal σ * (signVal σ * (e / w)) * w = e by
            rw [← mul_assoc, hs, one_mul, div_mul_cancel₀ _ hw.ne']]
          simp only [e]; field_simp; ring
    set u : EuclideanSpace ℝ (Fin 3) :=
      !₂[q.val 0 / (2 * cutHeight), q.val 1 / (2 * cutHeight), v] with hu
    have hau : axisSq u = r := by
      have h4 : (2 * cutHeight) ^ 2 = 4 / 5 := by rw [mul_pow, sq_cutHeight]; norm_num
      simp only [axisSq, hu, hr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_pow, ← add_div, h4]; ring
    have hu1 : ‖u‖ ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 ?_
      rw [norm_sq_eq, show u 2 = v by simp [hu]]
      rw [axisSq] at hau
      linarith
    refine ⟨ClosedBall.mk u hu1, ClosedBall.ext ?_⟩
    ext i
    fin_cases i
    · simp [halfMap, halfPoint, hu]; field_simp
    · simp [halfMap, halfPoint, hu]; field_simp
    · show halfPoint σ u 2 = q.val 2
      rw [halfPoint_apply_two, sideGain, topHeight, hau, show u 2 = v by simp [hu]]
      linear_combination signVal σ * hvy + signVal σ * hy + (q.val 2 - g * v * w) * hs

/-- On the sphere the side `σ` of the sphere goes to the sphere. -/
theorem halfMap_upper {σ : ℤˣ} {p : ClosedBall 3} (hp : ‖p.val‖ = 1)
    (h : 0 ≤ signVal σ * p.val 2) :
    ‖(halfMap σ p).val‖ = 1 ∧ 0 ≤ signVal σ * (halfMap σ p).val 2 ∧
      (halfMap σ p).val 2 ^ 2 = 1 / 5 + 4 / 5 * p.val 2 ^ 2 := by
  have hr : axisSq p.val = 1 - p.val 2 ^ 2 := by
    have := sum_sq_of_norm_eq_one hp; rw [axisSq]; linarith
  have hw : Real.sqrt (1 - axisSq p.val) = signVal σ * p.val 2 := by
    rw [hr, sub_sub_cancel, show p.val 2 ^ 2 = (signVal σ * p.val 2) ^ 2 by
      rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul], Real.sqrt_sq h]
  have hz : signVal σ * (halfMap σ p).val 2 = topHeight p.val := by
    show signVal σ * halfPoint σ p.val 2 = _
    rw [halfPoint_apply_two, hw]
    linear_combination (cutHeight + sideGain p.val * (1 - axisSq p.val) +
        sideGain p.val * p.val 2 ^ 2) * signVal_mul_self σ +
      two_mul_sideGain_mul p.norm_val_le + sideGain p.val * hr
  have hsq : (halfMap σ p).val 2 ^ 2 = 1 / 5 + 4 / 5 * p.val 2 ^ 2 := by
    have := congrArg (fun t => t ^ 2) hz
    rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul, sq_topHeight p.norm_val_le, hr] at this
    rw [this]; ring
  refine ⟨norm_eq_one_of_sum_sq ?_, hz ▸ Real.sqrt_nonneg _, hsq⟩
  show halfPoint σ p.val 0 ^ 2 + halfPoint σ p.val 1 ^ 2 + (halfMap σ p).val 2 ^ 2 = 1
  rw [hsq, axisSq_halfPoint, hr]; ring

/-- The other half of the sphere goes to the plane. -/
theorem halfMap_lower {σ : ℤˣ} {p : ClosedBall 3} (hp : ‖p.val‖ = 1)
    (h : signVal σ * p.val 2 ≤ 0) : (halfMap σ p).val 2 = signVal σ * cutHeight := by
  have hr : axisSq p.val = 1 - p.val 2 ^ 2 := by
    have := sum_sq_of_norm_eq_one hp; rw [axisSq]; linarith
  show halfPoint σ p.val 2 = _
  have hw : Real.sqrt (1 - axisSq p.val) = -(signVal σ * p.val 2) := by
    rw [hr, sub_sub_cancel, show p.val 2 ^ 2 = (-(signVal σ * p.val 2)) ^ 2 by
      rw [neg_sq, mul_pow, sq (signVal σ), signVal_mul_self, one_mul], Real.sqrt_sq (by linarith)]
  rw [halfPoint_apply_two, hw, hr]; ring

/-- Inside, the map stays inside. -/
theorem norm_halfMap_lt {σ : ℤˣ} {p : ClosedBall 3} (hp : ‖p.val‖ < 1) :
    ‖(halfMap σ p).val‖ < 1 := by
  have h0 := axisSq_add_sq_le p.norm_val_le
  have hlt : axisSq p.val + p.val 2 ^ 2 < 1 := by
    have := norm_sq_eq p.val
    rw [axisSq]; nlinarith [norm_nonneg p.val]
  set w := Real.sqrt (1 - axisSq p.val)
  have hw2 : w ^ 2 = 1 - axisSq p.val := Real.sq_sqrt (by nlinarith [sq_nonneg (p.val 2)])
  have hwpos : 0 < w := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (p.val 2)])
  have h2 : signVal σ * p.val 2 < w := by
    refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ hwpos.le)
    rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul, hw2]; linarith
  have hz : signVal σ * halfPoint σ p.val 2 < topHeight p.val := by
    rw [halfPoint_apply_two]
    have := two_mul_sideGain_mul p.norm_val_le
    have hg := sideGain_pos (u := p.val)
    have hprod := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 hwpos) hg
    have hs := signVal_mul_self σ
    calc _ = cutHeight + (sideGain p.val * (signVal σ * p.val 2 * w) +
          sideGain p.val * (1 - axisSq p.val)) := by
            linear_combination (cutHeight + sideGain p.val * (1 - axisSq p.val)) * hs
      _ < _ := by nlinarith
  have hn := norm_sq_eq (halfMap σ p).val
  rw [show (halfMap σ p).val 0 ^ 2 + (halfMap σ p).val 1 ^ 2 = _ from axisSq_halfPoint σ p.val]
    at hn
  have h3 : halfPoint σ p.val 2 ^ 2 < topHeight p.val ^ 2 := by
    rw [show halfPoint σ p.val 2 ^ 2 = (signVal σ * halfPoint σ p.val 2) ^ 2 by
      rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul]]
    exact pow_lt_pow_left₀ hz
      (cutHeight_pos.le.trans (signVal_mul_halfPoint_mem p.norm_val_le).1) two_ne_zero
  rw [sq_topHeight p.norm_val_le] at h3
  change ‖(halfMap σ p).val‖ ^ 2 = 4 / 5 * axisSq p.val + halfPoint σ p.val 2 ^ 2 at hn
  nlinarith [norm_nonneg (halfMap σ p).val]

/-- Where the map is smooth. -/
theorem contDiffAt_halfPoint (σ : ℤˣ) {u : EuclideanSpace ℝ (Fin 3)} (hu : axisSq u < 1) :
    ContDiffAt ℝ ∞ (halfPoint σ) u := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i) u := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ axisSq u := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hpos : (0 : ℝ) < 1 - 4 / 5 * axisSq u := by linarith
  have hg : ContDiffAt ℝ ∞ sideGain u :=
    contDiffAt_const.div (((contDiffAt_const.sub (contDiffAt_const.mul ha)).sqrt hpos.ne').add
      contDiffAt_const) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) cutHeight_pos).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  exacts [((contDiffAt_const (c := 2 * cutHeight)).mul (hc 0)).congr_of_eventuallyEq
      (.of_forall fun v => by simp [halfPoint]),
    ((contDiffAt_const (c := 2 * cutHeight)).mul (hc 1)).congr_of_eventuallyEq
      (.of_forall fun v => by simp [halfPoint]),
    (contDiffAt_const.add (hg.mul (((hc 2).mul ((contDiffAt_const.sub ha).sqrt
      (sub_pos.2 hu).ne')).add (contDiffAt_const.mul (contDiffAt_const.sub ha))))
      ).congr_of_eventuallyEq (.of_forall fun v => halfPoint_apply_two σ v)]

theorem axisSq_lt_one {p : ClosedBall 3} (hp : ‖p.val‖ < 1) : axisSq p.val < 1 := by
  have := norm_sq_eq p.val
  have : ‖p.val‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  rw [axisSq]; nlinarith [sq_nonneg (p.val 2)]

theorem contMDiffAt_halfMap (σ : ℤˣ) {p : ClosedBall 3} (hp : ‖p.val‖ < 1) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (halfMap σ) p := by
  have hne : (halfMap σ p).val ≠ ClosedBall.pole 3 := fun h => by
    have := norm_halfMap_lt (σ := σ) hp
    rw [h, ClosedBall.norm_pole] at this
    exact lt_irrefl _ this
  set U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.refl ℝ _
  have hmax : ClosedBall.chart U ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ (ClosedBall 3) :=
    ClosedBall.chart_mem_maximalAtlas U
  have hsrc : halfMap σ p ∈ (ClosedBall.chart U).source := hne
  rw [ContMDiffAt, contMDiffWithinAt_iff_target_of_mem_maximalAtlas hmax hsrc]
  refine ⟨(continuous_halfMap σ).continuousAt.continuousWithinAt, ?_⟩
  have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (((fun v => EuclideanGeometry.inversion (ClosedBall.pole 3) (Real.sqrt 2) (U v)) ∘
        halfPoint σ) ∘ ClosedBall.val) p :=
    (ContDiffAt.comp p.val
      (g := fun v => EuclideanGeometry.inversion (ClosedBall.pole 3) (Real.sqrt 2) (U v))
      (f := halfPoint σ)
      (ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hne)
      (contDiffAt_halfPoint σ (axisSq_lt_one hp))).comp_contMDiffAt (ClosedBall.contMDiff_val p)
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hopen : IsOpen {z : ClosedBall 3 | (halfMap σ z).val ≠ ClosedBall.pole 3} :=
    isOpen_ne_fun (ClosedBall.continuous_val.comp (continuous_halfMap σ)) continuous_const
  filter_upwards [hopen.mem_nhds hne] with z hz
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    modelWithCornersEuclideanHalfSpace_toFun]
  exact ClosedBall.val_chart_apply U (x := halfMap σ z) hz

/-- The Jacobian determinant of a side map is positive. -/
theorem det_fderiv_halfPoint_pos (σ : ℤˣ) {u : EuclideanSpace ℝ (Fin 3)} (hu : axisSq u < 1)
    (x : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hx : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det x) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => fderiv ℝ (halfPoint σ) u (x i) := by
  set L := fderiv ℝ (halfPoint σ) u
  have hd : HasFDerivAt (halfPoint σ) L u :=
    ((contDiffAt_halfPoint σ hu).differentiableAt (by simp)).hasFDerivAt
  have hcomp : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun τ : ℝ => halfPoint σ (u + τ • v) i) (L v i) 0 := by
    intro i v
    have hl : HasDerivAt (fun τ : ℝ => u + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hl)
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 0 = 2 * cutHeight * v 0 := fun v =>
    (hcomp 0 v).unique ((((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (u 0)).const_mul
      (2 * cutHeight) |>.congr_of_eventuallyEq (.of_forall fun τ => by simp [halfPoint])
      |>.congr_deriv (by simp))
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 1 = 2 * cutHeight * v 1 := fun v =>
    (hcomp 1 v).unique ((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (u 1)).const_mul
      (2 * cutHeight) |>.congr_of_eventuallyEq (.of_forall fun τ => by simp [halfPoint])
      |>.congr_deriv (by simp))
  set k := sideGain u * Real.sqrt (1 - axisSq u)
  have hk : L (EuclideanSpace.single 2 1) 2 = k := by
    refine (hcomp 2 _).unique ((((hasDerivAt_id (0 : ℝ)).mul_const k).const_add
      (halfPoint σ u 2)).congr_of_eventuallyEq (.of_forall fun τ => ?_) |>.congr_deriv (by simp))
    have ha : axisSq (u + τ • EuclideanSpace.single 2 1) = axisSq u := by simp [axisSq]
    have ht : topHeight (u + τ • EuclideanSpace.single 2 1) = topHeight u := by
      simp [topHeight, ha]
    simp [halfPoint_apply_two, sideGain, ha, ht, k]
    ring
  set a := L (EuclideanSpace.single 0 1) 2
  set b := L (EuclideanSpace.single 1 1) 2
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 2 = v 0 * a + v 1 * b + v 2 * k := fun v => by
    have e : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    simp [hk, a, b]
  have hk0 : 0 < k := mul_pos sideGain_pos (Real.sqrt_pos.2 (sub_pos.2 hu))
  rw [Basis.det_apply, Matrix.det_fin_three] at hx ⊢
  simp only [Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis,
    PiLp.basisFun_repr] at hx ⊢
  simp only [h0, h1, h2]
  have := mul_pos (mul_pos hk0 (mul_pos cutHeight_pos cutHeight_pos)) hx
  nlinarith

/-- The side map keeps positive frames of the interior. -/
theorem isPositiveFrame_halfMap (σ : ℤˣ) {p : ClosedBall 3} (hp : ‖p.val‖ < 1)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (hv : IsPositiveFrame (ClosedBall.orientation 3) p v) :
    IsPositiveFrame (ClosedBall.orientation 3) (halfMap σ p)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) (halfMap σ) p (v k) := by
  obtain ⟨b, hb, ho⟩ := hv
  have hd := (ClosedBall.orientation_eq_iff_det_pos p b).1 ho
  refine exists_basis_orientation_eq (p := halfMap σ p)
    (fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) (halfMap σ) p (v k)) ?_
  have hval := (ClosedBall.contMDiff_val (n := 3) p).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have e1 := mvfderiv_comp_mfderiv (x := p)
    ((ClosedBall.contMDiff_val (n := 3) (halfMap σ p)).mdifferentiableAt (by simp))
    ((contMDiffAt_halfMap σ hp).mdifferentiableAt (by simp))
  have e2 : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (halfPoint σ ∘ ClosedBall.val) p = (fderiv ℝ (halfPoint σ) p.val).comp
        (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p) := by
    rw [mfderiv_comp p (((contDiffAt_halfPoint σ (axisSq_lt_one hp)).differentiableAt
      (by simp)).mdifferentiableAt) hval, mfderiv_eq_fderiv]
    rfl
  have key : ∀ w, mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) (halfMap σ p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (halfMap σ) p w) =
        fderiv ℝ (halfPoint σ) p.val (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p w) :=
    fun w => (congrArg (fun L => L w) e1).symm.trans (congrArg (fun L => L w) e2)
  simp only [key]
  refine det_fderiv_halfPoint_pos σ (axisSq_lt_one hp) _ (hd.trans_eq ?_)
  congr 1
  funext i
  rw [hb]
  rfl

end Sutured.Test
