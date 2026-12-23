/-
The coupons of the picture of the S-move in the plane of the axes.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.AxisPlane
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegZones

/-!
# The coupons in the plane of the axes

In the middle of its slab a coupon of a ball lies on a cone on directions in the plane of the axes,
and one of a column near the top of the axis.  Across the coupons of the balls the angle about
the pole of the page falls and the distance from the centre does not change; on the coupon of a
column the four slopes of the angle and of the length have fixed signs.  The page ray `Y = Z > 0`
is avoided with room.

## Main definitions

* `BordismPresentation.ModularFunctor.holeAxis`, `columnAxis`: the places of the two kinds of
  coupons.

## Main results

* `BordismPresentation.ModularFunctor.hopfChart_middle`, `hopfCochart_middle`,
  `hopfColumn_middle`, `hopfCocolumn_middle`.
* `BordismPresentation.ModularFunctor.hasDerivAt_slope_holeAxis`, `holeAxis_offRay`.
* `BordismPresentation.ModularFunctor.hasDerivAt_slope_columnAxis`,
  `hasDerivAt_log_columnAxis`, `columnAxis_bounds`.
-/

open Set RibbonGraphB Filter
open scoped ContDiff Real ComplexConjugate Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The place of the middle line of a slab at `y` and the height `t` in the plane of the axes. -/
def holeAxis (y t : ℝ) : ℝ × ℝ :=
  (t / 8 * (holeDir (holePlane (1 / 2, y))).1, t / 8 * (holeDir (holePlane (1 / 2, y))).2.2)

/-- The distance from the axis over a real point of a column. -/
def columnDist (v : ℝ) : ℝ :=
  2 * √3 * (v / (4 * limitOffset + v)) / (1 - (v / (4 * limitOffset + v)) ^ 2)

/-- The place of a column over a real point at the height `u` in the plane of the axes. -/
def columnAxis (v u : ℝ) : ℝ × ℝ :=
  (columnDist v, Real.sinh (bandWidth / 2 * (1 - (1 - u) / 64)))

theorem hopfChart_middle (Θ : ℝ → ℂ → ℂ) (y : ℝ) {t : ℝ} (ht : t ≤ 1) :
    hopfChart Θ (1 / 2, y, t) = solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2) := by
  have h : (holeDir (holePlane (1 / 2, y))).2.1 = 0 := by
    rw [holePlane_middle, holeDir_ofReal_middle]
  simp only [hopfChart, hopfSpace, if_pos ht, holeAxis]
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show t / 8 * _ = 0
  rw [h, mul_zero]

theorem hopfCochart_middle (Θ : ℝ → ℂ → ℂ) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hopfCochart Θ (1 / 2, y, t) = Manifold.sphereEquiv swapTori
      (solidPoint ((holeAxis y (1 - t)).1, 0, (holeAxis y (1 - t)).2)) := by
  rw [← hopfChart_middle Θ y (show 1 - t ≤ 1 by linarith)]
  rfl

theorem facePlace_columnArc (v : ℝ) :
    facePlace (bandMap (bandZero + seamReflection v / 2)) = (columnDist v : ℂ) := by
  have e : bandMap (bandZero + seamReflection v / 2) = ((v / (4 * limitOffset + v) : ℝ) : ℂ) := by
    rw [bandMap_eq, seamReflection, Complex.conj_ofReal,
      show (bandZero : ℂ) + -(v : ℂ) / 2 - bandZero = ((-v / 2 : ℝ) : ℂ) by push_cast; ring,
      show (bandZero : ℂ) + -(v : ℂ) / 2 - bandPole =
        ((-(4 * limitOffset + v) / 2 : ℝ) : ℂ) by
          rw [bandZero, bandPole]; push_cast; ring, ← Complex.ofReal_div]
    congr 1
    rw [div_div_div_cancel_right₀ two_ne_zero, neg_div_neg_eq]
  rw [e, facePlace, Complex.normSq_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul, columnDist,
    div_mul_eq_mul_div, sq]

theorem hopfColumn_middle (y t : ℝ) : hopfColumn (1 / 2, y, t) =
    solidPoint ((columnAxis ((y - 1 / 2) / 16) (3 / 4 + t / 2)).1, 0,
      (columnAxis ((y - 1 / 2) / 16) (3 / 4 + t / 2)).2) := by
  have e : arcPlace (1 / 4) (1 / 2, y, t) = ((((y - 1 / 2) / 16 : ℝ) : ℂ), 3 / 4 + t / 2) := by
    refine Prod.ext ?_ ?_
    · simp only [arcPlace]
      apply Complex.ext <;> simp
      ring
    · simp only [arcPlace]
      ring
  rw [hopfColumn, e, columnPoint, facePlace_columnArc, Complex.ofReal_re, Complex.ofReal_im]
  rfl

theorem hopfCocolumn_middle (y t : ℝ) : hopfCocolumn (1 / 2, y, t) =
    Manifold.sphereEquiv swapTori
      (solidPoint ((columnAxis ((y - 1 / 2) / 16) (3 / 4 + (1 - t) / 2)).1, 0,
        (columnAxis ((y - 1 / 2) / 16) (3 / 4 + (1 - t) / 2)).2)) := by
  rw [← hopfColumn_middle y (1 - t)]
  rfl

section Ball

theorem sq_holeAxis (y t : ℝ) :
    (holeAxis y t).1 ^ 2 + (holeAxis y t).2 ^ 2 = (t / 8) ^ 2 := by
  have h : _ = (1 : ℝ) := sqRadius_holeDir (holePlane (1 / 2, y))
  simp only [holePlane_middle, holeDir_ofReal_middle] at h
  simp only [holeAxis, holePlane_middle]
  linear_combination (t / 8) ^ 2 * h

theorem abs_holeAxis_le (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 / 3)) :
    |(holeAxis y t).1| ≤ 1 / 12 ∧ |(holeAxis y t).2| ≤ 1 / 12 := by
  have h := sq_holeAxis y t
  have h' : (t / 8) ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1])
    (by linarith [ht.2]) 2
  constructor <;> refine abs_le_of_sq_le_sq ?_ (by norm_num) <;>
    nlinarith [sq_nonneg (holeAxis y t).1, sq_nonneg (holeAxis y t).2]

theorem holeAxis_ne (y : ℝ) {t : ℝ} (ht : 0 < t) :
    (holeAxis y t).1 ≠ 0 ∨ (holeAxis y t).2 ≠ 0 := by
  by_contra h
  push Not at h
  have := sq_holeAxis y t
  rw [h.1, h.2] at this
  nlinarith

/-- Up to `y = 3/4` the middle line is left of the pole of the band. -/
theorem profileHomeo_symm_le_bandPole {y : ℝ} (hy : y ≤ 3 / 4) :
    (wordPlacement 3).profileHomeo.symm (y - 1 / 2) ≤ bandPole := by
  refine (wordPlacement 3).strictMono_profile.le_iff_le.1 ?_
  obtain ⟨h1, h2⟩ := limitOffset_mem
  rw [← Placement.profileHomeo_apply, Homeomorph.apply_symm_apply,
    (wordPlacement 3).profile_eq_line_of_abs (i := 2) (by norm_num)
      (by rw [bandPole, abs_le]; constructor <;> push_cast <;> linarith)]
  simp only [wordPlacement, wordPos, bandPole]
  push_cast
  linarith

/-- **The coupon of a ball avoids the ray `Y = Z > 0`**, with room. -/
theorem holeAxis_offRay {y t : ℝ} (hy : y ≤ 3 / 4) (ht : t ∈ Ioc (0 : ℝ) (2 / 3)) :
    (axisY (holeAxis y t) < 0 ∨ axisZ (holeAxis y t) < 0 ∨
      axisY (holeAxis y t) ≠ axisZ (holeAxis y t)) ∧
    (axisY (holeAxis y t) ≤ 0 ∨ axisZ (holeAxis y t) ≤ 0) := by
  set p := holeAxis y t
  obtain ⟨ha, he⟩ := abs_holeAxis_le y (Ioc_subset_Icc_self ht)
  have hne := holeAxis_ne y ht.1
  have hquad : p.1 ≤ 0 ∨ p.2 ≤ 0 := by
    set x := (wordPlacement 3).profileHomeo.symm (y - 1 / 2)
    have hx : x ≤ bandPole := profileHomeo_symm_le_bandPole hy
    have ht8 : 0 ≤ t / 8 := by linarith [ht.1]
    have hN : 0 ≤ ((x - bandZero) ^ 2 + (x - bandPole) ^ 2)⁻¹ := by positivity
    simp only [p, holeAxis, holePlane_middle, holeDir_apply, Complex.ofReal_re, Complex.ofReal_im,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases le_total x bandZero with h | h
    · refine Or.inr (mul_nonpos_of_nonneg_of_nonpos ht8 (mul_nonpos_of_nonneg_of_nonpos ?_ ?_))
      · simpa [x] using hN
      · nlinarith [bandZero_lt_bandPole]
    · refine Or.inl (mul_nonpos_of_nonneg_of_nonpos ht8 (mul_nonpos_of_nonneg_of_nonpos ?_ ?_))
      · simpa [x] using hN
      · nlinarith
  have hθ := (abs_axisAngle_le p.2).trans
    (mul_le_mul_of_nonneg_left he Real.pi_pos.le)
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have hq : p.1 ≤ 0 → axisFactor p.1 ≤ 1 := fun h => by
    rw [axisFactor]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + p.1 ^ 2 by positivity), Real.sqrt_nonneg (1 + p.1 ^ 2)]
  have hq0 := axisFactor_pos p.1
  have hzero : p.2 = 0 → axisAngle p.2 = 0 := fun h => by simp [axisAngle, bandHeight, h]
  have hang : p.2 < 0 → axisAngle p.2 < 0 := fun h => by
    rw [axisAngle, bandHeight]
    exact mul_neg_of_pos_of_neg Real.two_pi_pos
      (div_neg_of_neg_of_pos (Real.arsinh_neg_iff.2 h) bandWidth_pos)
  have hang' : 0 < p.2 → 0 < axisAngle p.2 := fun h => by
    rw [axisAngle, bandHeight]
    exact mul_pos Real.two_pi_pos (div_pos (Real.arsinh_pos_iff.2 h) bandWidth_pos)
  have hc := Real.cos_le_one (axisAngle p.2)
  rcases lt_trichotomy p.2 0 with h2 | h2 | h2
  · have hz : axisZ p < 0 := mul_neg_of_pos_of_neg hq0
      (Real.sin_neg_of_neg_of_neg_pi_lt (hang h2) (by linarith [Real.pi_pos]))
    exact ⟨Or.inr (Or.inl hz), Or.inr hz.le⟩
  · have h1 : p.1 ≠ 0 := hne.resolve_right (not_not.2 h2)
    have hz : axisZ p = 0 := by simp [axisZ, hzero h2]
    refine ⟨Or.inr (Or.inr ?_), Or.inr hz.le⟩
    rw [hz, axisY, hzero h2, Real.cos_zero, mul_one, sub_ne_zero]
    intro e
    rw [axisFactor] at e
    have := Real.sq_sqrt (show 0 ≤ 1 + p.1 ^ 2 by positivity)
    rw [show √(1 + p.1 ^ 2) = 1 - p.1 by linarith] at this
    exact h1 (by linarith)
  · have h1 : p.1 ≤ 0 := hquad.resolve_right (not_le.2 h2)
    have hpos : 0 < Real.cos (axisAngle p.2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hang' h2], by linarith [Real.pi_pos]⟩
    have hlt : Real.cos (axisAngle p.2) < 1 := by
      refine hc.lt_of_ne fun e => (hang' h2).ne' ?_
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hang' h2, Real.pi_pos])
        (by linarith [Real.pi_pos])).1 e
    have hy' : axisY p < 0 := by
      rw [axisY]
      nlinarith [hq h1]
    exact ⟨Or.inl hy', Or.inl hy'.le⟩

theorem axisTurn_smul (k : ℝ) (p v : ℝ × ℝ) : axisTurn p (k • v) = k * axisTurn p v := by
  simp only [axisTurn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Along the middle line the direction turns backwards. -/
theorem hasDerivAt_holeAxis (y t : ℝ) : ∃ k > (0 : ℝ), HasDerivAt (fun z => holeAxis z t)
    (k • ((holeAxis y t).2, -(holeAxis y t).1)) y := by
  set π' := wordPlacement 3
  set x := π'.profileHomeo.symm (y - 1 / 2)
  have hd : HasDerivAt π'.profileHomeo.symm (deriv π'.profile x)⁻¹ (y - 1 / 2) :=
    (π'.contDiff_profile.differentiable (by simp) x).hasDerivAt.of_local_left_inverse
      π'.profileHomeo.symm.continuous.continuousAt (π'.deriv_profile_pos x).ne'
      (Eventually.of_forall fun y => π'.profileHomeo.apply_symm_apply y)
  have hx : HasDerivAt (fun z => π'.profileHomeo.symm (z - 1 / 2)) (deriv π'.profile x)⁻¹ y := by
    have h := HasDerivAt.comp (h₂ := ⇑π'.profileHomeo.symm) y
      (by exact hd) ((hasDerivAt_id' y).sub_const (1 / 2))
    exact h.congr_deriv (mul_one _)
  set s := (deriv π'.profile x)⁻¹
  set A := (x - bandZero) ^ 2 + (x - bandPole) ^ 2 with hA
  have hA0 : 0 < A := by
    have := normSq_add_normSq_pos (x : ℂ)
    simpa [hA, Complex.normSq_apply, sq] using this
  have hgap := sub_pos.2 bandZero_lt_bandPole
  refine ⟨2 * (bandPole - bandZero) * s / A,
    div_pos (mul_pos (by linarith) (inv_pos.2 (π'.deriv_profile_pos x))) hA0, ?_⟩
  have hu := (hasDerivAt_id' x).sub_const bandZero
  have hv := (hasDerivAt_id' x).sub_const bandPole
  have hA' : HasDerivAt (fun x => (x - bandZero) ^ 2 + (x - bandPole) ^ 2)
      (2 * (x - bandZero) + 2 * (x - bandPole)) x :=
    ((hu.pow 2).add (hv.pow 2)).congr_deriv (by simp)
  have h₁ : HasDerivAt
      (fun x => 2 * ((x - bandZero) * (x - bandPole)) / ((x - bandZero) ^ 2 + (x - bandPole) ^ 2))
      (2 * (bandPole - bandZero) / A * (((x - bandZero) ^ 2 - (x - bandPole) ^ 2) / A)) x := by
    refine (((hu.mul hv).const_mul 2).div hA' hA0.ne').congr_deriv ?_
    simp only [Pi.mul_apply, ← hA]
    field_simp
    rw [hA]
    ring
  have h₂ : HasDerivAt
      (fun x => ((x - bandZero) ^ 2 - (x - bandPole) ^ 2) /
        ((x - bandZero) ^ 2 + (x - bandPole) ^ 2))
      (-(2 * (bandPole - bandZero) / A * (2 * ((x - bandZero) * (x - bandPole)) / A))) x := by
    refine (((hu.pow 2).sub (hv.pow 2)).div hA' hA0.ne').congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one,
      ← hA]
    field_simp
    rw [hA]
    ring
  have he : ∀ z, holeAxis z t = (t / 8 * (2 * ((π'.profileHomeo.symm (z - 1 / 2) - bandZero) *
      (π'.profileHomeo.symm (z - 1 / 2) - bandPole)) /
        ((π'.profileHomeo.symm (z - 1 / 2) - bandZero) ^ 2 +
          (π'.profileHomeo.symm (z - 1 / 2) - bandPole) ^ 2)),
      t / 8 * (((π'.profileHomeo.symm (z - 1 / 2) - bandZero) ^ 2 -
        (π'.profileHomeo.symm (z - 1 / 2) - bandPole) ^ 2) /
        ((π'.profileHomeo.symm (z - 1 / 2) - bandZero) ^ 2 +
          (π'.profileHomeo.symm (z - 1 / 2) - bandPole) ^ 2))) := fun z => by
    simp only [holeAxis, holePlane_middle, holeDir_apply]
    simp [π', div_eq_inv_mul]
  refine ((((h₁.comp y hx).const_mul (t / 8)).prodMk
    ((h₂.comp y hx).const_mul (t / 8))).congr_of_eventuallyEq
      (Eventually.of_forall he)).congr_deriv ?_
  rw [he y, Prod.smul_mk, Prod.mk.injEq]
  simp only [smul_eq_mul]
  constructor <;> ring

/-- **Across the coupon of a ball the slope grows.** -/
theorem hasDerivAt_slope_holeAxis {y t : ℝ} (hy : y ≤ 3 / 4) (ht : t ∈ Ioc (0 : ℝ) (2 / 3)) :
    ∃ c > (0 : ℝ), HasDerivAt
      (fun z => pageSlope (axisY (holeAxis z t)) (axisZ (holeAxis z t))) c y := by
  obtain ⟨k, hk, hd⟩ := hasDerivAt_holeAxis y t
  have h1 : HasDerivAt (fun z => (holeAxis z t).1) (k * (holeAxis y t).2) y := by
    simpa [Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := holeAxis y t)).comp_hasDerivAt y hd
  have h2 : HasDerivAt (fun z => (holeAxis z t).2) (k * -(holeAxis y t).1) y := by
    simpa [Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := holeAxis y t)).comp_hasDerivAt y hd
  obtain ⟨m, hm, h⟩ := hasDerivAt_pageSlope_axis h1 h2 (holeAxis_offRay hy ht).1
  obtain ⟨ha, he⟩ := abs_holeAxis_le y (Ioc_subset_Icc_self ht)
  have hpos := axisTurn_pos ha he (holeAxis_ne y ht.1)
  refine ⟨_, ?_, h⟩
  show 0 < m * axisTurn (holeAxis y t) (k • ((holeAxis y t).2, -(holeAxis y t).1) : ℝ × ℝ)
  rw [axisTurn_smul]
  exact mul_pos hm (mul_pos hk hpos)

end Ball

section Column

theorem columnDenom_pos {v : ℝ} (hv : |v| ≤ 1 / 32) : 3 < 4 * limitOffset + v := by
  linarith [limitOffset_mem.1, (abs_le.1 hv).1]

theorem abs_columnRatio_le {v : ℝ} (hv : |v| ≤ 1 / 32) :
    |v / (4 * limitOffset + v)| ≤ 1 / 96 := by
  have h := columnDenom_pos hv
  rw [abs_div, abs_of_pos (by linarith : 0 < 4 * limitOffset + v), div_le_iff₀ (by linarith)]
  linarith

theorem abs_columnDist_le {v : ℝ} (hv : |v| ≤ 1 / 32) : |columnDist v| ≤ 1 / 25 := by
  have hm := abs_columnRatio_le hv
  have hm2 : (v / (4 * limitOffset + v)) ^ 2 ≤ (1 / 96) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have h3 : √3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [columnDist, abs_div, abs_of_pos (by linarith : 0 < 1 - (v / (4 * limitOffset + v)) ^ 2),
    div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by positivity : 0 < 2 * √3)]
  calc 2 * √3 * |v / (4 * limitOffset + v)| ≤ 2 * (7 / 4) * (1 / 96) :=
        mul_le_mul (by linarith) hm (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

theorem hasDerivAt_columnDist {v : ℝ} (hv : |v| ≤ 1 / 32) :
    ∃ c > (0 : ℝ), HasDerivAt columnDist c v := by
  have h := columnDenom_pos hv
  have hl := limitOffset_mem.1
  have hm : HasDerivAt (fun v => v / (4 * limitOffset + v))
      (4 * limitOffset / (4 * limitOffset + v) ^ 2) v := by
    refine ((hasDerivAt_id v).div ((hasDerivAt_id v).const_add _)
      (by simp; linarith)).congr_deriv ?_
    simp
  set m := v / (4 * limitOffset + v)
  have hm2 : m ^ 2 ≤ (1 / 96) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_columnRatio_le hv) 2
  refine ⟨2 * √3 * (1 + m ^ 2) / (1 - m ^ 2) ^ 2 *
    (4 * limitOffset / (4 * limitOffset + v) ^ 2), ?_, ?_⟩
  · refine mul_pos (div_pos (by positivity) (pow_pos (by linarith) 2))
      (div_pos (by linarith) (pow_pos (by linarith) 2))
  · refine ((hm.const_mul (2 * √3)).div ((hm.pow 2).const_sub 1)
      (show 1 - m ^ 2 ≠ 0 by linarith)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simp only [← show m = v / (4 * limitOffset + v) from rfl]
    field_simp
    ring

theorem axisAngle_column (u : ℝ) :
    axisAngle (Real.sinh (bandWidth / 2 * (1 - (1 - u) / 64))) = π * (1 - (1 - u) / 64) := by
  rw [axisAngle, show bandWidth / 2 * (1 - (1 - u) / 64) =
    bandWidth * ((1 - (1 - u) / 64) / 2) by ring, bandHeight_sinh]
  ring

/-- On the coupon of a column the coordinates are near `-2` on the first axis. -/
theorem columnAxis_bounds {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    axisY (columnAxis v u) ^ 2 + axisZ (columnAxis v u) ^ 2 ∈ Icc (7 / 2 : ℝ) (21 / 5) ∧
      axisY (columnAxis v u) ≤ -(19 / 10) ∧
      0 ≤ Real.sin (axisAngle (columnAxis v u).2) ∧
      (u < 1 → 0 < Real.sin (axisAngle (columnAxis v u).2)) ∧
      0 < axisFactor (columnAxis v u).1 - Real.cos (axisAngle (columnAxis v u).2) := by
  have ha := abs_columnDist_le hv
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  set q := axisFactor (columnDist v) with hq
  have hs0 : 1 ≤ √(1 + columnDist v ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (columnDist v)])
  have hs1 : √(1 + columnDist v ^ 2) ≤ 1 + 1 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hq1 : q ∈ Icc (24 / 25 : ℝ) (26 / 25 + 1 / 1000) := by
    rw [hq, axisFactor]
    constructor <;> linarith
  set δ := π * ((1 - u) / 64) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg Real.pi_pos.le (by linarith [hu.2])
  have hδ1 : δ ≤ 1 / 40 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2, hu.1]
  have hc : Real.cos (π * (1 - (1 - u) / 64)) = -Real.cos δ := by
    rw [show π * (1 - (1 - u) / 64) = π - δ by rw [hδ]; ring, Real.cos_pi_sub]
  have hs : Real.sin (π * (1 - (1 - u) / 64)) = Real.sin δ := by
    rw [show π * (1 - (1 - u) / 64) = π - δ by rw [hδ]; ring, Real.sin_pi_sub]
  have hc1 := Real.cos_le_one δ
  have hc0 : 999 / 1000 ≤ Real.cos δ := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := δ), pow_le_pow_left₀ hδ0 hδ1 2]
  simp only [columnAxis, axisY, axisZ, axisAngle_column, hc, hs, ← hq]
  refine ⟨?_, ?_, Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_gt_three]),
    fun h => Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
      (by linarith [Real.pi_gt_three]), by linarith [hq1.1]⟩
  · rw [show (q * -Real.cos δ - 1) ^ 2 + (q * Real.sin δ) ^ 2 = q ^ 2 + 2 * q * Real.cos δ + 1 by
      linear_combination q ^ 2 * Real.sin_sq_add_cos_sq δ]
    obtain ⟨q1, q2⟩ := hq1
    constructor <;> nlinarith [mul_le_mul q1 q1 (by norm_num) (by linarith),
      mul_le_mul q2 q2 (by linarith) (by norm_num), mul_le_mul q1 hc0 (by norm_num) (by linarith)]
  · nlinarith [hq1.1]

/-- **The four slopes on the coupon of a column.** -/
theorem hasDerivAt_slope_columnAxis {v u : ℝ} (hv : |v| ≤ 1 / 32)
    (hu : u ∈ Ico (3 / 4 : ℝ) 1) :
    (∃ c > (0 : ℝ), HasDerivAt
      (fun w => pageSlope (axisY (columnAxis w u)) (axisZ (columnAxis w u))) c v) ∧
    ∃ c < (0 : ℝ), HasDerivAt
      (fun w => pageSlope (axisY (columnAxis v w)) (axisZ (columnAxis v w))) c u := by
  obtain ⟨-, hY, -, hsin, hqc⟩ := columnAxis_bounds hv (Ico_subset_Icc_self hu)
  obtain ⟨d, hd, hρ⟩ := hasDerivAt_columnDist hv
  have hh := hasDerivAt_columnHeight u
  have hneg : axisY (columnAxis v u) < 0 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := hasDerivAt_pageSlope_axis hρ
      (hasDerivAt_const v (columnAxis v u).2) (Or.inl hneg)
    refine ⟨_, ?_, h⟩
    show 0 < m * axisTurn (columnAxis v u) (d, 0)
    simp only [axisTurn, zero_div, mul_zero, sub_zero]
    exact mul_pos hm (mul_pos (hsin hu.2) (div_pos hd (Real.sqrt_pos.2 (by positivity))))
  · obtain ⟨m, hm, h⟩ := hasDerivAt_pageSlope_axis (hasDerivAt_const u (columnAxis v u).1) hh
      (Or.inl hneg)
    refine ⟨_, ?_, h⟩
    refine mul_neg_of_pos_of_neg hm ?_
    show axisTurn (columnAxis v u)
      (0, Real.cosh (bandWidth / 2 * (1 - (1 - u) / 64)) * (bandWidth / 2 * (1 / 64))) < 0
    simp only [axisTurn, zero_div, mul_zero, zero_sub, neg_neg_iff_pos]
    have := bandWidth_pos
    have := Real.cosh_pos (bandWidth / 2 * (1 - (1 - u) / 64))
    exact mul_pos hqc (by positivity)

/-- **The length grows in both directions on the coupon of a column.** -/
theorem hasDerivAt_log_columnAxis {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Ico (3 / 4 : ℝ) 1) :
    (∃ c > (0 : ℝ), HasDerivAt (fun w =>
      Real.log √(axisY (columnAxis w u) ^ 2 + axisZ (columnAxis w u) ^ 2)) c v) ∧
    ∃ c > (0 : ℝ), HasDerivAt (fun w =>
      Real.log √(axisY (columnAxis v w) ^ 2 + axisZ (columnAxis v w) ^ 2)) c u := by
  obtain ⟨hn, -, -, hsin, hqc⟩ := columnAxis_bounds hv (Ico_subset_Icc_self hu)
  obtain ⟨d, hd, hρ⟩ := hasDerivAt_columnDist hv
  have hh := hasDerivAt_columnHeight u
  have hpos : 0 < axisY (columnAxis v u) ^ 2 + axisZ (columnAxis v u) ^ 2 := by linarith [hn.1]
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := hasDerivAt_log_axis hρ (hasDerivAt_const v (columnAxis v u).2) hpos
    refine ⟨_, ?_, h⟩
    show 0 < m * axisGrowth (columnAxis v u) (d, 0)
    simp only [axisGrowth, zero_div, mul_zero, add_zero]
    exact mul_pos hm (mul_pos hqc (div_pos hd (Real.sqrt_pos.2 (by positivity))))
  · obtain ⟨m, hm, h⟩ := hasDerivAt_log_axis (hasDerivAt_const u (columnAxis v u).1) hh hpos
    refine ⟨_, ?_, h⟩
    refine mul_pos hm ?_
    show 0 < axisGrowth (columnAxis v u)
      (0, Real.cosh (bandWidth / 2 * (1 - (1 - u) / 64)) * (bandWidth / 2 * (1 / 64)))
    simp only [axisGrowth, zero_div, mul_zero, zero_add]
    have := bandWidth_pos
    have := Real.cosh_pos (bandWidth / 2 * (1 - (1 - u) / 64))
    exact mul_pos (hsin hu.2) (by positivity)

end Column

end BordismPresentation.ModularFunctor

end
