/-
The directions of the ribbons of the picture of the S-move near the centres of the balls.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegZones
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PageOrder

/-!
# The directions of the legs

Near the centre of a ball the three ribbons run on a cone in the plane of the axes: the first in
front below the axis, the second below it further back, the third behind or steeply above it.
So their slopes in the page are ordered and avoid its pole, at every distance up to `9/64`.

## Main definitions

* `BordismPresentation.ModularFunctor.legPlace`: the place of a leg between the coupon and the
  hole.
* `BordismPresentation.ModularFunctor.IsBandPath`: the centre of the first hole moves from its
  place on the real axis towards the origin.

## Main results

* `BordismPresentation.ModularFunctor.isBandPath_holeMotion`, `isBandPath_turnedMotion`.
* `BordismPresentation.ModularFunctor.exists_hopfSpace_cone`: the cone and the order on it.
-/

open Set RibbonGraphB
open scoped Real ComplexConjugate

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The place of the leg `k` at the share `μ` of the way from the hole to the coupon. -/
def legPlace (μ : ℝ) (k : ℕ) : ℝ :=
  holePlace k + μ * (1 / 4 - holePlace k / 2)

/-- The centre of the first hole stays on the real axis between its place and the origin. -/
def IsBandPath (Θ : ℝ → ℂ → ℂ) : Prop :=
  ∀ s, (Θ s (holeCoord 0)).im = 0 ∧
    (Θ s (holeCoord 0)).re ∈ Icc (holeCoord 0).re 0

theorem holeMotion_centre_re_mem (t : ℝ) :
    (holeMotion t (holeCoord 0)).re ∈ Icc (holeCoord 0).re 0 := by
  obtain ⟨s, hs, h⟩ := exists_holeMotion_centre t
  have hm := (holeCoord_mem (w := 0) (by simp)).1
  have hn : (holeCoord 0).re < 0 := by
    by_contra hn
    nlinarith [bandWidth_pos, mul_nonneg bandWidth_pos.le (not_lt.1 hn)]
  rw [h.eq_of_nhds, holeSegment, holeParam_holeCoord (by simp), smul_zero, sub_zero]
  simp only [Complex.smul_re, smul_eq_mul, mem_Icc]
  constructor <;> nlinarith [hs.1, hs.2]

theorem isBandPath_holeMotion : IsBandPath holeMotion := fun s =>
  ⟨holeMotion_centre_im s, holeMotion_centre_re_mem s⟩

theorem isBandPath_turnedMotion : IsBandPath turnedMotion := fun s => by
  rw [turnedMotion_centre]
  exact ⟨holeMotion_centre_im _, holeMotion_centre_re_mem _⟩

theorem holePlace_values :
    holePlace 0 = 1 / 4 ∧ holePlace 1 = 5 / 8 ∧ holePlace 2 = 13 / 16 := by
  simp only [holePlace, wordPlacement, wordPos]
  norm_num

/-- The places of the three legs keep their order. -/
theorem legPlace_mem {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    legPlace μ 0 < legPlace μ 1 ∧ legPlace μ 1 ≤ 5 / 8 ∧ 21 / 32 ≤ legPlace μ 2 ∧
      legPlace μ 2 ≤ 13 / 16 := by
  obtain ⟨h0, h1, h2⟩ := holePlace_values
  simp only [legPlace, h0, h1, h2]
  obtain ⟨a, b⟩ := hμ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The point of the real axis over the place `y`. -/
def placeAbscissa (y : ℝ) : ℝ :=
  (wordPlacement 3).profileHomeo.symm (y - 1 / 2)

theorem holePlane_placeAbscissa (y : ℝ) : holePlane (1 / 2, y) = (placeAbscissa y : ℂ) :=
  holePlane_middle y

theorem strictMono_placeAbscissa : StrictMono placeAbscissa := fun y z h => by
  refine (wordPlacement 3).strictMono_profile.lt_iff_lt.1 ?_
  simp only [placeAbscissa, ← Placement.profileHomeo_apply, Homeomorph.apply_symm_apply]
  linarith

theorem placeAbscissa_values : placeAbscissa (5 / 8) = 2 ∧ placeAbscissa (21 / 32) = 5 / 2 ∧
    placeAbscissa (13 / 16) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [placeAbscissa, Homeomorph.symm_apply_eq, Placement.profileHomeo_apply]
  · rw [(wordPlacement 3).profile_eq_line_of_abs (i := 1) (by norm_num) (by norm_num)]
    norm_num [wordPlacement, wordPos]
  · rw [(wordPlacement 3).profile_eq_line_of_abs (i := 1) (by norm_num) (by norm_num)]
    norm_num [wordPlacement, wordPos]
  · rw [(wordPlacement 3).profile_eq_line_of_abs (i := 2) (by norm_num) (by norm_num)]
    norm_num [wordPlacement, wordPos]

theorem limitOffset_le : limitOffset ≤ 13 / 15 := by
  nlinarith [limitOffset_sq, limitOffset_mem.1]

section Real

variable {x : ℝ}

/-- A direction over the real axis, by the distance `x - 3` from the middle of the band. -/
theorem holeDir_ofReal (x : ℝ) : holeDir (x : ℂ) =
    (((x - 3) ^ 2 - limitOffset ^ 2) / ((x - 3) ^ 2 + limitOffset ^ 2), 0,
      2 * limitOffset * (x - 3) / ((x - 3) ^ 2 + limitOffset ^ 2)) := by
  have hA : (x - 3) ^ 2 + limitOffset ^ 2 ≠ 0 := by
    rw [limitOffset_sq]
    positivity
  rw [holeDir_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, bandZero, bandPole, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq]
  rw [show (x - (3 - limitOffset)) ^ 2 + (0 : ℝ) ^ 2 + ((x - (3 + limitOffset)) ^ 2 + 0 ^ 2) =
    2 * ((x - 3) ^ 2 + limitOffset ^ 2) by ring]
  refine ⟨?_, by ring, ?_⟩ <;> field_simp <;> ring

theorem holeDir_den_pos (x : ℝ) : 0 < (x - 3) ^ 2 + limitOffset ^ 2 := by
  rw [limitOffset_sq]
  positivity

/-- Up to `4` the direction is below the axis or steeply above it. -/
theorem holeDir_steep (hx : x ≤ 4) :
    (holeDir (x : ℂ)).2.2 ≤ 0 ∨ (holeDir (x : ℂ)).1 ≤ (holeDir (x : ℂ)).2.2 / 6 := by
  rw [holeDir_ofReal]
  have hA := holeDir_den_pos x
  obtain ⟨l1, -⟩ := limitOffset_mem
  rcases le_total x 3 with h | h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hA.le)
  · refine Or.inr ?_
    rw [div_div, div_le_div_iff₀ hA (by positivity)]
    have : (x - 3) ^ 2 - limitOffset ^ 2 ≤ 2 * limitOffset * (x - 3) / 6 := by
      rw [limitOffset_sq]
      nlinarith
    nlinarith

/-- Up to the zero of the band map the direction is in front, below the axis. -/
theorem holeDir_front (hx : x ≤ bandZero) :
    0 ≤ (holeDir (x : ℂ)).1 ∧ (holeDir (x : ℂ)).2.2 < 0 ∧
      (x < bandZero → 0 < (holeDir (x : ℂ)).1) := by
  rw [holeDir_ofReal]
  have hA := holeDir_den_pos x
  obtain ⟨l1, -⟩ := limitOffset_mem
  rw [bandZero] at hx ⊢
  refine ⟨div_nonneg (by nlinarith) hA.le, div_neg_of_neg_of_pos (by nlinarith) hA,
    fun h => div_pos (by nlinarith) hA⟩

/-- Up to the zero of the band map the direction falls towards the back. -/
theorem holeDir_third_lt {x₁ x₂ : ℝ} (h : x₁ < x₂) (h2 : x₂ ≤ bandZero) :
    (holeDir (x₂ : ℂ)).2.2 < (holeDir (x₁ : ℂ)).2.2 := by
  rw [holeDir_ofReal, holeDir_ofReal]
  obtain ⟨l1, -⟩ := limitOffset_mem
  rw [bandZero] at h2
  set u := x₁ - 3 with hu
  set v := x₂ - 3
  have huv : u < v := by linarith
  have hv : v ≤ -limitOffset := by linarith
  rw [div_lt_div_iff₀ (holeDir_den_pos _) (holeDir_den_pos _)]
  have : limitOffset ^ 2 < u * v := by nlinarith
  nlinarith [mul_pos (mul_pos (sub_pos.2 huv) (sub_pos.2 this)) (show 0 < limitOffset by linarith)]

/-- Between `5/2` and the middle the direction is behind the axis. -/
theorem holeDir_behind (h1 : 5 / 2 ≤ x) (h2 : x ≤ 3) :
    (holeDir (x : ℂ)).1 < 0 ∧
      |(holeDir (x : ℂ)).2.2| ≤ 7 / 4 * |(holeDir (x : ℂ)).1| := by
  rw [holeDir_ofReal]
  have hA := holeDir_den_pos x
  have hl := limitOffset_le
  obtain ⟨l1, -⟩ := limitOffset_mem
  have hn : (x - 3) ^ 2 - limitOffset ^ 2 < 0 := by nlinarith
  refine ⟨div_neg_of_neg_of_pos hn hA, ?_⟩
  rw [abs_of_neg (div_neg_of_neg_of_pos hn hA),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hA.le), ← neg_div, ← neg_div,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hA, limitOffset_sq]
  nlinarith

/-- Past the pole of the band map the direction is above the axis. -/
theorem holeDir_above (hx : bandPole ≤ x) : 0 < (holeDir (x : ℂ)).2.2 := by
  rw [holeDir_ofReal]
  obtain ⟨l1, -⟩ := limitOffset_mem
  rw [bandPole] at hx
  exact div_pos (by nlinarith) (holeDir_den_pos x)

end Real

/-- On the real axis of the band the directions are in front and rise with the coordinate. -/
theorem bandDir_real {y : ℂ} (hy : y.im = 0) :
    bandDir y = ((Real.cosh (bandWidth * y.re))⁻¹, 0,
      Real.sinh (bandWidth * y.re) / Real.cosh (bandWidth * y.re)) := by
  simp [bandDir, hy, div_eq_inv_mul]

theorem sinh_div_cosh_mono {u v : ℝ} (h : u ≤ v) :
    Real.sinh u / Real.cosh u ≤ Real.sinh v / Real.cosh v := by
  rw [div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
  have := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at this
  linarith

/-- The direction of the first hole as it moves. -/
theorem bandDir_bandPath {Θ : ℝ → ℂ → ℂ} (hB : IsBandPath Θ) (s : ℝ) :
    0 < (bandDir (Θ s (holeCoord 0))).1 ∧ (bandDir (Θ s (holeCoord 0))).2.2 ≤ 0 ∧
      (holeDir ((0 : ℝ) : ℂ)).2.2 ≤ (bandDir (Θ s (holeCoord 0))).2.2 := by
  obtain ⟨him, h1, h2⟩ := hB s
  have h0 : holeDir ((0 : ℝ) : ℂ) = bandDir (holeCoord 0) := by
    rw [← holeDir_half (w := 0) (by simp)]
    simp
  rw [h0, bandDir_real him, bandDir_real holeCoord_zero_im]
  refine ⟨inv_pos.2 (Real.cosh_pos _), ?_,
    sinh_div_cosh_mono (mul_le_mul_of_nonneg_left h1 bandWidth_pos.le)⟩
  have := sinh_div_cosh_mono (mul_le_mul_of_nonneg_left h2 bandWidth_pos.le)
  simpa using this

/-- Where the shell has begun the legs are over their holes, in one of three kinds of
directions; before, in the directions over the real axis. -/
theorem slabDir_leg {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {μ r : ℝ}
    (hμ0 : 33 / 32 < r → μ = 0) {k : ℕ} (hk : k < 3) :
    slabDir Θ (1 / 2, legPlace μ k, r) =
      if r ≤ 33 / 32 then holeDir (placeAbscissa (legPlace μ k) : ℂ)
      else if k = 0 then bandDir (Θ (smoothStep (1 / 32) (1 / 16) (r - 1)) (holeCoord 0))
      else holeDir ((2 * (k : ℝ) + smoothStep (1 / 32) (1 / 16) (r - 1) *
        (if k = 1 then bandZero - 2 else bandPole - 4) : ℝ) : ℂ) := by
  split_ifs with hr h0
  · rw [slabDir_of_le hΘ hr, holePlane_placeAbscissa]
  · subst h0
    rw [show legPlace μ 0 = holePlace 0 by simp [legPlace, hμ0 (not_le.1 hr)],
      slabDir_first _ _ (by norm_num)]
    simp
  all_goals
    rw [show legPlace μ k = holePlace k by simp [legPlace, hμ0 (not_le.1 hr)],
      slabDir_hole hΘ (by omega) _ _ (by norm_num)]
    simp [*]

/-- **The three legs on the cone**: in the plane of the axes, off the pole of the page and with
slopes in their order. -/
theorem exists_hopfSpace_cone {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hB : IsBandPath Θ) {μ r : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hμ0 : 33 / 32 < r → μ = 0)
    (hr : r ∈ Ioc (0 : ℝ) (9 / 8)) :
    ∃ a e : Fin 3 → ℝ,
      (∀ k : Fin 3, hopfSpace Θ (1 / 2, legPlace μ k, r) = (a k, 0, e k) ∧
        a k ^ 2 + e k ^ 2 = (r / 8) ^ 2 ∧ (e k ≤ 0 ∨ a k ≤ e k / 6)) ∧
      StrictMono fun k => pageSlope (axisY (a k, e k)) (axisZ (a k, e k)) := by
  obtain ⟨h01, h1, h2, h2'⟩ := legPlace_mem hμ
  obtain ⟨v1, v2, v4⟩ := placeAbscissa_values
  have hs := smoothStep_shell_mem (r - 1)
  obtain ⟨hsh1, hsh2⟩ := bandShift_mem
  set S := smoothStep (1 / 32) (1 / 16) (r - 1)
  set d : Fin 3 → ℝ × ℝ × ℝ := fun k => slabDir Θ (1 / 2, legPlace μ k, r) with hd
  have hx1 : placeAbscissa (legPlace μ 1) ≤ bandZero := by
    refine (strictMono_placeAbscissa.monotone h1).trans ?_
    rw [v1, bandZero]
    linarith [limitOffset_mem.2]
  have hx1' : 2 + S * (bandZero - 2) ≤ bandZero ∧ 0 < 2 + S * (bandZero - 2) := by
    obtain ⟨e1, e2⟩ := abs_le.1 hsh1
    have : 0 ≤ bandZero - 2 := by
      rw [bandZero]
      linarith [limitOffset_mem.2]
    constructor <;> nlinarith [hs.1, hs.2]
  have hx2 : bandPole ≤ 4 + S * (bandPole - 4) ∧ 4 + S * (bandPole - 4) ≤ 4 := by
    have : bandPole - 4 ≤ 0 := by
      rw [bandPole]
      linarith [limitOffset_mem.2]
    constructor <;> nlinarith [hs.1, hs.2]
  have hd0 : d 0 = if r ≤ 33 / 32 then holeDir (placeAbscissa (legPlace μ 0) : ℂ)
      else bandDir (Θ S (holeCoord 0)) :=
    (slabDir_leg hΘ hμ0 (k := 0) (by norm_num)).trans (by simp only [↓reduceIte, S])
  have hd1 : d 1 = if r ≤ 33 / 32 then holeDir (placeAbscissa (legPlace μ 1) : ℂ)
      else holeDir ((2 + S * (bandZero - 2) : ℝ) : ℂ) :=
    (slabDir_leg hΘ hμ0 (k := 1) (by norm_num)).trans
      (by simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, S])
  have hd2 : d 2 = if r ≤ 33 / 32 then holeDir (placeAbscissa (legPlace μ 2) : ℂ)
      else holeDir ((4 + S * (bandPole - 4) : ℝ) : ℂ) :=
    (slabDir_leg hΘ hμ0 (k := 2) (by norm_num)).trans
      (by simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat,
        show (2 : ℝ) * 2 = 4 by norm_num, S])
  have hx0 : placeAbscissa (legPlace μ 0) < placeAbscissa (legPlace μ 1) :=
    strictMono_placeAbscissa h01
  -- the second leg is in front below the axis, the first further in front
  obtain ⟨h1a, h1e, h10⟩ : 0 ≤ (d 1).1 ∧ (d 1).2.2 < 0 ∧
      (0 < (d 0).1 ∧ (d 0).2.2 ≤ 0 ∧ (d 1).2.2 < (d 0).2.2) := by
    rw [hd0, hd1]
    split_ifs with h
    · obtain ⟨p1, p2, -⟩ := holeDir_front hx1
      obtain ⟨q1, q2, q3⟩ := holeDir_front (hx0.le.trans hx1)
      exact ⟨p1, p2, q3 (hx0.trans_le hx1), q2.le, holeDir_third_lt hx0 hx1⟩
    · obtain ⟨p1, p2, -⟩ := holeDir_front hx1'.1
      obtain ⟨q1, q2, q3⟩ := bandDir_bandPath hB S
      exact ⟨p1, p2, q1, q2, (holeDir_third_lt hx1'.2 hx1'.1).trans_le q3⟩
  -- the third is behind or above
  obtain ⟨h2s, h2b⟩ : ((d 2).2.2 ≤ 0 ∨ (d 2).1 ≤ (d 2).2.2 / 6) ∧
      ((d 2).2.2 ≤ 0 → r ≤ 33 / 32 ∧ (d 2).1 < 0 ∧ |(d 2).2.2| ≤ 7 / 4 * |(d 2).1|) := by
    rw [hd2]
    split_ifs with h
    · have hlo : 5 / 2 ≤ placeAbscissa (legPlace μ 2) :=
        v2 ▸ strictMono_placeAbscissa.monotone h2
      refine ⟨holeDir_steep (v4 ▸ strictMono_placeAbscissa.monotone h2'), fun he => ⟨h, ?_⟩⟩
      refine holeDir_behind hlo ?_
      by_contra hc
      rw [holeDir_ofReal] at he
      exact absurd he (not_le.2 (div_pos (by nlinarith [limitOffset_mem.1]) (holeDir_den_pos _)))
    · exact ⟨holeDir_steep hx2.2, fun he => absurd he (not_le.2 (holeDir_above hx2.1))⟩
  have hmid : ∀ k, (d k).2.1 = 0 := by
    intro k
    fin_cases k
    · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hd0]
      split_ifs
      · rw [holeDir_ofReal]
      · rw [bandDir_real (hB _).1]
    · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hd1]
      split_ifs <;> rw [holeDir_ofReal]
    · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, hd2]
      split_ifs <;> rw [holeDir_ofReal]
  have hunit : ∀ k, (d k).1 ^ 2 + (d k).2.2 ^ 2 = 1 := fun k => by
    have h : (d k).1 ^ 2 + (d k).2.1 ^ 2 + (d k).2.2 ^ 2 = 1 := slabDir_mem _
    rw [hmid k] at h
    linarith
  have hρ : 0 < r / 8 := by linarith [hr.1]
  have hρ1 : r / 8 ≤ 9 / 64 := by linarith [hr.2]
  refine ⟨fun k => r / 8 * (d k).1, fun k => r / 8 * (d k).2.2, fun k => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hopfSpace_eq_ray hΘ (by exact hr.2)]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    exact mul_eq_zero_of_right _ (hmid k)
  · linear_combination (r / 8) ^ 2 * hunit k
  · fin_cases k
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hρ.le h10.2.1)
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hρ.le h1e.le)
    · rcases h2s with h | h
      · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hρ.le h)
      · refine Or.inr ?_
        show r / 8 * (d 2).1 ≤ r / 8 * (d 2).2.2 / 6
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h hρ.le
  · have hsq : ∀ k, (r / 8 * (d k).1) ^ 2 + (r / 8 * (d k).2.2) ^ 2 = (r / 8) ^ 2 :=
      fun k => by linear_combination (r / 8) ^ 2 * hunit k
    have hsmall : ∀ k, (r / 8 * (d k).1) ^ 2 + (r / 8 * (d k).2.2) ^ 2 ≤ (9 / 64) ^ 2 :=
      fun k => (hsq k).trans_le (pow_le_pow_left₀ hρ.le hρ1 2)
    have hθ : ∀ k, |axisAngle (r / 8 * (d k).2.2)| < 1 := fun k => by
      have := abs_solidAngle_lt_one (p := (r / 8 * (d k).1, 0, r / 8 * (d k).2.2))
        (by simpa using hsmall k)
      exact this
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · show pageSlope (axisY (r / 8 * (d 0).1, r / 8 * (d 0).2.2))
          (axisZ (r / 8 * (d 0).1, r / 8 * (d 0).2.2)) <
        pageSlope (axisY (r / 8 * (d 1).1, r / 8 * (d 1).2.2))
          (axisZ (r / 8 * (d 1).1, r / 8 * (d 1).2.2))
      refine pageSlope_lt_of_below (mul_nonneg hρ.le h1a) (mul_lt_mul_of_pos_left ?_ hρ)
        (mul_lt_mul_of_pos_left h10.2.2 hρ) (mul_nonpos_of_nonneg_of_nonpos hρ.le h10.2.1)
        (by linarith [(abs_lt.1 (hθ 1)).1, Real.pi_gt_three])
      refine lt_of_pow_lt_pow_left₀ 2 h10.1.le ?_
      nlinarith [hunit 0, hunit 1, h10.2.1, h10.2.2]
    · show pageSlope (axisY (r / 8 * (d 1).1, r / 8 * (d 1).2.2))
          (axisZ (r / 8 * (d 1).1, r / 8 * (d 1).2.2)) <
        pageSlope (axisY (r / 8 * (d 2).1, r / 8 * (d 2).2.2))
          (axisZ (r / 8 * (d 2).1, r / 8 * (d 2).2.2))
      have he1 : r / 8 * (d 1).2.2 < 0 := mul_neg_of_pos_of_neg hρ h1e
      by_cases he : (d 2).2.2 ≤ 0
      · obtain ⟨hr32, ha2, hrat⟩ := h2b he
        refine pageSlope_lt_of_behind ((hsq 1).trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))
          (mul_nonneg hρ.le h1a) he1 (mul_neg_of_pos_of_neg hρ ha2) ?_
          (mul_nonpos_of_nonneg_of_nonpos hρ.le he) ?_
        · nlinarith [hunit 2, sq_nonneg ((d 2).1 + 1)]
        · rw [abs_mul, abs_mul, abs_of_pos hρ]
          nlinarith
      · have ha6 := h2s.resolve_left he
        have he2 : 0 < r / 8 * (d 2).2.2 := mul_pos hρ (not_le.1 he)
        have hb : |r / 8 * (d 2).1| ≤ 9 / 64 :=
          abs_le_of_sq_le_sq (by nlinarith [hsmall 2]) (by norm_num)
        have hb' : r / 8 * (d 2).2.2 ≤ 9 / 64 :=
          (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith [hsmall 2]) (by norm_num))
        refine pageSlope_lt_of_above
          (axisZ_neg_of_neg he1 (by linarith [(abs_lt.1 (hθ 1)).1, Real.pi_gt_three]))
          (axisZ_pos_of_pos he2 (by linarith [(abs_lt.1 (hθ 2)).2, Real.pi_gt_three])) ?_
        have hY := axisY_le_of_small hb (r / 8 * (d 2).2.2)
        rcases le_total (r / 8 * (d 2).1) 0 with h | h
        · rw [max_eq_right h, mul_zero] at hY
          exact hY.trans_lt
            (axisZ_pos_of_pos he2 (by linarith [(abs_lt.1 (hθ 2)).2, Real.pi_gt_three]))
        · rw [max_eq_left h] at hY
          have hZ := axisZ_ge_of_small h he2.le hb'
          nlinarith

end BordismPresentation.ModularFunctor

end
