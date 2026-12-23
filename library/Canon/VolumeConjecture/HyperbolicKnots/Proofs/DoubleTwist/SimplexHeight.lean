import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexSaddleAbove

/-!
# The potential of a double twist knot at imaginary heights in the third variable

The third variable is summed without a derivative.  A height `t` in this variable raises the
potential by less than `2 π |t|`, and for large `t` the difference becomes small.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.re_simplexPotential_le`: the bound for all heights.
* `KashaevVolumeConjecture.DoubleTwist.exists_re_simplexPotential_lt`: the bound for large heights.
-/

noncomputable section

open Complex Finset
open VolumeConjecture.Expansion
open WRT.FigureEightAsymptotics
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {a : Fin 4 → ℝ} {x : Fin 3 → ℝ}

/-- The growth of the height in the imaginary direction is convex in the real part. -/
theorem convexOn_height_sub (s : ℝ) :
    ConvexOn ℝ (Set.Icc 0 (π / 2)) fun x => height x s - height x 0 := by
  have hπ := Real.pi_pos
  have hd : ∀ x ∈ Set.Ioo 0 (π / 2), HasDerivAt (fun x => height x s - height x 0)
      (-Real.log (4 * (Real.sin x ^ 2 + Real.sinh s ^ 2)) + Real.log (4 * Real.sin x ^ 2)) x :=
    fun x hx => ((hasDerivAt_height_fst hx.1 (by linarith [hx.2]) s).sub
      (hasDerivAt_height_fst hx.1 (by linarith [hx.2]) 0)).congr_deriv (by simp)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) ?_ ?_ ?_
  · exact ((continuousOn_height_fst s).sub (continuousOn_height_fst 0)).mono
      (Set.Icc_subset_Icc_right (by linarith))
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx0 := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hy0 := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
    have h1 : Real.sin x ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hx.1]) hy.2.le hxy
    rw [neg_add_eq_sub, neg_add_eq_sub, sub_le_sub_iff, ← Real.log_mul (by positivity)
      (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have h2 : Real.sin x ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hx0.le h1 2
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sinh s))]

/-- **A height in the angles of a quadrilateral** raises the sum by less than `2 π` times the
height. -/
theorem sum_height_le (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = π) (s : ℝ) :
    ∑ i, height (a i) s ≤ ∑ i, height (a i) 0 + 2 * π * |s| := by
  have hπ := Real.pi_pos
  suffices h : ∑ i, (height (a i) s - height (a i) 0) ≤ 2 * π * |s| by
    rw [sum_sub_distrib] at h
    linarith
  by_cases hall : ∀ i, a i ≤ π / 2
  · refine (sum_le_sum fun i _ => (le_abs_self _).trans
      (abs_height_sub_le ⟨(ha i).le, hall i⟩ s 0)).trans_eq ?_
    rw [sub_zero, ← sum_mul, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
      Fintype.card_fin]
    ring
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h1 := add_sum_erase univ a (mem_univ i)
    rw [hsum] at h1
    have hb : ∑ j ∈ univ.erase i, a j = π - a i := by linarith
    have hpos : 0 < π - a i := by
      rw [← hb]
      refine sum_pos (fun j _ => ha j) ⟨i + 1, by simp⟩
    have h2 : ∀ j ∈ univ.erase i, height (a j) s - height (a j) 0 ≤
        a j / (π - a i) * (height (π - a i) s - height (π - a i) 0) +
          (1 - a j / (π - a i)) * (π * |s|) := fun j hj => by
      have h3 : a j ≤ π - a i := by
        rw [← hb]
        exact single_le_sum (fun k _ => (ha k).le) hj
      have h4 := (convexOn_height_sub s).2 (x := π - a i) (y := 0) ⟨hpos.le, by linarith⟩
        ⟨le_rfl, by linarith⟩ (div_nonneg (ha j).le hpos.le)
        (sub_nonneg.2 ((div_le_one hpos).2 h3)) (add_sub_cancel _ _)
      simpa only [smul_eq_mul, height_zero_left, div_mul_cancel₀ _ hpos.ne', mul_zero, add_zero,
        abs_zero, sub_zero] using h4
    rw [← add_sum_erase univ _ (mem_univ i)]
    have hi' : a i ∈ Set.Icc 0 π := ⟨(ha i).le, by linarith⟩
    have h5 := sum_le_sum h2
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib (f := fun _ => (1 : ℝ)), ← sum_div,
      hb, div_self hpos.ne', sum_const, card_erase_of_mem (mem_univ i), height_pi_sub hi',
      height_pi_sub hi'] at h5
    norm_num at h5 ⊢
    linarith

/-- The height far from the real line. -/
theorem height_le {x s : ℝ} (hx : x ∈ Set.Icc 0 π) (hs : 0 < s) :
    height x s ≤ π * s - x * Real.log (4 * Real.sinh s ^ 2) := by
  have hs' := Real.sinh_pos_iff.2 hs
  have h : AntitoneOn (fun y => height y s + y * Real.log (4 * Real.sinh s ^ 2))
      (Set.Icc 0 π) := by
    have hd : ∀ y ∈ Set.Ioo 0 π,
        HasDerivAt (fun y => height y s + y * Real.log (4 * Real.sinh s ^ 2))
          (-Real.log (4 * (Real.sin y ^ 2 + Real.sinh s ^ 2)) +
            1 * Real.log (4 * Real.sinh s ^ 2)) y := fun y hy =>
      (hasDerivAt_height_fst hy.1 hy.2 s).add ((hasDerivAt_id y).mul_const _)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuousOn_height_fst s).add (by fun_prop)) ?_ ?_ <;> rw [interior_Icc]
    · exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y hy).deriv, one_mul, neg_add_nonpos_iff]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [sq_nonneg (Real.sin y)]
  have h1 := h ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  simp only [height_zero_left, abs_of_pos hs, zero_mul, add_zero] at h1
  linarith

/-- The real part of the potential at a height in the third variable. -/
theorem re_simplexPotential_vertical (k l : ℤ) (hx : ∀ i, 0 < realCorner x i) (t : ℝ) :
    (simplexPotential k l (complexPoint x ![0, 0, t])).re =
      (∑ i, height (π * realCorner x i) (π * |t|)) / π := by
  have h1 : ∀ i, (lob (π * corner (complexPoint x ![0, 0, t]) i)).re =
      height (π * realCorner x i) (π * |t|) := fun i => by
    have h := pi_mul_corner_mem (complexPoint_mem_simplexDomain hx 0) i
    have h2 : π * realCorner x i ∈ Set.Ioo 0 π := by
      rwa [corner_complexPoint_zero, ← ofReal_mul, angleStrip, Set.mem_ofPred, ofReal_re] at h
    have h3 : cornerMap ![0, 0, t] i = |t| ∨ cornerMap ![0, 0, t] i = -|t| := by
      fin_cases i <;> rcases abs_choice t with h | h <;> simp [cornerMap, h]
    rw [corner_complexPoint, mul_add, ← mul_assoc, ← ofReal_mul, ← ofReal_mul,
      re_lob_add_mul_I h2.1 h2.2]
    rcases h3 with h3 | h3 <;> rw [h3]
    rw [mul_neg, height_neg (Set.Ioo_subset_Icc_self h2)]
  rw [simplexPotential, add_re, simplexRate, div_ofReal_re, re_sum, sum_congr rfl fun i _ => h1 i]
  have h3 : π * I * (k * (complexPoint x ![0, 0, t] 0 - 1 / 2) ^ 2 +
      l * (complexPoint x ![0, 0, t] 1 - 1 / 2) ^ 2) =
        ((π * (k * (x 0 - 1 / 2) ^ 2 + l * (x 1 - 1 / 2) ^ 2) : ℝ) : ℂ) * I := by
    simp [complexPoint_apply]
    ring
  rw [h3, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The corner coordinates, read as angles, add up to `π`. -/
theorem sum_pi_mul_realCorner (x : Fin 3 → ℝ) : ∑ i, π * realCorner x i = π := by
  rw [← mul_sum, sum_realCorner, mul_one]

/-- A height `t` in the third variable raises the potential by at most `2 π |t|`. -/
theorem re_simplexPotential_le (k l : ℤ) (hx : ∀ i, 0 < realCorner x i) (t : ℝ) :
    (simplexPotential k l (complexPoint x ![0, 0, t])).re - 2 * π * |t| ≤
      (simplexPotential k l (complexPoint x 0)).re := by
  have hπ := Real.pi_pos
  have h0 := re_simplexPotential_vertical k l hx 0
  have e0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have h1 := sum_height_le (fun i => mul_pos hπ (hx i)) (sum_pi_mul_realCorner x) (π * |t|)
  rw [e0, abs_zero, mul_zero] at h0
  rw [h0, re_simplexPotential_vertical k l hx t, sub_le_iff_le_add, div_le_iff₀ hπ, add_mul,
    div_mul_cancel₀ _ hπ.ne']
  rw [abs_mul, abs_of_pos hπ, abs_abs] at h1
  linarith

/-- At a large height in the third variable the potential is small. -/
theorem exists_re_simplexPotential_lt (k l : ℤ) {V : ℝ} (hV : 0 < V) :
    ∃ T > 0, ∀ x, (∀ i, 0 < realCorner x i) → ∀ t : ℝ, |t| = T →
      (simplexPotential k l (complexPoint x ![0, 0, t])).re - 2 * π * |t| < V := by
  have hπ := Real.pi_pos
  have h1 : Filter.Tendsto (fun T : ℝ => Real.exp (-(2 * (π * T)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_id.const_mul_atTop hπ).const_mul_atTop two_pos)
  obtain ⟨T, hT, hT0⟩ := ((h1.eventually_lt_const (sub_pos.2 (Real.exp_lt_one_iff.2
    (neg_lt_zero.2 (half_pos hV))))).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨T, hT0, fun x hx t ht => ?_⟩
  have hs : 0 < π * T := mul_pos hπ hT0
  have hsinh := Real.sinh_pos_iff.2 hs
  have h2 : ∑ i, height (π * realCorner x i) (π * T) ≤
      4 * (π * (π * T)) - π * Real.log (4 * Real.sinh (π * T) ^ 2) := by
    refine (sum_le_sum fun i _ => height_le ⟨(mul_pos hπ (hx i)).le, ?_⟩ hs).trans_eq ?_
    · exact (single_le_sum (f := fun i => π * realCorner x i)
        (fun j _ => (mul_pos hπ (hx j)).le) (mem_univ i)).trans_eq (sum_pi_mul_realCorner x)
    · rw [sum_sub_distrib, ← sum_mul (f := fun i => π * realCorner x i), sum_pi_mul_realCorner]
      simp
  have h3 : 2 * (π * T) - V < Real.log (4 * Real.sinh (π * T) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h4 : 4 * Real.sinh (π * T) ^ 2 =
        Real.exp (2 * (π * T)) * (1 - Real.exp (-(2 * (π * T)))) ^ 2 := by
      rw [Real.sinh_eq, two_mul (π * T), neg_add, Real.exp_add, Real.exp_add, Real.exp_neg]
      have := Real.exp_pos (π * T)
      field_simp
      ring
    rw [h4, sub_eq_add_neg, Real.exp_add, show -V = -(V / 2) + -(V / 2) by ring, Real.exp_add,
      ← pow_two]
    have := Real.exp_pos (-(V / 2))
    gcongr
    linarith
  rw [ht, re_simplexPotential_vertical k l hx, ht, sub_lt_iff_lt_add, div_lt_iff₀ hπ]
  nlinarith

end KashaevVolumeConjecture.DoubleTwist

end
