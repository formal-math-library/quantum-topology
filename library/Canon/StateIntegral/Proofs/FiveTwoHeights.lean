import Canon.StateIntegral.Proofs.PrintedFiveTwo

/-!
# The printed sum for the knot 5₂ at heights near zero

For `M = N = 1` and heights `-1/8 ≤ h < 0` of the band the printed sum differs from the state
integral of the knot `5₂` in one term alone, that of the real solution `x` of `x ^ 2 = (1 - x) ^ 3`:
there the branch factor is `-i / √x`, and it is `1` at the two other solutions. So the printed sum, read with principal branches,
is not the integral at any of these heights.

## Main results

* `FurtherNotions.FiveTwo.value_ne_evaluation_one_one`: the printed sum is not the integral.
-/

noncomputable section

open Complex StateIntegral

namespace FurtherNotions.FiveTwo

variable {P Q : ℤ} {h ε : ℝ} {w z : ℂ}

/-- A solution of `z ^ 2 = (1 - z) ^ 3` off the real axis lies over the unit interval, farther from
the real axis than from the imaginary one. -/
theorem re_mem_Ioo_and_sq_lt (hz : z ^ 2 = (1 - z) ^ 3) (hz' : z.im ≠ 0) :
    0 < z.re ∧ z.re < 1 ∧ z.re ^ 2 < z.im ^ 2 := by
  have h1 := cubic_re hz hz'
  have him := congrArg im hz
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, sub_re, sub_im, one_re, one_im, zero_sub]
    at him
  have hy : z.im ^ 2 = 3 * z.re ^ 2 - 4 * z.re + 3 :=
    mul_left_cancel₀ hz' (by linear_combination -him)
  refine ⟨?_, ?_, by nlinarith [sq_nonneg (z.re - 1)]⟩
  · by_contra h0
    nlinarith [sq_nonneg z.re, mul_nonneg (sq_nonneg z.re) (neg_nonneg.2 (not_lt.1 h0))]
  · by_contra h0
    nlinarith [sq_nonneg z.re, mul_nonneg (sq_nonneg z.re) (sub_nonneg.2 (not_lt.1 h0))]

/-- The equation `x ^ 2 = (1 - x) ^ 3` has one real solution, and it lies between `0` and `1`. -/
theorem exists_real_root :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x ^ 2 = (1 - x) ^ 3 ∧ ∀ y : ℝ, y ^ 2 = (1 - y) ^ 3 → y = x := by
  obtain ⟨x, ⟨h0, h1⟩, hx⟩ := intermediate_value_Ioo (f := fun x : ℝ => x ^ 2 - (1 - x) ^ 3)
    (a := 0) (b := 1) (by norm_num) (by fun_prop) (show (0 : ℝ) ∈ _ by norm_num)
  refine ⟨x, h0, h1, sub_eq_zero.1 hx, fun y hy => ?_⟩
  have h2 : (y - x) * (y ^ 2 + y * x + x ^ 2 - 2 * (y + x) + 3) = 0 := by
    linear_combination hy - hx
  refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right ?_)
  nlinarith [sq_nonneg (y - x), sq_nonneg (y + x - 4 / 3)]

/-- The heights of the solutions whose value is off the real axis. -/
theorem im_mem_of_im_exp_ne_zero
    (hg : exp (2 * Real.pi * w) ^ 2 = (1 - exp (2 * Real.pi * w)) ^ 3)
    (hz : (exp (2 * Real.pi * w)).im ≠ 0) (h1 : -(1 / 8) ≤ w.im) (h2 : w.im < 1) :
    0 < w.im ∧ w.im < 1 / 4 ∨ 3 / 4 < w.im ∧ w.im < 1 := by
  obtain ⟨hre, -, hlt⟩ := re_mem_Ioo_and_sq_lt hg hz
  have e1 : (2 * (Real.pi : ℂ) * w).re = 2 * Real.pi * w.re := by simp
  have e2 : (2 * (Real.pi : ℂ) * w).im = 2 * Real.pi * w.im := by simp
  rw [exp_re, e1, e2] at hre hlt
  rw [exp_im, e1, e2, mul_pow, mul_pow] at hlt
  have hcos : 0 < Real.cos (2 * Real.pi * w.im) := (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hre
  have hcos2 : Real.cos (2 * (2 * Real.pi * w.im)) < 0 := by
    rw [Real.cos_two_mul]
    linarith [lt_of_mul_lt_mul_left hlt (sq_nonneg _),
      Real.sin_sq_add_cos_sq (2 * Real.pi * w.im)]
  have hpi := Real.pi_pos
  have h0 : 0 < w.im := by
    by_contra h0
    refine hcos2.not_ge (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_) <;> nlinarith
  by_contra hcon
  rw [not_or, not_and, not_and'] at hcon
  refine hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
  · nlinarith [not_lt.1 (hcon.1 h0)]
  · nlinarith [not_lt.1 (hcon.2 h2)]

/-- For `M = N = 1` the branch factor is `1` at the solutions of a height between `0` and `1` whose
value is off the real axis. -/
theorem branchFactor_one_one_eq_one
    (hg : exp (2 * Real.pi * w) ^ 2 = (1 - exp (2 * Real.pi * w)) ^ 3)
    (hz : (exp (2 * Real.pi * w)).im ≠ 0) (h1 : -(1 / 8) ≤ w.im) (h2 : w.im < 1) {m : ℤ}
    (hm : 2 * (2 * Real.pi * w - Real.pi * I) - 3 * log (1 - exp (2 * Real.pi * w)) =
      2 * Real.pi * I * m) :
    branchFactor 1 1 w = 1 := by
  have harg : |arg (1 - exp (2 * Real.pi * w))| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (.inl (by
      rw [sub_re, one_re, sub_pos]
      exact (re_mem_Ioo_and_sq_lt hg hz).2.1))
  have him : 2 * (2 * Real.pi * w.im - Real.pi) - 3 * arg (1 - exp (2 * Real.pi * w)) =
      2 * Real.pi * m := by
    simpa [log_im] using congrArg im hm
  have hpi := Real.pi_pos
  have hsin : (exp (2 * Real.pi * w)).im =
      Real.exp (2 * Real.pi * w.re) * Real.sin (2 * Real.pi * w.im) := by
    rw [exp_im]
    simp
  have hm0 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
    rcases im_mem_of_im_exp_ne_zero hg hz h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : arg (1 - exp (2 * Real.pi * w)) < 0 := by
        rw [arg_neg_iff, sub_im, one_im, zero_sub, neg_lt_zero, hsin]
        exact mul_pos (Real.exp_pos _)
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
      constructor <;> nlinarith [(abs_lt.1 harg).1]
    · have h5 : 0 ≤ arg (1 - exp (2 * Real.pi * w)) := by
        rw [arg_nonneg_iff, sub_im, one_im, zero_sub, neg_nonneg, hsin, ← Real.sin_sub_two_pi]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
      constructor <;> nlinarith [(abs_lt.1 harg).2]
  have hm1 : m = 0 := by
    have h3 : (-1 : ℤ) < m := by exact_mod_cast hm0.1
    have h4 : m < (1 : ℤ) := by exact_mod_cast hm0.2
    omega
  rw [branchFactor, show ratS 1 1 = 1 by simp [ratS], ofReal_one, mul_one, hm, hm1]
  simp

/-- At the real solution `x` the branch factor for `M = N = 1` has the modulus `1 / √x`, so it is
not `1`. -/
theorem branchFactor_one_one_ofReal_ne_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hx : x ^ 2 = (1 - x) ^ 3) :
    branchFactor 1 1 ((Real.log x / (2 * Real.pi) : ℝ) : ℂ) ≠ 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hX : 2 * (Real.pi : ℂ) * ((Real.log x / (2 * Real.pi) : ℝ) : ℂ) = Real.log x := by
    push_cast
    field_simp
  have hlog : 2 * ((Real.log x : ℂ) - Real.pi * I) - 3 * log (1 - (x : ℂ)) =
      -(2 * Real.pi * I) := by
    have h2 : 2 * Real.log x = 3 * Real.log (1 - x) := by
      simpa [Real.log_pow] using congrArg Real.log hx
    have h3 : 2 * (Real.log x : ℂ) = 3 * (Real.log (1 - x) : ℂ) := by exact_mod_cast h2
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_log (by linarith)]
    linear_combination h3
  have harg : -(2 * Real.pi * I) * (1 + 2 * (((1 : ℕ) : ℂ) + (1 : ℕ)) -
      2 * I * (1 : ℂ) * ((Real.log x / (2 * Real.pi) : ℝ) : ℂ)) / (4 * (1 : ℕ) * (1 : ℕ)) =
        ((-(Real.log x / 2) : ℝ) : ℂ) + ((-(5 * Real.pi / 2) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    linear_combination 4 * (Real.log x : ℂ) * I_sq
  intro h
  rw [branchFactor, show ratS 1 1 = 1 by simp [ratS], ofReal_one, mul_one, hX, ← ofReal_exp,
    Real.exp_log h0, hlog, harg] at h
  have h2 := congrArg norm h
  rw [norm_exp, norm_one, Real.exp_eq_one_iff, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero,
    add_zero, neg_eq_zero, div_eq_zero_iff, Real.log_eq_zero] at h2
  rcases h2 with (h2 | h2 | h2) | h2 <;> linarith

/-- **The printed sum, as we read it with principal branches, does not equal the state integral** for `M = N = 1` at any height `-1/8 ≤ h < 0`: the
term of the real solution differs in our reading, and no other. -/
theorem value_ne_evaluation_one_one (hPQ : P + Q = 1) (h1 : -(1 / 8) ≤ h) (h2 : h < 0)
    (hε : 0 < ε) (hε' : ε < 1) : value 2 3 1 ε ≠ evaluation 1 1 P Q (fun _ => 1) h := by
  classical
  have hs : ratS 1 1 = 1 := by simp [ratS]
  have hb : ratB 1 1 = 1 := by simp [ratB]
  have hPQ' : ((1 : ℕ) : ℤ) * P + (1 : ℕ) * Q = 1 := by simpa using hPQ
  obtain ⟨x, hx0, hx1, hx, hxu⟩ := exists_real_root
  set w₀ : ℂ := ((Real.log x / (2 * Real.pi) : ℝ) : ℂ) with hw₀
  have hX : exp (2 * Real.pi * w₀) = x := by
    rw [hw₀, show 2 * (Real.pi : ℂ) * ((Real.log x / (2 * Real.pi) : ℝ) : ℂ) = Real.log x by
      push_cast
      field_simp, ← ofReal_exp, Real.exp_log hx0]
  have hgx : gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w₀)) = 1 := by
    rw [hs, ofReal_one, mul_one, hX, gluingFunction_two_three_eq_one_iff]
    exact_mod_cast hx
  have hmem : w₀ ∈ saddles 2 3 (ratS 1 1) h :=
    ⟨hgx, by rw [hw₀, ofReal_im]; linarith, by rw [hw₀, ofReal_im]; linarith⟩
  -- near height zero the only solution with a real value is `w₀`
  have hreal {w : ℂ} (hw : exp (2 * Real.pi * w) ^ 2 = (1 - exp (2 * Real.pi * w)) ^ 3)
      (hl : -(1 / 8) ≤ w.im) (hr : w.im < 1) (hz : (exp (2 * Real.pi * w)).im = 0) : w = w₀ := by
    have hz' : exp (2 * Real.pi * w) = ((exp (2 * Real.pi * w)).re : ℝ) :=
      Complex.ext (by simp) (by simpa using hz)
    rw [hz'] at hw
    have hre : (exp (2 * Real.pi * w)).re = x := hxu _ (by exact_mod_cast hw)
    refine eq_of_exp_eq_of_abs_im_lt (s := 1) one_ne_zero ?_ ?_
    · rw [ofReal_one, mul_one, hX, hz', hre]
    · rw [hw₀, ofReal_im]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hgen : ∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w)) = 1 →
      ∀ k : ℤ, ratS 1 1 * w.im - h ≠ k := by
    intro w hw k hk
    have hw' : gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * (w + (-k : ℤ) * (I / ratS 1 1)))) =
        1 := by
      rwa [bandExp_add_int (ofReal_ne_zero.1 (by simp [hs]))]
    rw [hs, ofReal_one, mul_one, gluingFunction_two_three_eq_one_iff] at hw'
    have him : (w + (-k : ℤ) * (I / (1 : ℂ))).im = h := by
      rw [hs, one_mul] at hk
      simp
      linarith
    by_cases hz : (exp (2 * Real.pi * (w + (-k : ℤ) * (I / (1 : ℂ))))).im = 0
    · have := hreal hw' (by rw [him]; exact h1) (by rw [him]; linarith) hz
      rw [this, hw₀, ofReal_im] at him
      exact h2.ne him.symm
    · rcases im_mem_of_im_exp_ne_zero hw' hz (by rw [him]; exact h1) (by rw [him]; linarith) with
        h3 | h3 <;> linarith [h3.1]
  have hfin : (saddles 2 3 (ratS 1 1) h).Finite :=
    finite_saddles two_pos (by norm_num) (by simp [hs])
  obtain ⟨-, hterm, -⟩ := (value_two_three_eq_finsum_saddles 1 1 one_pos one_pos
    (Nat.coprime_one_right 1)).2 P Q hPQ' h (by norm_num; linarith) h2 hgen
  have hval := value_eq_evaluation one_pos one_pos (Nat.coprime_one_right 1) hPQ'
    (by norm_num; linarith) h2 hgen hε (by rw [hb]; norm_num; exact hε')
  rw [hb] at hval
  have hone (w : ℂ) (hw : w ∈ saddles 2 3 (ratS 1 1) h) (hne : w ≠ w₀) :
      branchFactor 1 1 w = 1 := by
    obtain ⟨⟨m, hm⟩, -⟩ := hterm w hw
    obtain ⟨hg, hl, hr⟩ := hw
    rw [hs, ofReal_one, mul_one, gluingFunction_two_three_eq_one_iff] at hg
    rw [hs, one_mul] at hl hr
    rw [show √(((1 : ℕ) : ℝ) * (1 : ℕ)) = 1 from hs, ofReal_one, mul_one] at hm
    exact branchFactor_one_one_eq_one hg
      (fun hz => hne (hreal hg (by linarith) (by linarith) hz)) (by linarith) (by linarith) hm
  rw [hval, evaluation, evaluation, Ne, mul_right_inj' (mul_ne_zero (exp_ne_zero _)
    (inv_ne_zero (by simp [hs]))), ← sub_eq_zero, ← finsum_mem_sub_distrib _ _ hfin,
    finsum_eq_single _ w₀ fun w hw => ?_, finsum_eq_if, if_pos hmem, ← sub_mul, mul_eq_zero, not_or]
  · exact ⟨sub_ne_zero.2 (branchFactor_one_one_ofReal_ne_one hx0 hx1 hx),
      printedTerm_one_one_ne_zero P Q hgx⟩
  · rw [finsum_eq_if]
    split_ifs with hmem
    · rw [hone w hmem hw, sub_self]
    · rfl

end FurtherNotions.FiveTwo

end
