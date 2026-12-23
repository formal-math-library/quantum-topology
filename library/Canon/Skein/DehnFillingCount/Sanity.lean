/-
Tests for the numbers d_K(p/q).
-/
import Canon.Skein.DehnFillingCount
import Canon.Skein.TorusKnotFilling.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Int

/-!
# Tests for `Skein.figureEightFillingCount` and `Skein.torusKnotFillingCount`

Values at named slopes, the symmetries under change of sign and mirror image, and closed forms.
-/

namespace Skein

/-- The filling `1/0` gives the 3-sphere, whose only character is the trivial one. -/
theorem figureEightFillingCount_one_zero : figureEightFillingCount 1 0 = 0 := by
  norm_num [figureEightFillingCount]

/-- The slope `1/1`, whose filling is a Brieskorn sphere `Σ(2,3,7)`: three irreducible
characters. -/
theorem figureEightFillingCount_one_one : figureEightFillingCount 1 1 = 3 := by
  norm_num [figureEightFillingCount]

/-- The slope `-1/1` has the same value, the knot being amphichiral. -/
theorem figureEightFillingCount_neg_one_one : figureEightFillingCount (-1) 1 = 3 := by
  norm_num [figureEightFillingCount]

/-- The slope `1/2`: `(9 + 7)/2 - 1 = 7`. -/
theorem figureEightFillingCount_one_two : figureEightFillingCount 1 2 = 7 := by
  norm_num [figureEightFillingCount]

/-- An even numerator has no correction: the slope `2/1` gives `4`. -/
theorem figureEightFillingCount_two_one : figureEightFillingCount 2 1 = 4 := by
  norm_num [figureEightFillingCount, show ¬ Odd (2 : ℤ) by decide]

/-- The slope `5/1`: `(9 + 1)/2 - 1 = 4`. -/
theorem figureEightFillingCount_five_one : figureEightFillingCount 5 1 = 4 := by
  norm_num [figureEightFillingCount, show Odd (5 : ℤ) from ⟨2, rfl⟩]

/-- The slope `6/1`, outside `[-4, 4]`: `(10 + 2)/2 = 6`. -/
theorem figureEightFillingCount_six_one : figureEightFillingCount 6 1 = 6 := by
  norm_num [figureEightFillingCount, show ¬ Odd (6 : ℤ) by decide]

/-- The closed form: the larger of `|p|` and `|4q|`, less the correction for odd `p`. -/
theorem figureEightFillingCount_eq_max (p q : ℤ) :
    figureEightFillingCount p q = max |(p : ℚ)| |4 * (q : ℚ)| - if Odd p then 1 else 0 := by
  unfold figureEightFillingCount
  congr 1
  rcases le_total |(p : ℚ)| |4 * (q : ℚ)| with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (4 * (q : ℚ)) with hq | hq
    · rw [abs_of_nonneg hq] at h ⊢
      obtain ⟨h1, h2⟩ := abs_le.1 h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos hq] at h ⊢
      obtain ⟨h1, h2⟩ := abs_le.1 h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h]
    rcases le_total 0 (p : ℚ) with hp | hp
    · rw [abs_of_nonneg hp] at h ⊢
      obtain ⟨h1, h2⟩ := abs_le.1 h
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonpos hp] at h ⊢
      obtain ⟨h1, h2⟩ := abs_le.1 h
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- A slope is a pair up to a common sign, and the number depends on the slope alone. -/
theorem figureEightFillingCount_neg_neg (p q : ℤ) :
    figureEightFillingCount (-p) (-q) = figureEightFillingCount p q := by
  simp [figureEightFillingCount_eq_max]

/-- The slopes `p/q` and `-p/q` have the same number, the knot being its own mirror image. -/
theorem figureEightFillingCount_neg (p q : ℤ) :
    figureEightFillingCount (-p) q = figureEightFillingCount p q := by
  simp [figureEightFillingCount_eq_max]

open Complex in
/-- The roots of `-1` of odd order `2m+1` in the open upper half plane are
`exp (iπ(2j+1)/(2m+1))`, `j < m`. -/
theorem ncard_upper_roots_neg_one (m : ℕ) :
    {ζ : ℂ | ζ ^ (2 * m + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im}.ncard = m := by
  have hk : (0 : ℝ) < 2 * m + 1 := by positivity
  let f : ℕ → ℂ := fun j => exp (((2 * j + 1) / (2 * m + 1) * Real.pi : ℝ) * I)
  have hθ : ∀ j < m, 0 < (2 * (j : ℝ) + 1) / (2 * m + 1) * Real.pi ∧
      (2 * (j : ℝ) + 1) / (2 * m + 1) * Real.pi < Real.pi := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    have : (2 * (j : ℝ) + 1) / (2 * m + 1) < 1 := by rw [div_lt_one hk]; linarith
    nlinarith [Real.pi_pos]
  have himf : ∀ j < m, 0 < (f j).im := fun j hj => by
    show 0 < (exp ((((2 * j + 1) / (2 * m + 1) * Real.pi : ℝ) : ℂ) * I)).im
    rw [exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (hθ j hj).1 (hθ j hj).2
  have hinj : Set.InjOn f (Set.Iio m) := by
    intro i hi j hj h
    have h1 := congrArg Complex.re h
    simp only [f, exp_ofReal_mul_I_re] at h1
    have h2 := Real.injOn_cos ⟨(hθ i hi).1.le, (hθ i hi).2.le⟩ ⟨(hθ j hj).1.le, (hθ j hj).2.le⟩ h1
    have h3 : (i : ℝ) = j := by
      field_simp at h2
      linarith
    exact_mod_cast h3
  have himage : {ζ : ℂ | ζ ^ (2 * m + 1) = -1 ∧ ζ ≠ -1 ∧ 0 < ζ.im} = f '' Set.Iio m := by
    ext ζ
    constructor
    · rintro ⟨hpow, -, him⟩
      have hn : ‖ζ‖ = 1 := by
        have h1 : ‖ζ‖ ^ (2 * m + 1) = 1 := by rw [← norm_pow, hpow, norm_neg, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).1 h1
      have hζ : exp ((arg ζ : ℝ) * I) = ζ := by
        have := norm_mul_exp_arg_mul_I ζ
        rwa [hn, ofReal_one, one_mul] at this
      have harg : 0 < arg ζ ∧ arg ζ < Real.pi :=
        ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => by
            have := (arg_eq_zero_iff.1 h.symm).2; linarith,
          lt_of_le_of_ne (arg_le_pi ζ) fun h => by
            have := (arg_eq_pi_iff.1 h).2; linarith⟩
      have he : exp (((2 * m + 1 : ℕ) : ℂ) * ((arg ζ : ℝ) * I)) = exp (Real.pi * I) := by
        rw [exp_nat_mul, hζ, hpow, exp_pi_mul_I]
      obtain ⟨r, hr⟩ := exp_eq_exp_iff_exists_int.1 he
      have h2 : (2 * m + 1 : ℝ) * arg ζ = Real.pi + r * (2 * Real.pi) := by
        have := congrArg Complex.im hr
        simpa using this
      have hr0 : 0 ≤ r := by
        by_contra hneg
        have : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
        nlinarith [harg.1, Real.pi_pos]
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      have hjm : j < m := by
        by_contra hge
        have : (m : ℝ) ≤ j := by exact_mod_cast not_lt.1 hge
        push_cast at h2
        nlinarith [harg.2, Real.pi_pos]
      refine ⟨j, hjm, ?_⟩
      have h3 : (2 * (j : ℝ) + 1) / (2 * m + 1) * Real.pi = arg ζ := by
        push_cast at h2
        field_simp
        linarith
      show exp ((((2 * j + 1) / (2 * m + 1) * Real.pi : ℝ) : ℂ) * I) = ζ
      rw [h3, hζ]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, fun h => ?_, himf j hj⟩
      · show exp ((((2 * j + 1) / (2 * m + 1) * Real.pi : ℝ) : ℂ) * I) ^ (2 * m + 1) = -1
        rw [← exp_nat_mul, ← exp_pi_mul_I]
        refine exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
        have hm : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * m + 1 : ℕ) ≠ 0)
        push_cast
        field_simp
        ring
      · have := himf j hj
        rw [h] at this
        simp at this
  rw [himage, Set.InjOn.ncard_image hinj, Set.ncard_eq_toFinset_card']
  simp

/-- For `n ≥ 0` the number is `τ · n`, the printed formula. -/
theorem torusKnotFillingCount_of_nonneg (n p q : ℤ) (hn : 0 ≤ n) :
    torusKnotFillingCount n p q = torusKnotFillingTau n p q * n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h : (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [torusKnotFillingCount, h]
  simp only [zpow_natCast]
  rw [ncard_upper_roots_neg_one]
  norm_cast

/-- For `n < 0` the roots are those of index `-1 - n`, so the factor is `-1 - n`. -/
theorem torusKnotFillingCount_of_neg (n p q : ℤ) (hn : n < 0) :
    torusKnotFillingCount n p q = torusKnotFillingTau n p q * (-1 - n : ℤ) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - n by omega)
  have h : 2 * n + 1 = -(((2 * m + 1 : ℕ)) : ℤ) := by push_cast; omega
  rw [torusKnotFillingCount, h]
  simp only [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, inv_neg, inv_one]
  rw [ncard_upper_roots_neg_one, hm]
  norm_cast

/-- In all cases the factor is `(|2n+1| - 1)/2`. -/
theorem torusKnotFillingCount_eq (n p q : ℤ) :
    torusKnotFillingCount n p q = torusKnotFillingTau n p q * ((|2 * (n : ℚ) + 1| - 1) / 2) := by
  rcases le_or_gt 0 n with hn | hn
  · have h : (0 : ℚ) ≤ n := by exact_mod_cast hn
    rw [torusKnotFillingCount_of_nonneg n p q hn, abs_of_nonneg (by linarith)]
    ring
  · have h : (n : ℚ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    rw [torusKnotFillingCount_of_neg n p q hn, abs_of_nonpos (by linarith)]
    push_cast
    ring

/-- For `p = 1` and `n, q > 0` the filling is the Brieskorn sphere `Σ(2, 2n+1, 2(2n+1)q - 1)`, and
the number is Boden–Curtis' count `(a-1)(b-1)(c-1)/4` of its irreducible characters. -/
theorem torusKnotFillingCount_brieskorn (n q : ℤ) (hn : 0 < n) (hq : 0 < q) :
    torusKnotFillingCount n 1 q =
      ((2 - 1) * ((2 * n + 1) - 1) * ((2 * (2 * n + 1) * q - 1) - 1) : ℚ) / 4 := by
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℚ) ≤ q := by exact_mod_cast hq
  rw [torusKnotFillingCount_of_nonneg n 1 q hn.le, torusKnotFillingTau, if_pos odd_one,
    abs_of_nonpos (by push_cast; nlinarith)]
  push_cast
  ring

/-- The trefoil at slope `1/1`, whose filling is the Poincaré sphere: two irreducible
characters. -/
theorem torusKnotFillingCount_one_one_one : torusKnotFillingCount 1 1 1 = 2 := by
  norm_num [torusKnotFillingCount_eq, torusKnotFillingTau]

/-- `T(2,5)` at slope `1/1`: `τ = 4`, so `d = 8`. -/
theorem torusKnotFillingCount_two_one_one : torusKnotFillingCount 2 1 1 = 8 := by
  norm_num [torusKnotFillingCount_eq, torusKnotFillingTau]

/-- The left-handed trefoil `n = -2` at slope `-1/1` is the mirror image of the case `1/1`. -/
theorem torusKnotFillingCount_neg_two : torusKnotFillingCount (-2) (-1) 1 = 2 := by
  norm_num [torusKnotFillingCount_eq, torusKnotFillingTau]

/-- Both unknots `T(2,±1)` give lens spaces, with no irreducible character. -/
theorem torusKnotFillingCount_unknot (p q : ℤ) :
    torusKnotFillingCount 0 p q = 0 ∧ torusKnotFillingCount (-1) p q = 0 := by
  norm_num [torusKnotFillingCount_eq]

/-- Mirror image: `T(2,-(2n+1))` at slope `-p/q` has the number of `T(2,2n+1)` at `p/q`. -/
theorem torusKnotFillingCount_mirror (n p q : ℤ) :
    torusKnotFillingCount (-1 - n) (-p) q = torusKnotFillingCount n p q := by
  have e1 : ((-p : ℤ) : ℚ) / 2 - (2 * ((-1 - n : ℤ) : ℚ) + 1) * q =
      -((p : ℚ) / 2 - (2 * n + 1) * q) := by
    push_cast
    ring
  have e2 : 2 * ((-1 - n : ℤ) : ℚ) + 1 = -(2 * (n : ℚ) + 1) := by
    push_cast
    ring
  simp only [torusKnotFillingCount_eq, torusKnotFillingTau, e1, abs_neg, odd_neg]
  rw [e2, abs_neg]

end Skein
