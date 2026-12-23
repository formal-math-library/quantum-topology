import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Fans of rays in the plane

A fan is given by logarithms of its rays in increasing order of angle, periodic up to a full turn,
with gaps less than a half turn.  Fans with the same cyclic order form a convex set.  A point of
the plane is in one way only a non-negative combination of two neighbouring rays, and a covering
of the plane by sectors without overlap is a fan.

## Main results

* `Manifold3.IsFanLog.convexCombination`
* `Manifold3.IsFanLog.eq_of_combination`
* `Manifold3.IsFanLog.exists_turn_sign`
* `Manifold3.exists_fan`
* `Manifold3.exists_shift_of_step`
-/

noncomputable section

open Set Complex
open scoped Real ComplexConjugate

namespace Manifold3

/-- The logarithms of the rays of a fan of `n` sectors, each smaller than a half plane. -/
structure IsFanLog (n : ℕ) (L : ℤ → ℂ) : Prop where
  /-- Going once round adds a full turn. -/
  add_period : ∀ k, L (k + n) = L k + 2 * π * I
  /-- Each sector is less than a half plane. -/
  gap_mem : ∀ k, (L (k + 1) - L k).im ∈ Ioo 0 π

theorem apply_add_mul {n : ℕ} {L : ℤ → ℂ} (h : ∀ k, L (k + n) = L k + 2 * π * I) (k m : ℤ) :
    L (k + m * n) = L k + m * (2 * π * I) := by
  induction m with
  | zero => simp
  | succ m ih => rw [add_one_mul, ← add_assoc, h, ih]; push_cast; ring
  | pred m ih =>
    have h' := h (k + (-(m : ℤ) - 1) * n)
    rw [show k + (-(m : ℤ) - 1) * n + n = k + -(m : ℤ) * n by ring, ih] at h'
    push_cast at h' ⊢
    linear_combination -h'

namespace IsFanLog

variable {n : ℕ} {L L' : ℤ → ℂ}

theorem strictMono (hL : IsFanLog n L) : StrictMono fun k => (L k).im :=
  strictMono_int_of_lt_succ fun k => by simpa using (hL.gap_mem k).1

theorem add_mul_period (hL : IsFanLog n L) (k m : ℤ) :
    L (k + m * n) = L k + m * (2 * π * I) :=
  apply_add_mul hL.add_period k m

theorem exp_eq_of_dvd (hL : IsFanLog n L) {k l : ℤ} (h : (n : ℤ) ∣ k - l) :
    exp (L k) = exp (L l) := by
  obtain ⟨m, hm⟩ := h
  rw [show k = l + m * n by linarith, hL.add_mul_period, exp_add, exp_int_mul_two_pi_mul_I,
    mul_one]

theorem three_le (hL : IsFanLog n L) : 3 ≤ n := by
  by_contra! h
  have h0 := congrArg Complex.im (hL.add_period 0)
  simp at h0
  have h1 := hL.gap_mem 0
  have h2 := hL.gap_mem 1
  simp only [Complex.sub_im, mem_Ioo] at h1 h2
  norm_num at h1 h2
  interval_cases n <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 <;>
    linarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]

/-- Convex combinations of fans are fans. -/
theorem convexCombination (hL : IsFanLog n L) (hL' : IsFanLog n L') {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : IsFanLog n fun k => (1 - c) • L k + c • L' k := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [hL.add_period, hL'.add_period, Complex.real_smul]
    push_cast
    ring
  · have h := (convex_Ioo (0 : ℝ) π) (hL.gap_mem k) (hL'.gap_mem k) (sub_nonneg.2 hc.2) hc.1
      (sub_add_cancel 1 c)
    convert h using 1
    simp only [Complex.sub_im, Complex.add_im, Complex.smul_im, smul_eq_mul]
    ring

theorem shift (hL : IsFanLog n L) (c : ℤ) : IsFanLog n fun k => L (k + c) :=
  ⟨fun k => by rw [← hL.add_period, add_right_comm], fun k => by
    simpa only [add_right_comm k 1 c] using hL.gap_mem (k + c)⟩

theorem add_const (hL : IsFanLog n L) (z : ℂ) : IsFanLog n fun k => L k + z :=
  ⟨fun k => by rw [hL.add_period]; ring, fun k => by
    simpa using hL.gap_mem k⟩

theorem reflect (hL : IsFanLog n L) (c : ℤ) : IsFanLog n fun k => conj (L (c - k)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h := congrArg conj (hL.add_period (c - (k + n)))
    rw [show c - (k + n) + n = c - k by ring] at h
    simp only [map_add, map_mul, map_ofNat, conj_ofReal, conj_I] at h
    linear_combination -h
  · have h := hL.gap_mem (c - (k + 1))
    rw [show c - (k + 1) + 1 = c - k by ring] at h
    simp only [Complex.sub_im, mem_Ioo, conj_im] at h ⊢
    constructor <;> linarith [h.1, h.2]

end IsFanLog

/-- Two directions less than a half turn apart are linearly independent. -/
theorem eq_zero_of_combination {u v : ℂ} (h : (v - u).im ∈ Ioo 0 π) {a b : ℝ}
    (he : (a : ℂ) * exp u + b * exp v = 0) : a = 0 ∧ b = 0 := by
  have h2 : ((a : ℂ) + b * exp (v - u)) * exp u = 0 := by
    rw [exp_sub]
    field_simp
    exact he
  have h3 := (mul_eq_zero.1 h2).resolve_right (exp_ne_zero u)
  have him := congrArg Complex.im h3
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, exp_im,
    Complex.zero_im] at him
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hb : b = 0 := by
    rcases mul_eq_zero.1 him with hb | hb
    · exact hb
    · exact absurd hb (mul_pos (Real.exp_pos _) hsin).ne'
  subst hb
  simpa using h3

/-- A non-negative combination of two directions less than a half turn apart has an angle between
theirs. -/
theorem exists_angle_mem {u v : ℂ} (h : (v - u).im ∈ Ioo 0 π) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : (a : ℂ) * exp u + b * exp v ≠ 0) :
    ∃ φ ∈ Icc u.im v.im,
      (a : ℂ) * exp u + b * exp v = ‖(a : ℂ) * exp u + b * exp v‖ * exp (φ * I) := by
  set γ := (v - u).im with hγ
  set z := (a : ℂ) * exp u + b * exp v with hz
  set z' := z * exp (-(u.im * I)) with hz'
  have hnorm : ‖z'‖ = ‖z‖ := by
    rw [hz', norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have hz0 : z' ≠ 0 := mul_ne_zero h0 (exp_ne_zero _)
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hcomp : z' = (a * Real.exp u.re : ℝ) + (b * Real.exp v.re : ℝ) * exp (γ * I) := by
    have hu : exp u = Real.exp u.re * exp (u.im * I) := by
      rw [ofReal_exp, ← exp_add, re_add_im]
    have hv : exp v = Real.exp v.re * exp (u.im * I) * exp (γ * I) := by
      rw [ofReal_exp, mul_assoc, ← exp_add, ← exp_add]
      congr 1
      rw [hγ, sub_im]
      push_cast
      linear_combination -(re_add_im v)
    rw [hz', hz, hu, hv]
    push_cast
    rw [exp_neg]
    field_simp
  have him : 0 ≤ z'.im := by
    rw [hcomp]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_im, zero_mul, add_zero,
      zero_add]
    positivity
  have harg0 : 0 ≤ z'.arg := arg_nonneg_iff.2 him
  refine ⟨u.im + z'.arg, ⟨le_add_of_nonneg_right harg0, ?_⟩, ?_⟩
  · by_contra! hlt
    have hpos : 0 < Real.sin (z'.arg - γ) := Real.sin_pos_of_pos_of_lt_pi
      (by rw [hγ, sub_im]; linarith) (by linarith [arg_le_pi z', h.1])
    have h1 : (z' * exp (-(γ * I))).im = ‖z'‖ * Real.sin (z'.arg - γ) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I z', mul_assoc, ← exp_add]
      rw [show (z'.arg : ℂ) * I + -(γ * I) = ((z'.arg - γ : ℝ) : ℂ) * I by push_cast; ring,
        im_ofReal_mul, exp_ofReal_mul_I_im]
    have h2 : (z' * exp (-(γ * I))).im = -(a * Real.exp u.re * Real.sin γ) := by
      rw [hcomp, add_mul, mul_assoc ((b * Real.exp v.re : ℝ) : ℂ), ← exp_add, add_neg_cancel,
        exp_zero, mul_one, add_im, im_ofReal_mul, ofReal_im, add_zero, ← neg_mul, ← ofReal_neg,
        exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have : 0 < ‖z'‖ * Real.sin (z'.arg - γ) := mul_pos (norm_pos_iff.2 hz0) hpos
    have : 0 ≤ a * Real.exp u.re * Real.sin γ := by positivity
    linarith
  · rw [← hnorm, ofReal_add, add_mul, exp_add, mul_left_comm, norm_mul_exp_arg_mul_I, hz',
      mul_comm, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- In a fan a point is in one way only a non-negative combination of neighbouring rays. -/
theorem IsFanLog.eq_of_combination {n : ℕ} {L : ℤ → ℂ} (hL : IsFanLog n L) {k l : ℤ}
    {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (he : (a : ℂ) * exp (L k) + b * exp (L (k + 1)) =
      a' * exp (L l) + b' * exp (L (l + 1)))
    {X : Type*} [AddCommGroup X] [Module ℝ X] {F : ℤ → X}
    (hF : ∀ j m : ℤ, F (j + m * n) = F j) :
    a • F k + b • F (k + 1) = a' • F l + b' • F (l + 1) := by
  rcases eq_or_ne ((a : ℂ) * exp (L k) + b * exp (L (k + 1))) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_combination (hL.gap_mem k) h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_combination (hL.gap_mem l) (he.symm.trans h0)
    simp
  obtain ⟨φ, hφ, hzφ⟩ := exists_angle_mem (hL.gap_mem k) ha hb h0
  obtain ⟨φ', hφ', hzφ'⟩ := exists_angle_mem (hL.gap_mem l) ha' hb' (he ▸ h0)
  rw [← he] at hzφ'
  have hexp := mul_left_cancel₀ (by simpa using h0) (hzφ.symm.trans hzφ')
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have hm' : φ = φ' + m * (2 * π) := by
    have := congrArg Complex.im hm
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
      intCast_re, intCast_im, zero_mul] at this
    simpa using this
  -- read the second combination a whole number of turns later
  set l' := l + m * n with hl'
  have hexpl : exp (L l') = exp (L l) := hL.exp_eq_of_dvd ⟨m, by rw [hl']; ring⟩
  have hexpl1 : exp (L (l' + 1)) = exp (L (l + 1)) := hL.exp_eq_of_dvd ⟨m, by rw [hl']; ring⟩
  have hFl : F l' = F l := hF l m
  have hFl1 : F (l' + 1) = F (l + 1) := by rw [hl', add_right_comm, hF]
  rw [← hexpl, ← hexpl1] at he
  rw [← hFl, ← hFl1]
  have hfromTo : φ ∈ Icc (L l').im (L (l' + 1)).im := by
    rw [hl', add_right_comm, hL.add_mul_period, hL.add_mul_period]
    simp only [add_im, mul_im, intCast_re, intCast_im, I_im, mul_one, ofReal_re, re_ofNat,
      im_ofNat, zero_mul, add_zero, mul_re, ofReal_im, mul_zero, sub_zero, I_re, sub_self]
    rw [hm']
    exact ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩
  have h1 : k ≤ l' + 1 := hL.strictMono.le_iff_le.1 (hφ.1.trans hfromTo.2)
  have h2 : l' ≤ k + 1 := hL.strictMono.le_iff_le.1 (hfromTo.1.trans hφ.2)
  clear_value l'
  obtain rfl | rfl | rfl : l' = k ∨ l' = k + 1 ∨ k = l' + 1 := by omega
  · have h : ((a - a' : ℝ) : ℂ) * exp (L l') + (b - b' : ℝ) * exp (L (l' + 1)) = 0 := by
      push_cast
      linear_combination he
    obtain ⟨h3, h4⟩ := eq_zero_of_combination (hL.gap_mem l') h
    rw [sub_eq_zero.1 h3, sub_eq_zero.1 h4]
  · obtain ⟨h3, h4⟩ : a = 0 ∧ b' = 0 := shared_ray hL ha hb' he
    subst h3 h4
    have : b = a' := by simpa [exp_ne_zero] using he
    simp [this]
  · obtain ⟨h3, h4⟩ : a' = 0 ∧ b = 0 := shared_ray hL ha' hb he.symm
    subst h3 h4
    have : a = b' := by simpa [exp_ne_zero] using he
    simp [this]
where
  shared_ray {n : ℕ} {L : ℤ → ℂ} (hL : IsFanLog n L) {k : ℤ} {a b a' b' : ℝ} (ha : 0 ≤ a)
      (hb' : 0 ≤ b')
      (he : (a : ℂ) * exp (L k) + b * exp (L (k + 1)) =
        a' * exp (L (k + 1)) + b' * exp (L (k + 1 + 1))) : a = 0 ∧ b' = 0 := by
    have h : (a : ℂ) * exp (L k - L (k + 1)) + b =
        a' + b' * exp (L (k + 1 + 1) - L (k + 1)) := by
      rw [exp_sub, exp_sub]
      field_simp
      linear_combination he
    have him := congrArg Complex.im h
    simp only [add_im, im_ofReal_mul, ofReal_im, add_zero, zero_add, exp_im] at him
    have h1 : 0 < Real.exp (L k - L (k + 1)).re * Real.sin ((L (k + 1) - L k).im) :=
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (hL.gap_mem k).1 (hL.gap_mem k).2)
    have h2 : 0 < Real.exp (L (k + 1 + 1) - L (k + 1)).re *
        Real.sin ((L (k + 1 + 1) - L (k + 1)).im) :=
      mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi (hL.gap_mem (k + 1)).1 (hL.gap_mem (k + 1)).2)
    rw [show (L k - L (k + 1)).im = -(L (k + 1) - L k).im by simp, Real.sin_neg] at him
    constructor <;>
      nlinarith [mul_nonneg ha h1.le, mul_nonneg hb' h2.le]

section Cells

/-- Two angles lie in one cell when no multiple of a half turn separates them. -/
def SameCell (x y : ℝ) : Prop :=
  ∀ j : ℤ, SignType.sign (x - j * π) = SignType.sign (y - j * π)

theorem sign_sin_of_mem_Ioo {u : ℝ} (h : u ∈ Ioo (-π) π) :
    SignType.sign (Real.sin u) = SignType.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [sign_neg hu, sign_neg (Real.sin_neg_of_neg_of_neg_pi_lt hu h.1)]
  · simp
  · rw [sign_pos hu, sign_pos (Real.sin_pos_of_pos_of_lt_pi hu h.2)]

theorem sign_sin_eq_of_mem_Ioo {x : ℝ} {j : ℤ} (h : x - j * π ∈ Ioo (-π) π) :
    SignType.sign (Real.sin x) = SignType.sign ((-1 : ℝ) ^ j) * SignType.sign (x - j * π) := by
  rw [← sign_sin_of_mem_Ioo h, ← sign_mul, ← Real.sin_add_int_mul_pi, sub_add_cancel]

theorem SameCell.sign_sin_eq {x y : ℝ} (h : SameCell x y) :
    SignType.sign (Real.sin x) = SignType.sign (Real.sin y) := by
  set j := ⌊x / π⌋
  have h1 : (j : ℝ) * π ≤ x := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)
  have h2 : x < (j + 1) * π := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)
  have h3 : (j : ℝ) * π ≤ y := not_lt.1 fun hlt =>
    h1.not_gt (sub_neg.1 (sign_eq_neg_one_iff.1 ((h j).trans (sign_neg (sub_neg.2 hlt)))))
  have h4 : y < (j + 1) * π := by
    have := h (j + 1)
    push_cast at this
    rw [sign_neg (sub_neg.2 h2)] at this
    exact sub_neg.1 (sign_eq_neg_one_iff.1 this.symm)
  rw [sign_sin_eq_of_mem_Ioo (j := j) ⟨by linarith [Real.pi_pos], by linarith⟩,
    sign_sin_eq_of_mem_Ioo (j := j) ⟨by linarith [Real.pi_pos], by linarith⟩, h j]

/-- An angle between two of one cell is in it. -/
theorem SameCell.convexCombination {x y c : ℝ} (h : SameCell x y) (hc : c ∈ Icc (0 : ℝ) 1) :
    SameCell ((1 - c) * x + c * y) x := fun j => by
  have e : (1 - c) * x + c * y - j * π = (1 - c) * (x - j * π) + c * (y - j * π) := by ring
  rw [e]
  have hj := h j
  rcases lt_trichotomy (x - j * π) 0 with hu | hu | hu
  · rw [sign_neg hu] at hj ⊢
    have hv := sign_eq_neg_one_iff.1 hj.symm
    exact sign_neg (by
      rcases hc.1.eq_or_lt with rfl | hpos
      · linarith
      · nlinarith [hc.2])
  · rw [hu, sign_zero] at hj ⊢
    rw [sign_eq_zero_iff.1 hj.symm]
    simp
  · rw [sign_pos hu] at hj ⊢
    have hv := sign_eq_one_iff.1 hj.symm
    exact sign_pos (by
      rcases hc.1.eq_or_lt with rfl | hpos
      · linarith
      · nlinarith [hc.2])

theorem SameCell.neg {x y : ℝ} (h : SameCell x y) : SameCell (-x) (-y) := fun j => by
  have hj := h (-j)
  push_cast at hj
  rw [show -x - j * π = -(x - -(j : ℝ) * π) by ring,
    show -y - j * π = -(y - -(j : ℝ) * π) by ring, Left.sign_neg, Left.sign_neg, hj]

/-- Two angles in one cell moved on by less than a half turn, with sines of equal sign, stay in
one cell. -/
theorem SameCell.of_lt {x y x' y' : ℝ} (h : SameCell x y) (hx : x' - x ∈ Ioo 0 π)
    (hy : y' - y ∈ Ioo 0 π) (hsin : SignType.sign (Real.sin x') = SignType.sign (Real.sin y')) :
    SameCell x' y' := fun j => by
  rcases lt_trichotomy ((j : ℝ) * π) (⌊x / π⌋ * π + π) with hj | hj | hj
  · -- the multiple is not beyond the cell of the first pair
    have hj' : j ≤ ⌊x / π⌋ := by
      by_contra! hlt
      have : ((⌊x / π⌋ : ℤ) : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    have hxj : (j : ℝ) * π ≤ x :=
      (le_div_iff₀ Real.pi_pos).1 ((Int.cast_le.2 hj').trans (Int.floor_le _))
    have hyj : (j : ℝ) * π ≤ y := not_lt.1 fun hlt =>
      hxj.not_gt (sub_neg.1 (sign_eq_neg_one_iff.1 ((h j).trans (sign_neg (sub_neg.2 hlt)))))
    rw [sign_pos (by linarith [hx.1]), sign_pos (by linarith [hy.1])]
  · have h1 : x - j * π < 0 := by
      have := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one (x / π))
      linarith
    have h2 : y - j * π < 0 := sign_eq_neg_one_iff.1 ((h j).symm.trans (sign_neg h1))
    have h3 : -π ≤ x - j * π := by
      have := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le (x / π))
      linarith
    have h4 : -π ≤ y - j * π := by
      have h5 := h (j - 1)
      push_cast at h5
      by_contra! hlt
      have h6 : x - (j - 1) * π < 0 := sign_eq_neg_one_iff.1 (h5.trans (sign_neg (by linarith)))
      linarith
    rw [sign_sin_eq_of_mem_Ioo (j := j) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      sign_sin_eq_of_mem_Ioo (j := j) ⟨by linarith [hy.1], by linarith [hy.2]⟩] at hsin
    refine mul_left_cancel₀ ?_ hsin
    simp [zpow_ne_zero]
  · have hj' : (⌊x / π⌋ : ℤ) + 2 ≤ j := by
      have : ((⌊x / π⌋ : ℤ) : ℝ) + 1 < j := by nlinarith [Real.pi_pos]
      have : ⌊x / π⌋ + 1 < j := by exact_mod_cast this
      omega
    have hjr : ((⌊x / π⌋ : ℤ) : ℝ) + 2 ≤ j := by exact_mod_cast hj'
    have h1 : x < (j - 1) * π := by
      have := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one (x / π))
      nlinarith [Real.pi_pos]
    have h2 : y < (j - 1) * π := by
      have h5 := h (j - 1)
      push_cast at h5
      rw [sign_neg (sub_neg.2 h1)] at h5
      exact sub_neg.1 (sign_eq_neg_one_iff.1 h5.symm)
    rw [sign_neg (by linarith [hx.2]), sign_neg (by linarith [hy.2])]

theorem sign_exp_im (z : ℂ) : SignType.sign (exp z).im = SignType.sign (Real.sin z.im) := by
  rw [exp_im, sign_mul, sign_pos (Real.exp_pos _), one_mul]

/-- Of two fans with rays alike on the sides of the real axis one can be turned by whole turns so
that all fans between keep the sides. -/
theorem IsFanLog.exists_turn_sign {n : ℕ} {L L' : ℤ → ℂ} (hL : IsFanLog n L) (hL' : IsFanLog n L')
    {σ : ℤ → SignType} (hσ : ∀ k, SignType.sign (exp (L k)).im = σ k)
    (hσ' : ∀ k, SignType.sign (exp (L' k)).im = σ k) :
    ∃ m : ℤ, ∀ k, ∀ c ∈ Icc (0 : ℝ) 1,
      SignType.sign (exp ((1 - c) • L k + c • (L' k + m * (2 * π * I)))).im = σ k := by
  -- a ray off the axis
  obtain ⟨k₀, hk₀⟩ : ∃ k, σ k ≠ 0 := by
    by_contra! hall
    have h0 := hall 0
    have h1 := hall 1
    rw [← hσ, sign_exp_im, sign_eq_zero_iff, Real.sin_eq_zero_iff] at h0 h1
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h1
    have hgap := hL.gap_mem 0
    simp only [zero_add, sub_im, ← ha, ← hb, mem_Ioo] at hgap
    have hab : a < b := by
      by_contra! hle
      have : (b : ℝ) ≤ a := by exact_mod_cast hle
      nlinarith [Real.pi_pos, hgap.1]
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    nlinarith [Real.pi_pos, hgap.2]
  set x : ℤ → ℝ := fun k => (L k).im
  set m : ℤ := ⌊(x k₀ - (L' k₀).im + π) / (2 * π)⌋ with hm
  set y : ℤ → ℝ := fun k => (L' k).im + m * (2 * π)
  have hyim : ∀ k, (L' k + m * (2 * π * I)).im = y k := fun k => by simp [y]
  have hsin : ∀ k, SignType.sign (Real.sin (x k)) = σ k ∧
      SignType.sign (Real.sin (y k)) = σ k := fun k =>
    ⟨(sign_exp_im _).symm.trans (hσ k), by
      rw [Real.sin_add_int_mul_two_pi, ← sign_exp_im, hσ']⟩
  -- the two angles are less than a half turn apart there
  have hclose : x k₀ - y k₀ ∈ Ioo (-π) π := by
    have hp : (0 : ℝ) < 2 * π := by linarith [Real.pi_pos]
    have h1 := (le_div_iff₀ hp).1 (Int.floor_le ((x k₀ - (L' k₀).im + π) / (2 * π)))
    have h2 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one ((x k₀ - (L' k₀).im + π) / (2 * π)))
    rw [← hm] at h1 h2
    simp only [y]
    refine ⟨lt_of_le_of_ne (by linarith) fun he => hk₀ ?_, by linarith⟩
    have h3 : SignType.sign (Real.sin (y k₀)) = -SignType.sign (Real.sin (x k₀)) := by
      rw [show y k₀ = x k₀ + π by simp only [y]; linarith, Real.sin_add_pi, Left.sign_neg]
    rw [(hsin k₀).1, (hsin k₀).2] at h3
    revert h3
    cases σ k₀ <;> simp
  obtain ⟨hc1, hc2⟩ := hclose
  have hbase : SameCell (x k₀) (y k₀) := by
    set b := (max (x k₀) (y k₀) - π + min (x k₀) (y k₀)) / 2
    have hb1 : b < x k₀ ∧ b < y k₀ ∧ x k₀ < b + π ∧ y k₀ < b + π := by
      rcases le_total (x k₀) (y k₀) with h | h <;>
        simp only [b, max_eq_left, max_eq_right, min_eq_left, min_eq_right, h] <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    exact (show SameCell b b from fun j => rfl).of_lt
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ((hsin k₀).1.trans (hsin k₀).2.symm)
  have hgap : ∀ k, x (k + 1) - x k ∈ Ioo 0 π ∧ y (k + 1) - y k ∈ Ioo 0 π := fun k =>
    ⟨by simpa [x] using hL.gap_mem k, by simpa [y] using hL'.gap_mem k⟩
  have hcell : ∀ k, SameCell (x k) (y k) := by
    intro k
    induction k using Int.inductionOn' (b := k₀) with
    | zero => exact hbase
    | succ k _ ih =>
      exact ih.of_lt (hgap k).1 (hgap k).2 ((hsin _).1.trans (hsin _).2.symm)
    | pred k _ ih =>
      have hg := hgap (k - 1)
      rw [sub_add_cancel] at hg
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg
      have := (ih.neg.of_lt (x' := -x (k - 1)) (y' := -y (k - 1))
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by
          rw [Real.sin_neg, Real.sin_neg, Left.sign_neg, Left.sign_neg, (hsin _).1,
            (hsin _).2])).neg
      simpa only [neg_neg] using this
  refine ⟨m, fun k c hc => ?_⟩
  rw [sign_exp_im, add_im, smul_im, smul_im, hyim, smul_eq_mul, smul_eq_mul,
    ((hcell k).convexCombination hc).sign_sin_eq, (hsin k).1]

end Cells

section Enumeration

variable {V : Type*}

/-- A covering of the plane by sectors without overlap, each less than a half plane, is a fan. -/
theorem exists_fan {N : Finset V} {q : V → ℂ} {Adj : V → V → Prop}
    (hmem : ∀ i j, Adj i j → i ∈ N ∧ j ∈ N) (hsymm : ∀ i j, Adj i j → Adj j i)
    (hpartner : ∀ i ∈ N, ∃ j, Adj i j)
    (hindep : ∀ i j, Adj i j → ∀ a b : ℝ, (a : ℂ) * q i + b * q j = 0 → a = 0 ∧ b = 0)
    (huniq : ∀ i j, Adj i j → ∀ l ∈ N, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 < c →
      (a : ℂ) * q i + b * q j = c * q l → l = i ∨ l = j)
    (hcover : ∀ z : ℂ, z ≠ 0 →
      ∃ i j, Adj i j ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a : ℂ) * q i + b * q j = z) :
    ∃ (n : ℕ) (idx : ℤ → V) (L : ℤ → ℂ), IsFanLog n L ∧
      (∀ k m : ℤ, idx (k + m * n) = idx k) ∧ (∀ k l, idx k = idx l → (n : ℤ) ∣ k - l) ∧
      (∀ k, idx k ∈ N) ∧ (∀ i ∈ N, ∃ k, idx k = i) ∧ (∀ k, exp (L k) = q (idx k)) ∧
      (∀ k, Adj (idx k) (idx (k + 1))) ∧
      ∀ i j, Adj i j → ∃ k, (idx k = i ∧ idx (k + 1) = j) ∨ (idx k = j ∧ idx (k + 1) = i) := by
  classical
  have hq0 : ∀ i ∈ N, q i ≠ 0 := fun i hi h => by
    obtain ⟨j, hij⟩ := hpartner i hi
    exact one_ne_zero (hindep i j hij 1 0 (by simp [h])).1
  have harg : InjOn (fun i => (q i).arg) N := by
    intro l hl i hi h
    obtain ⟨j, hij⟩ := hpartner i hi
    have hc := arg_eq_arg_iff (hq0 l hl) (hq0 i hi) |>.1 h
    have hc' : (1 : ℂ) * q i + (0 : ℝ) * q j = ((‖q i‖ / ‖q l‖ : ℝ) : ℂ) * q l := by
      simp only [ofReal_zero, zero_mul, add_zero, one_mul, ofReal_div]
      exact hc.symm
    rcases huniq i j hij l hl 1 0 _ zero_le_one le_rfl
      (div_pos (norm_pos_iff.2 (hq0 i hi)) (norm_pos_iff.2 (hq0 l hl))) (by simpa using hc') with
      h' | h'
    · exact h'
    · subst h'
      have := (hindep i l hij 1 (-(‖q i‖ / ‖q l‖))
        (by
          have := hc'
          push_cast at this ⊢
          linear_combination this)).1
      exact absurd this one_ne_zero
  set A := N.image fun i => (q i).arg
  set n := A.card
  have hn : 0 < n := by
    obtain ⟨i, j, hij, -⟩ := hcover 1 one_ne_zero
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (hmem i j hij).1⟩
  set e := A.orderEmbOfFin rfl
  choose i₀ hi₀ hi₀e using fun a : Fin n => Finset.mem_image.1 (A.orderEmbOfFin_mem rfl a)
  let r : ℤ → Fin n := fun k => ⟨(k % n).toNat, by
    have := Int.emod_nonneg k (b := (n : ℤ)) (by omega)
    have := Int.emod_lt_of_pos k (b := (n : ℤ)) (by omega)
    omega⟩
  let idx : ℤ → V := fun k => i₀ (r k)
  let L : ℤ → ℂ := fun k =>
    (Real.log ‖q (idx k)‖ : ℂ) + (((q (idx k)).arg + (k / n : ℤ) * (2 * π) : ℝ) : ℂ) * I
  have hr : ∀ k m : ℤ, r (k + m * n) = r k := fun k m => by simp [r]
  have hidx : ∀ k m : ℤ, idx (k + m * n) = idx k := fun k m => congrArg i₀ (hr k m)
  have hinj : ∀ k l, idx k = idx l → (n : ℤ) ∣ k - l := by
    intro k l h
    have : e (r k) = e (r l) := by
      simp only [idx] at h
      rw [← hi₀e, ← hi₀e, h]
    have h' := congrArg Fin.val (e.injective this)
    simp only [r] at h'
    have := Int.emod_nonneg k (b := (n : ℤ)) (by omega)
    have := Int.emod_nonneg l (b := (n : ℤ)) (by omega)
    exact Int.ModEq.dvd (show l % (n : ℤ) = k % (n : ℤ) by omega)
  have hexp : ∀ k, exp (L k) = q (idx k) := fun k => by
    simp only [L]
    rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hq0 _ (hi₀ _)))]
    push_cast
    rw [add_mul, exp_add, mul_assoc, exp_int_mul_two_pi_mul_I, mul_one, norm_mul_exp_arg_mul_I]
  have hrange : ∀ i ∈ N, ∃ k, idx k = i := by
    intro i hi
    obtain ⟨a, ha⟩ : ∃ a : Fin n, e a = (q i).arg := by
      rw [← Set.mem_range, A.range_orderEmbOfFin rfl]
      exact Finset.mem_image_of_mem _ hi
    refine ⟨(a : ℕ), harg (hi₀ _) hi ?_⟩
    have : r (a : ℕ) = a := Fin.ext (by
      simp [r, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 a.2)])
    show (q (i₀ (r (a : ℕ)))).arg = _
    rw [this, hi₀e, ha]
  have hadd : ∀ k, L (k + n) = L k + 2 * π * I := fun k => by
    have h := hidx k 1
    rw [one_mul] at h
    simp only [L, h, Int.add_ediv_of_dvd_right (dvd_refl (n : ℤ)),
      Int.ediv_self (show (n : ℤ) ≠ 0 by omega)]
    push_cast
    ring
  have hmono : StrictMono fun k => (L k).im := by
    refine strictMono_int_of_lt_succ fun k => ?_
    have him : ∀ k, (L k).im = e (r k) + (k / n : ℤ) * (2 * π) := fun k => by
      simp only [L, idx, add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one, hi₀e]
      rfl
    rw [him, him]
    have hk := Int.mul_ediv_add_emod k n
    have hk0 := Int.emod_nonneg k (b := (n : ℤ)) (by omega)
    have hkn := Int.emod_lt_of_pos k (b := (n : ℤ)) (by omega)
    rcases lt_or_eq_of_le (show k % n + 1 ≤ n by omega) with h | h
    · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (b := (n : ℤ)) (q := k / n)
        (r := k % n + 1) (by omega)).2 ⟨by linarith, by omega, h⟩
      rw [h1]
      gcongr
      refine e.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (b := (n : ℤ)) (q := k / n + 1)
        (r := 0) (by omega)).2 ⟨by linarith, le_rfl, by omega⟩
      rw [h1]
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (A.orderEmbOfFin_mem rfl (r k))
      obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 (A.orderEmbOfFin_mem rfl (r (k + 1)))
      have := arg_le_pi (q i)
      have := neg_pi_lt_arg (q i')
      push_cast
      change (q i).arg = e (r k) at hi
      change (q i').arg = e (r (k + 1)) at hi'
      linarith
  -- a pair of the covering with positive turn spans a sector without further rays
  have hkey : ∀ i j, Adj i j → ∀ k, idx k = i → 0 < (q j * exp (-L k)).im →
      idx (k + 1) = j ∧ (L (k + 1) - L k).im ∈ Ioo 0 π := by
    intro i j hij k hk hpos
    set w := q j * exp (-L k) with hw
    have hγ0 : 0 < w.arg := lt_of_le_of_ne (arg_nonneg_iff.2 hpos.le) fun h =>
      hpos.ne' (arg_eq_zero_iff.1 h.symm).2
    have hγπ : w.arg < π := lt_of_le_of_ne (arg_le_pi w) fun h =>
      hpos.ne' (arg_eq_pi_iff.1 h).2
    have hnone : ∀ l, (L k).im < (L l).im → ¬ (L l).im < (L k).im + w.arg := by
      intro l h1 h2
      set δ := (L l).im - (L k).im with hδ
      set Δ := Real.exp ((L l).re - (L k).re)
      have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
      have hsδ := Real.sin_pos_of_pos_of_lt_pi (show 0 < δ by linarith) (by linarith)
      have hsd := Real.sin_pos_of_pos_of_lt_pi (show 0 < w.arg - δ by linarith) (by linarith)
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hpos
      have hcomb : ((Real.sin (w.arg - δ) / Real.sin w.arg : ℝ) : ℂ) +
          ((Real.sin δ / (‖w‖ * Real.sin w.arg) : ℝ) : ℂ) * w = exp (δ * I) := by
        have hsplit := norm_mul_cos_arg w
        have hsplit' := norm_mul_sin_arg w
        apply Complex.ext
        · simp only [add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re, ← hsplit]
          rw [Real.sin_sub]
          field_simp
          ring
        · simp only [add_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im, ← hsplit', zero_add]
          field_simp
      have hl : exp (L l) = (Δ : ℂ) * exp (δ * I) * exp (L k) := by
        simp only [Δ, ofReal_exp, ← exp_add]
        congr 1
        refine Complex.ext ?_ ?_ <;> simp [δ]
      have hqj : q j = w * exp (L k) := by
        rw [hw, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hend : idx l = i ∨ idx l = j := huniq i j hij _ (hi₀ _)
        (Δ * (Real.sin (w.arg - δ) / Real.sin w.arg))
        (Δ * (Real.sin δ / (‖w‖ * Real.sin w.arg))) 1 (by positivity) (by positivity) one_pos (by
          rw [← hexp l, hl, ← hcomb, ← hk, ← hexp k, hqj]
          push_cast
          ring)
      -- such a ray would have the angle of an end of the sector
      obtain ⟨r', hr', m, hm⟩ : ∃ r' ∈ ({0, w.arg} : Set ℝ), ∃ m : ℤ, δ = r' + m * (2 * π) := by
        have hangle : ∀ r' : ℝ, exp (L l) * exp (-L k) =
            (‖exp (L l) * exp (-L k)‖ : ℂ) * exp (r' * I) → ∃ m : ℤ, δ = r' + m * (2 * π) := by
          intro r' he
          have hn' : ‖exp (L l) * exp (-L k)‖ = Δ := by
            simp only [norm_mul, norm_exp, ← Real.exp_add, Δ, neg_re, ← sub_eq_add_neg]
          rw [hn', hl, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at he
          obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1
            (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') he)
          refine ⟨m, ?_⟩
          have := congrArg Complex.im hm
          simpa using this
        rcases hend with h | h
        · refine ⟨0, by simp, hangle 0 ?_⟩
          rw [show exp (L l) = exp (L k) by rw [hexp, hexp, h, hk], ← exp_add, add_neg_cancel]
          simp
        · refine ⟨w.arg, by simp, hangle _ ?_⟩
          rw [show exp (L l) = q j by rw [hexp, h], ← hw]
          exact (norm_mul_exp_arg_mul_I w).symm
      have hm0 : m = 0 := by
        have h1' : (m : ℝ) * (2 * π) < 2 * π ∧ -(2 * π) < (m : ℝ) * (2 * π) := by
          rcases hr' with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
        have h3 : (m : ℝ) < 1 := by nlinarith [h1'.1, Real.pi_pos]
        have h4 : (-1 : ℝ) < m := by nlinarith [h1'.2, Real.pi_pos]
        have h5 : m < 1 := by exact_mod_cast h3
        have h6 : -1 < m := by exact_mod_cast h4
        omega
      subst hm0
      rcases hr' with rfl | rfl <;> push_cast at hm <;> linarith
    obtain ⟨l, hl⟩ := hrange j (hmem i j hij).2
    have hexpl : exp ((((L k).im + w.arg : ℝ) : ℂ) * I) = exp ((((L l).im : ℝ) : ℂ) * I) := by
      have h1 : exp (L l) = w * exp (L k) := by
        rw [hexp, hl, hw, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have h2 := congrArg (fun z : ℂ => z / ‖z‖) h1
      simp only [norm_mul, norm_exp, ofReal_mul, ofReal_exp] at h2
      have h3 : ∀ z : ℂ, exp z / exp (z.re : ℂ) = exp ((z.im : ℂ) * I) := fun z => by
        rw [← exp_sub]
        congr 1
        linear_combination -(re_add_im z)
      rw [h3, mul_div_mul_comm, h3] at h2
      rw [h2, ofReal_add, add_mul, exp_add, mul_comm (w / _)]
      congr 1
      rw [eq_div_iff (by simpa using fun h : w = 0 => by simp [h] at hpos), mul_comm,
        norm_mul_exp_arg_mul_I]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hexpl
    have hang : (L (l + m * n)).im = (L k).im + w.arg := by
      have h1 := congrArg Complex.im hm
      have h2 := apply_add_mul hadd l m
      rw [h2]
      simp at h1 ⊢
      linarith
    have hkl : k + 1 = l + m * n := by
      have h1 : k < l + m * n := hmono.lt_iff_lt.1 (show (L k).im < _ by linarith)
      by_contra hne
      exact hnone (k + 1) (hmono (lt_add_one k))
        (hang ▸ hmono (show k + 1 < l + m * n by omega))
    exact ⟨by rw [hkl, hidx, hl], by rw [sub_im, hkl, hang]; constructor <;> linarith⟩
  have hconsec : ∀ i j, Adj i j → ∃ k, ((idx k = i ∧ idx (k + 1) = j) ∨
      (idx k = j ∧ idx (k + 1) = i)) ∧ (L (k + 1) - L k).im ∈ Ioo 0 π := by
    intro i j hij
    obtain ⟨k, hk⟩ := hrange i (hmem i j hij).1
    obtain ⟨l, hl⟩ := hrange j (hmem i j hij).2
    set w := q j * exp (-L k) with hw
    have hre : w.im ≠ 0 := fun h => by
      refine one_ne_zero (hindep i j hij (-w.re) 1 ?_).2
      have hwre : (w.re : ℂ) = w := Complex.ext rfl (by simp [h])
      rw [ofReal_neg, hwre, hw, ← hk, ← hexp k, ofReal_one, one_mul, neg_mul, mul_assoc,
        ← exp_add, neg_add_cancel, exp_zero, mul_one, neg_add_cancel]
    rcases hre.lt_or_gt with hneg | hpos
    · obtain ⟨h1, h2⟩ := hkey j i (hsymm i j hij) l hl (by
        have hwi : q i * exp (-L l) = w⁻¹ := by
          rw [hw, ← hk, ← hexp k, ← hl, ← hexp l, mul_inv, ← exp_neg, ← exp_neg, neg_neg, mul_comm]
        rw [hwi, inv_im]
        exact div_pos (neg_pos.2 hneg) (normSq_pos.2 fun h => hre (by simp [h])))
      exact ⟨l, Or.inr ⟨hl, h1⟩, h2⟩
    · obtain ⟨h1, h2⟩ := hkey i j hij k hk hpos
      exact ⟨k, Or.inl ⟨hk, h1⟩, h2⟩
  have hgap : ∀ k, Adj (idx k) (idx (k + 1)) ∧ (L (k + 1) - L k).im ∈ Ioo 0 π := by
    intro k
    have hlt := hmono (lt_add_one k)
    set φ := ((L k).im + (L (k + 1)).im) / 2 with hφdef
    simp only at hlt
    obtain ⟨i, j, hij, a, b, ha, hb, hz⟩ := hcover (exp (φ * I)) (exp_ne_zero _)
    obtain ⟨l, hl, hgapl⟩ := hconsec i j hij
    obtain ⟨a', b', ha', hb', hz', hij'⟩ : ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧
        (a' : ℂ) * exp (L l) + b' * exp (L (l + 1)) = exp (φ * I) ∧
          Adj (idx l) (idx (l + 1)) := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, b, ha, hb, by rw [hexp, hexp, h1, h2, hz], h1 ▸ h2 ▸ hij⟩
      · exact ⟨b, a, hb, ha, by rw [hexp, hexp, h1, h2, add_comm, hz],
          h1 ▸ h2 ▸ hsymm i j hij⟩
    obtain ⟨φ', hφ', he⟩ := exists_angle_mem hgapl ha' hb' (hz'.symm ▸ exp_ne_zero _)
    rw [hz', norm_exp_ofReal_mul_I, ofReal_one, one_mul] at he
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 he
    have hm' : φ = φ' + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hper : ∀ j : ℤ, (L (j + m * n)).im = (L j).im + m * (2 * π) := by
      intro j
      have h2 := apply_add_mul hadd j m
      simp [h2]
    have hk : k = l + m * n := by
      have h1 : k < l + 1 + m * n :=
        hmono.lt_iff_lt.1 (show (L k).im < _ by rw [hper]; linarith [hφ'.2])
      have h2 : l + m * n < k + 1 :=
        hmono.lt_iff_lt.1 (show _ < (L (k + 1)).im by rw [hper]; linarith [hφ'.1])
      omega
    subst hk
    refine ⟨by rw [hidx, add_right_comm, hidx]; exact hij', ?_⟩
    rw [sub_im, add_right_comm, hper, hper]
    simpa using hgapl
  exact ⟨n, idx, L, ⟨hadd, fun k => (hgap k).2⟩, hidx, hinj, fun k => hi₀ _, hrange, hexp,
    fun k => (hgap k).1, fun i j hij => (hconsec i j hij).imp fun k hk => hk.1⟩

/-- A periodic sequence moving at each step to a neighbour and never back is a shift, perhaps
reversed, of the sequence it follows. -/
theorem exists_shift_of_step {n : ℕ} {idx idx' : ℤ → V}
    (hinj : ∀ k l, idx k = idx l → (n : ℤ) ∣ k - l)
    (hper : ∀ k m : ℤ, idx (k + m * n) = idx k)
    (hstep : ∀ k, ∃ l, (idx l = idx' k ∧ idx (l + 1) = idx' (k + 1)) ∨
      (idx l = idx' (k + 1) ∧ idx (l + 1) = idx' k))
    (hback : ∀ k, idx' (k + 1 + 1) ≠ idx' k) :
    ∃ c : ℤ, (∀ k, idx' k = idx (k + c)) ∨ ∀ k, idx' k = idx (c - k) := by
  have hmove : ∀ k c, idx' k = idx c → idx' (k + 1) = idx (c + 1) ∨ idx' (k + 1) = idx (c - 1) := by
    intro k c h
    obtain ⟨l, hl | hl⟩ := hstep k
    · left
      obtain ⟨m, hm⟩ := hinj l c (hl.1.trans h)
      rw [← hl.2, show l + 1 = c + 1 + m * n by linarith, hper]
    · right
      obtain ⟨m, hm⟩ := hinj (l + 1) c (hl.2.trans h)
      rw [← hl.1, show l = c - 1 + m * n by linarith, hper]
  have hback' : ∀ k c, idx' k = idx c →
      idx' (k - 1) = idx (c + 1) ∨ idx' (k - 1) = idx (c - 1) := by
    intro k c h
    obtain ⟨l, hl | hl⟩ := hstep (k - 1) <;> rw [sub_add_cancel] at hl
    · right
      obtain ⟨m, hm⟩ := hinj (l + 1) c (hl.2.trans h)
      rw [← hl.1, show l = c - 1 + m * n by linarith, hper]
    · left
      obtain ⟨m, hm⟩ := hinj l c (hl.1.trans h)
      rw [← hl.2, show l + 1 = c + 1 + m * n by linarith, hper]
  obtain ⟨l, hl⟩ := hstep 0
  obtain ⟨ε, c, hε, h0, h1⟩ : ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ idx' 0 = idx c ∧
      idx' (0 + 1) = idx (c + ε) := by
    rcases hl with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨1, l, Or.inl rfl, h.symm, h'.symm⟩
    · exact ⟨-1, l + 1, Or.inr rfl, h'.symm, by rw [← h]; congr 1; ring⟩
  have hall : ∀ k : ℤ, idx' k = idx (c + ε * k) ∧ idx' (k + 1) = idx (c + ε * (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rcases hmove _ _ ih.2 with h | h <;> rcases hε with rfl | rfl
      · exact h.trans (congrArg idx (by ring))
      · exact absurd (h.trans ((congrArg idx (by ring)).trans ih.1.symm)) (hback k)
      · exact absurd (h.trans ((congrArg idx (by ring)).trans ih.1.symm)) (hback k)
      · exact h.trans (congrArg idx (by ring))
    | pred k ih =>
      refine ⟨?_, by rw [sub_add_cancel]; exact ih.1⟩
      have hb := hback (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hb
      rcases hback' _ _ ih.1 with h | h <;> rcases hε with rfl | rfl
      · exact absurd (ih.2.trans ((congrArg idx (by ring)).trans h.symm)) hb
      · exact h.trans (congrArg idx (by ring))
      · exact h.trans (congrArg idx (by ring))
      · exact absurd (ih.2.trans ((congrArg idx (by ring)).trans h.symm)) hb
  refine ⟨c, ?_⟩
  rcases hε with rfl | rfl
  · exact Or.inl fun k => (hall k).1.trans (congrArg idx (by ring))
  · exact Or.inr fun k => (hall k).1.trans (congrArg idx (by ring))

end Enumeration

end Manifold3
