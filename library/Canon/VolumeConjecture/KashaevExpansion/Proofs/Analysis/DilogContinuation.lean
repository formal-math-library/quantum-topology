import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Integral
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The exponential of the quantum dilogarithm to the left of its strip

By the difference equation `exp (qdilog N t)` is the value at `t + m / N` times a product of `m`
factors `1 - exp (2 π i u)`.  This continues it to an entire function of the half plane
`Re t < 1`, which vanishes at the negative half-integral points, as `1 / (q)_m` does at negative
`m`.  For `-1 < Re t < 0` it is the value at `t + 1` times `1 + exp (2 π i N t)`.

## Main definitions

* `VolumeConjecture.Expansion.contDilog`: the continuation.

## Main results

* `VolumeConjecture.Expansion.differentiableOn_contDilog`: it is holomorphic.
* `VolumeConjecture.Expansion.contDilog_eq_zero`: its zeros at the negative half-integral points.
* `VolumeConjecture.Expansion.eventually_norm_contDilog_le`: its exponential growth is at most
  that of any continuous function above the classical limits on the two sides.
-/

noncomputable section

open Complex Filter Topology Finset Metric Canon.QuantumDilog
open scoped Real

namespace VolumeConjecture.Expansion

variable {N : ℕ} {t : ℂ}

/-- The factors between the value at `t + m / N` and that at `t`. -/
def shiftProd (N m : ℕ) (t : ℂ) : ℂ :=
  ∏ j ∈ range m, (1 - exp (2 * π * I * (t + (2 * j + 1) / (2 * N))))

/-- The continuation of `exp (qdilog N)` to the half plane `Re t < 1`. -/
def contDilog (N : ℕ) (t : ℂ) : ℂ :=
  exp (qdilog N (t + ((⌊-(N * t.re)⌋ + 1).toNat : ℕ) / N)) *
    shiftProd N (⌊-(N * t.re)⌋ + 1).toNat t

/-- The real part of a shifted argument. -/
theorem re_add_natCast_div (t : ℂ) (m N : ℕ) : (t + (m : ℂ) / N).re = t.re + m / N := by
  simp [Complex.div_natCast_re]

/-- One step of the difference equation. -/
theorem exp_qdilog_step (hN : 0 < N) (h1 : 0 < t.re) (h2 : t.re + 1 / N < 1) :
    exp (qdilog N t) =
      exp (qdilog N (t + 1 / N)) * (1 - exp (2 * π * I * (t + 1 / (2 * N)))) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hre : (t + 1 / (2 * (N : ℂ))).re = t.re + 1 / (2 * N) := by
    rw [show (1 / (2 * (N : ℂ))) = ((1 / (2 * N) : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]
  have hh : (1 : ℝ) / N = 1 / (2 * N) + 1 / (2 * N) := by field_simp; norm_num
  have h := qdilog_sub hN (t := t + 1 / (2 * N)) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [add_sub_cancel_right,
    show t + 1 / (2 * (N : ℂ)) + 1 / (2 * N) = t + 1 / N by field_simp; ring] at h
  rw [← exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane (t + 1 / (2 * N))
    (by rw [hre]; positivity) (by rw [hre]; linarith [show 0 < 1 / (2 * (N : ℝ)) by positivity]))),
    ← exp_add, ← h]
  ring_nf

/-- The shifts agree where they are defined. -/
theorem exp_qdilog_mul_shiftProd (hN : 0 < N) {m d : ℕ} (h1 : 0 < t.re + m / N)
    (h2 : t.re + (m + d : ℕ) / N < 1) :
    exp (qdilog N (t + (m + d : ℕ) / N)) * shiftProd N (m + d) t =
      exp (qdilog N (t + m / N)) * shiftProd N m t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have e : (((m + (d + 1) : ℕ) : ℝ)) / N = ((m + d : ℕ) : ℝ) / N + 1 / N := by
      push_cast; ring
    rw [e, ← add_assoc] at h2
    have h3 : 0 < (t + ((m + d : ℕ) : ℂ) / N).re := by
      rw [re_add_natCast_div]
      have : (m : ℝ) / N ≤ ((m + d : ℕ) : ℝ) / N := by
        gcongr
        omega
      linarith
    rw [← ih (by linarith [show 0 < (1 : ℝ) / N by positivity]),
      exp_qdilog_step hN h3 (by rwa [re_add_natCast_div]), shiftProd, ← add_assoc m d 1,
      prod_range_succ, ← shiftProd]
    push_cast
    rw [show t + ((m : ℂ) + d + 1) / N = t + ((m : ℂ) + d) / N + 1 / N by ring,
      show t + (2 * ((m : ℂ) + d) + 1) / (2 * N) = t + ((m : ℂ) + d) / N + 1 / (2 * N) by ring]
    ring

/-- The continuation by any admissible shift. -/
theorem contDilog_eq (hN : 0 < N) {m : ℕ} (h1 : 0 < t.re + m / N) (h2 : t.re + m / N < 1) :
    contDilog N t = exp (qdilog N (t + m / N)) * shiftProd N m t := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set m₀ := (⌊-(N * t.re)⌋ + 1).toNat with hm₀
  have h0 : -(N * t.re) < m₀ := by
    have : ((⌊-(N * t.re)⌋ + 1 : ℤ) : ℝ) ≤ m₀ := by exact_mod_cast Int.self_le_toNat _
    push_cast at this
    linarith [Int.lt_floor_add_one (-(N * t.re))]
  have hpos : 0 < t.re + m₀ / N := by
    have : (-(N * t.re)) / N < (m₀ : ℝ) / N := div_lt_div_of_pos_right h0 hN'
    rw [neg_div, mul_div_cancel_left₀ _ hN'.ne'] at this
    linarith
  have hle : m₀ ≤ m := by
    rw [hm₀, Int.toNat_le]
    have h3 : -(N * t.re) < (m : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hN'
      rw [mul_zero, mul_add, mul_div_cancel₀ _ hN'.ne'] at this
      linarith
    have h4 : ⌊-(N * t.re)⌋ < (m : ℤ) := Int.floor_lt.2 (by exact_mod_cast h3)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (exp_qdilog_mul_shiftProd hN hpos h2).symm

/-- On the strip it is `exp (qdilog N)`. -/
theorem contDilog_of_re_pos (hN : 0 < N) (h1 : 0 < t.re) (h2 : t.re < 1) :
    contDilog N t = exp (qdilog N t) := by
  simpa [shiftProd] using contDilog_eq hN (m := 0) (by simpa) (by simpa)

/-- A product over a period. -/
theorem shiftProd_self (hN : 0 < N) (t : ℂ) : shiftProd N N t = 1 + exp (2 * π * I * N * t) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (isPrimitiveRoot_root hN.ne') hN
    (rfl : exp (2 * π * I * (t + 1 / (2 * N))) ^ N = _))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_C, Polynomial.eval_prod] at h
  have e : exp (2 * π * I * (t + 1 / (2 * N))) ^ N = -exp (2 * π * I * N * t) := by
    rw [← exp_nat_mul, show (N : ℂ) * (2 * π * I * (t + 1 / (2 * N))) =
      2 * π * I * N * t + π * I by field_simp, exp_add, exp_pi_mul_I]
    ring
  rw [e, sub_neg_eq_add] at h
  rw [h, shiftProd]
  refine prod_congr rfl fun j _ => ?_
  rw [root, ← exp_nat_mul, ← exp_add]
  congr 2
  field_simp
  ring

/-- To the left of the strip it is the value at `t + 1` times `1 + exp (2 π i N t)`. -/
theorem contDilog_of_re_neg (hN : 0 < N) (h1 : -1 < t.re) (h2 : t.re < 0) :
    contDilog N t = exp (qdilog N (t + 1)) * (1 + exp (2 * π * I * N * t)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [contDilog_eq hN (m := N) (by rw [div_self hN'.ne']; linarith)
    (by rw [div_self hN'.ne']; linarith), shiftProd_self hN, div_self (Nat.cast_ne_zero.2 hN.ne')]

/-- It vanishes at the negative half-integral points. -/
theorem contDilog_eq_zero (hN : 0 < N) (l : ℕ) :
    contDilog N (-(2 * l + 1) / (2 * N)) = 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := l) (mem_range.2 ?_) ?_)
  · have hre : ((-(2 * (l : ℂ) + 1) / (2 * N))).re = -(2 * l + 1) / (2 * N) := by
      rw [show (-(2 * (l : ℂ) + 1) / (2 * N)) = ((-(2 * l + 1) / (2 * N) : ℝ) : ℂ) by
        push_cast; rfl, ofReal_re]
    have e : -((N : ℝ) * (-(2 * l + 1) / (2 * N))) = l + 1 / 2 := by field_simp
    rw [hre, e, Int.lt_toNat]
    have : (l : ℤ) ≤ ⌊(l : ℝ) + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · rw [show (-(2 * (l : ℂ) + 1) / (2 * N) + (2 * l + 1) / (2 * N)) = 0 by ring, mul_zero,
      exp_zero, sub_self]

/-- It is holomorphic on `Re t < 1`. -/
theorem differentiableOn_contDilog (hN : 2 ≤ N) :
    DifferentiableOn ℂ (contDilog N) {t : ℂ | t.re < 1} := by
  intro t ht
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have ht' : t.re < 1 := ht
  obtain ⟨m, h1, h2⟩ : ∃ m : ℕ, 0 < t.re + m / N ∧ t.re + m / N < 1 := by
    rcases lt_or_ge 0 t.re with h | h
    · exact ⟨0, by simpa, by simpa⟩
    refine ⟨⌊-(N * t.re)⌋₊ + 1, ?_, ?_⟩
    · have h3 := div_lt_div_of_pos_right (Nat.lt_floor_add_one (-(N * t.re))) hN'
      rw [neg_div, mul_div_cancel_left₀ _ hN'.ne'] at h3
      push_cast
      linarith
    · have h3 := Nat.floor_le (show 0 ≤ -(N * t.re) by nlinarith)
      have h4 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ hN']
      push_cast
      nlinarith
  have hU : {u : ℂ | 0 < u.re + m / N ∧ u.re + m / N < 1} ∈ 𝓝 t :=
    ((isOpen_lt continuous_const (continuous_re.add continuous_const)).inter
      (isOpen_lt (continuous_re.add continuous_const) continuous_const)).mem_nhds ⟨h1, h2⟩
  refine (DifferentiableAt.congr_of_eventuallyEq ?_
    (eventually_of_mem hU fun u hu => contDilog_eq hN0 hu.1 hu.2)).differentiableWithinAt
  refine DifferentiableAt.mul (DifferentiableAt.cexp ?_) (by unfold shiftProd; fun_prop)
  exact ((Canon.FiveTwo.differentiableOn_qdilog hN0).differentiableAt
    (Canon.FiveTwo.isOpen_strip.mem_nhds ⟨by rwa [re_add_natCast_div],
      by rwa [re_add_natCast_div]⟩)).comp (f := fun u : ℂ => u + m / N) t
      (differentiableAt_id.add_const _)

/-- A crude bound of the product. -/
theorem norm_shiftProd_le (N m : ℕ) (t : ℂ) :
    ‖shiftProd N m t‖ ≤ Real.exp (m * Real.exp (-(2 * π * t.im))) := by
  rw [shiftProd, norm_prod, Real.exp_nat_mul]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_).trans_eq (by
    rw [prod_const, card_range])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_exp, show (2 * π * I * (t + (2 * (j : ℂ) + 1) / (2 * N))).re =
    -(2 * π * t.im) by simp [Complex.div_im]]
  linarith [Real.add_one_le_exp (Real.exp (-(2 * π * t.im)))]

/-- **The growth of the continuation.** If `E` is continuous and bounds the classical limits on
both sides, the continuation at arguments displaced by `O(1/N)` is at most `exp (N (E + ε))`
uniformly on compact sets. -/
theorem eventually_norm_contDilog_le {l : ℝ} (hl : -1 ≤ l) {Z : Set ℂ} (hZ : IsCompact Z)
    (hZS : Z ⊆ {t : ℂ | l < t.re ∧ t.re < 1}) {E : ℂ → ℝ}
    (hE : ContinuousOn E {t : ℂ | l < t.re ∧ t.re < 1})
    (hpos : ∀ t : ℂ, 0 < t.re → t.re < 1 → (dilog t).re ≤ E t)
    (hneg : ∀ t : ℂ, l < t.re → t.re < 0 → (dilog (t + 1)).re + max 0 (-(2 * π * t.im)) ≤ E t)
    (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Z, ‖contDilog N (t + c / N)‖ ≤ Real.exp (N * (E t + ε)) := by
  set S := {t : ℂ | l < t.re ∧ t.re < 1}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  obtain ⟨r, hr, hrS⟩ := hZ.exists_cthickening_subset_open hSo hZS
  set Z' := cthickening r Z with hZ'def
  have hZ' : IsCompact Z' := hZ.cthickening
  obtain ⟨η, hη, hηE⟩ :=
    Metric.uniformContinuousOn_iff.1 (hZ'.uniformContinuousOn_of_continuous (hE.mono hrS)) (ε / 4)
      (by positivity)
  obtain ⟨B, hB0, hB⟩ := hZ'.isBounded.exists_pos_norm_le
  obtain ⟨a, ha, haZ⟩ : ∃ a > 0, ∀ t ∈ Z', l + a ≤ t.re ∧ t.re ≤ 1 - a := by
    obtain ⟨a₁, h₁, h₁'⟩ := hZ'.exists_forall_le' (f := fun t : ℂ => t.re - l) (a := 0)
      (by fun_prop) fun t ht => by linarith [(hrS ht).1]
    obtain ⟨a₂, h₂, h₂'⟩ := hZ'.exists_forall_le' (f := fun t : ℂ => 1 - t.re) (a := 0)
      (by fun_prop) fun t ht => by linarith [(hrS ht).2]
    exact ⟨min a₁ a₂, lt_min h₁ h₂, fun t ht => ⟨by linarith [h₁' t ht, min_le_left a₁ a₂],
      by linarith [h₂' t ht, min_le_right a₁ a₂]⟩⟩
  set M := Real.exp (2 * π * B)
  obtain ⟨δ, hδ, hδa, hδη, hδr, hδM⟩ : ∃ δ > 0, 4 * δ ≤ a ∧ 4 * δ < η ∧ 4 * δ ≤ r ∧
      4 * δ * M ≤ ε / 4 := by
    have hM : 0 < M := Real.exp_pos _
    refine ⟨min (min a (η / 2)) (min r (ε / 4 / M)) / 4, by positivity, ?_, ?_, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (four_ne_zero' ℝ)]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ hM]
      exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC⟩ := norm_qdilog_sub_le hδ (B + 1)
  have hlim := fun x : ℝ => (tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, (hlim ‖c‖).eventually_lt_const hδ,
    (hlim |C|).eventually_le_const (show 0 < ε / 4 by positivity),
    (hlim (Real.log 2)).eventually_le_const (show 0 < ε / 4 by positivity),
    (hlim 1).eventually_le_const hδ] with N hN hc hCN h2N h1N t ht
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN0
  set w := t + c / N
  have hwt : dist w t ≤ δ := by simpa [w, dist_eq_norm] using hc.le
  have htZ' : t ∈ Z' := self_subset_cthickening Z ht
  have hwZ' : ∀ u, dist u t ≤ 4 * δ → u ∈ Z' := fun u hu =>
    mem_cthickening_of_dist_le u t r Z ht (hu.trans hδr)
  have hEle : ∀ u, dist u t ≤ 4 * δ → dist u t < η → E u ≤ E t + ε / 4 := fun u hu hu' => by
    have := hηE u (hwZ' u hu) t htZ' hu'
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  have hwB : |w.im| ≤ B :=
    (abs_im_le_norm w).trans (hB w (hwZ' w (hwt.trans (by linarith))))
  obtain ⟨hw1, hw2⟩ := haZ w (hwZ' w (hwt.trans (by linarith)))
  have hclose : ∀ u : ℂ, δ ≤ u.re → u.re ≤ 1 - δ → -(B + 1) ≤ u.im →
      (qdilog N u).re ≤ N * ((dilog u).re + ε / 4) := fun u h1 h2 h3 => by
    have h := (Complex.re_le_norm _).trans (hC N hN u h1 h2 h3)
    have h' : C / N ≤ ε / 4 :=
      (div_le_div_of_nonneg_right (le_abs_self C) hN'.le).trans hCN
    rw [sub_re, show ((N : ℂ) * dilog u).re = N * (dilog u).re by simp] at h
    nlinarith
  have hE' : E w ≤ E t + ε / 4 := hEle w (hwt.trans (by linarith)) (by linarith)
  rcases le_or_gt δ w.re with hp | hp
  · rw [contDilog_of_re_pos hN0 (hδ.trans_le hp) (by linarith), norm_exp, Real.exp_le_exp]
    refine (hclose w hp (by linarith) (by linarith [neg_abs_le w.im])).trans ?_
    nlinarith [hpos w (hδ.trans_le hp) (by linarith)]
  rcases le_or_gt w.re (-δ) with hn | hn
  · rw [contDilog_of_re_neg hN0 (by linarith) (by linarith), norm_mul, norm_exp]
    have h1 := hclose (w + 1) (by simp; linarith) (by simp; linarith)
      (by simp; linarith [neg_abs_le w.im])
    have h2 : ‖1 + exp (2 * π * I * N * w)‖ ≤
        Real.exp (N * (max 0 (-(2 * π * w.im)) + ε / 4)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_exp, show (2 * π * I * N * w).re = N * -(2 * π * w.im) by simp; ring,
        mul_add, Real.exp_add]
      have e1 : Real.exp (N * -(2 * π * w.im)) ≤ Real.exp (N * max 0 (-(2 * π * w.im))) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hN'.le)
      have e2 : (1 : ℝ) ≤ Real.exp (N * max 0 (-(2 * π * w.im))) :=
        Real.one_le_exp (mul_nonneg hN'.le (le_max_left _ _))
      have e3 : (2 : ℝ) ≤ Real.exp (N * (ε / 4)) := by
        rw [← Real.exp_log two_pos, Real.exp_le_exp]
        exact (div_le_iff₀' hN').1 h2N
      nlinarith
    refine (mul_le_mul (Real.exp_le_exp.2 h1) h2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hN'.le
    linarith [hneg w (by linarith) (by linarith)]
  set m := ⌈2 * δ * N⌉₊
  have hm1 : 2 * δ ≤ (m : ℝ) / N := (le_div_iff₀ hN').2 (Nat.le_ceil _)
  have hm2 : (m : ℝ) / N ≤ 3 * δ := by
    rw [div_le_iff₀ hN']
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * δ * N by positivity)).le
    rw [div_le_iff₀ hN'] at h1N
    linarith
  rw [contDilog_eq hN0 (m := m) (by linarith) (by linarith), norm_mul, norm_exp]
  have hd : dist (w + m / N) t ≤ 4 * δ := by
    refine (dist_triangle _ w _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    linarith
  have hu : (w + m / N : ℂ).re = w.re + m / N := re_add_natCast_div w m N
  have h1 := hclose (w + m / N) (by rw [hu]; linarith) (by rw [hu]; linarith)
    (by simp [Complex.div_natCast_im]; linarith [neg_abs_le w.im])
  have h2 : ‖shiftProd N m w‖ ≤ Real.exp (N * (ε / 4)) := by
    refine (norm_shiftProd_le N m w).trans (Real.exp_le_exp.2 ?_)
    have e1 : Real.exp (-(2 * π * w.im)) ≤ M :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, neg_abs_le w.im])
    have e2 : (m : ℝ) ≤ 4 * δ * N := by
      rw [div_le_iff₀ hN'] at hm2
      nlinarith
    nlinarith [Real.exp_pos (-(2 * π * w.im)), mul_le_mul e2 e1 (Real.exp_pos _).le (by positivity)]
  refine (mul_le_mul (Real.exp_le_exp.2 h1) h2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hN'.le
  linarith [hpos (w + m / N) (by rw [hu]; linarith) (by rw [hu]; linarith),
    hEle _ hd (hd.trans_lt hδη)]

end VolumeConjecture.Expansion

end
