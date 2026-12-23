import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.VolumeConjecture.OddRootFactorial
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogRemainder
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# Explicit bounds of single terms

By the exact value of Faddeev's dilogarithm at `1 / (2N)` and the first order remainder, a symbol
`(q)_m` at `q = exp (2πi/N)` has modulus `exp (log N / 2 - N Λ (π t) / π)` at `t = (m + 1/2) / N`
up to a factor `exp (π / 20)`.  From there to the argument at the cell centre the displacement
`s / N` costs `|s| log 2` or `|s| (1 + log (N / (2 |s|)))` according to the sign of the exponent.
So every summand is at most the prefactor times the exponential of `N` times the real value at
its cell centre and the sum of these costs.

## Main definitions

* `VolumeConjecture.Expansion.DilogTerm.slack`: the cost of a symbol.

## Main results

* `VolumeConjecture.ModularityAux.neg_sign_mul_lobachevsky_le`: the displacement.
* `VolumeConjecture.ModularityAux.abs_log_norm_qPochhammer_sub_le`: the symbol.
* `VolumeConjecture.ModularityAux.norm_summandAt_root_le`: the summand.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open Canon.FiveTwo (re_dilog_real)
open scoped Real

namespace VolumeConjecture.Expansion.DilogTerm

/-- The cost of the symbol in the bound of a summand of level `N`: `π / 20` for the remainder and
the cost of the displacement by `shift / N`. -/
def slack {n : ℕ} (T : DilogTerm n) (N : ℕ) : ℝ :=
  |(T.sign : ℝ)| * (π / 20) +
    if 0 ≤ (T.sign : ℝ) * T.shift.re then (T.sign : ℝ) * T.shift.re * Real.log 2
    else -((T.sign : ℝ) * T.shift.re) * (1 + Real.log (N / (2 * |T.shift.re|)))

end VolumeConjecture.Expansion.DilogTerm

namespace VolumeConjecture.ModularityAux

/-- A step of length `h ≤ 1` raises `Λ (π x) / π` by at most `h (1 - log (2 h))`. -/
theorem lobachevsky_pi_add_sub_le (x : ℝ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    lobachevsky (π * (x + h)) / π - lobachevsky (π * x) / π ≤ h * (1 - Real.log (2 * h)) := by
  have hπ := Real.pi_pos
  have hper : Function.Periodic lobachevsky π := lobachevsky_add_pi
  set a := x - ⌊x⌋ with ha
  have ha0 : 0 ≤ a := sub_nonneg.2 (Int.floor_le x)
  have ha1 : a < 1 := by linarith [Int.lt_floor_add_one x]
  have e : ∀ y, lobachevsky (π * y) = lobachevsky (π * (y - ⌊x⌋)) := fun y => by
    rw [mul_sub, mul_comm π (⌊x⌋ : ℝ)]
    exact (hper.sub_int_mul_eq ⌊x⌋).symm
  rw [e (x + h), e x, show x + h - ⌊x⌋ = a + h by ring]
  have hmid : lobachevsky (π * (a + h)) - lobachevsky (π * a) ≤
      2 * lobachevsky (π * (h / 2)) := by
    rcases le_or_gt (a + h) 1 with h1 | h1
    · have h2 : lobachevsky (π * a + π * h) ≤ lobachevsky (π * a) + lobachevsky (π * h) :=
        Hyperbolic.lobachevsky_add_le (by positivity) (by positivity) (by nlinarith)
      have h3 : lobachevsky (π * (h / 2) + π * (h / 2)) ≤
          lobachevsky (π * (h / 2)) + lobachevsky (π * (h / 2)) :=
        Hyperbolic.lobachevsky_add_le (by positivity) (by positivity) (by nlinarith)
      rw [← mul_add] at h2
      rw [← mul_add, add_halves] at h3
      linarith
    · have h2 : lobachevsky (π * (a + h - 1)) + lobachevsky (π * (1 - a)) ≤
          2 * lobachevsky ((π * (a + h - 1) + π * (1 - a)) / 2) :=
        Hyperbolic.lobachevsky_add_le_two_mul_midpoint (mul_nonneg hπ.le (by linarith))
          (mul_nonneg hπ.le (by linarith)) (by nlinarith)
      have e1 : lobachevsky (π * (a + h)) = lobachevsky (π * (a + h - 1)) := by
        rw [← hper (π * (a + h - 1))]; ring_nf
      have e2 : lobachevsky (π * (1 - a)) = -lobachevsky (π * a) := by
        rw [← lobachevsky_neg, ← hper (-(π * a))]; ring_nf
      rw [show (π * (a + h - 1) + π * (1 - a)) / 2 = π * (h / 2) by ring, e2] at h2
      linarith
  have hlin : lobachevsky (π * (h / 2)) ≤ π * (h / 2) * (1 - Real.log (4 / π * (π * (h / 2)))) := by
    refine lobachevsky_le_mul_one_sub_log (by positivity) (by positivity) fun t ht => ?_
    refine le_trans ?_ (le_abs_self _)
    have := Real.mul_le_sin ht.1.le (ht.2.le.trans (by nlinarith))
    rw [show 4 / π * t = 2 * (2 / π * t) by ring]
    linarith
  rw [show 4 / π * (π * (h / 2)) = 2 * h by field_simp; ring] at hlin
  rw [← sub_div, div_le_iff₀ hπ]
  linarith

/-- A step of length `h` lowers `Λ (π x) / π` by at most `h log 2`. -/
theorem neg_le_lobachevsky_pi_add_sub (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    -(h * Real.log 2) ≤ lobachevsky (π * (x + h)) / π - lobachevsky (π * x) / π := by
  have h1 : -(π * h * Real.log 2) ≤ lobachevsky (π * x + π * h) - lobachevsky (π * x) :=
    Hyperbolic.neg_mul_log_two_le_lobachevsky_add_sub _ (by positivity)
  rw [← mul_add] at h1
  rw [← sub_div, le_div_iff₀ Real.pi_pos]
  linarith

/-- **The cost of a displacement** by `s / N`, according to the sign of the exponent `ε`. -/
theorem neg_sign_mul_lobachevsky_le {N : ℕ} (hN : 0 < N) (ε s x : ℝ) (hs : |s| ≤ N) :
    -(N * (ε * (lobachevsky (π * (x + s / N)) / π))) ≤
      -(N * (ε * (lobachevsky (π * x) / π))) +
        if 0 ≤ ε * s then ε * s * Real.log 2
        else -(ε * s) * (1 + Real.log (N / (2 * |s|))) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  set D := lobachevsky (π * (x + s / N)) / π - lobachevsky (π * x) / π
  have hh : 0 < |s| / N := by positivity
  have hh' : |s| / N ≤ 1 := (div_le_one hN').2 hs
  have hlog : (1 - Real.log (2 * (|s| / N))) = 1 + Real.log (N / (2 * |s|)) := by
    rw [show (N : ℝ) / (2 * |s|) = (2 * (|s| / N))⁻¹ by field_simp, Real.log_inv]
    ring
  -- the two sides of the increment
  have hD : (0 < s → -(s * Real.log 2) ≤ N * D ∧ N * D ≤ s * (1 + Real.log (N / (2 * |s|)))) ∧
      (s < 0 → s * (1 + Real.log (N / (2 * |s|))) ≤ N * D ∧ N * D ≤ -(s * Real.log 2)) := by
    constructor <;> intro hpos
    · rw [abs_of_pos hpos] at hh hh' hlog ⊢
      have h1 := mul_le_mul_of_nonneg_left (lobachevsky_pi_add_sub_le x hh hh') hN'.le
      have h2 := mul_le_mul_of_nonneg_left (neg_le_lobachevsky_pi_add_sub x hh.le) hN'.le
      rw [hlog, ← mul_assoc, mul_div_cancel₀ _ hN'.ne'] at h1
      rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ hN'.ne'] at h2
      exact ⟨h2, h1⟩
    · rw [abs_of_neg hpos] at hh hh' hlog ⊢
      have h1 := mul_le_mul_of_nonneg_left (lobachevsky_pi_add_sub_le (x + s / N) hh hh') hN'.le
      have h2 := mul_le_mul_of_nonneg_left (neg_le_lobachevsky_pi_add_sub (x + s / N) hh.le) hN'.le
      rw [show x + s / N + -s / N = x by ring] at h1 h2
      rw [hlog, ← mul_assoc, mul_div_cancel₀ _ hN'.ne'] at h1
      rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ hN'.ne'] at h2
      simp only [D, mul_sub] at h1 h2 ⊢
      constructor <;> linarith
  have key : -(ε * (N * D)) ≤ if 0 ≤ ε * s then ε * s * Real.log 2
      else -(ε * s) * (1 + Real.log (N / (2 * |s|))) := by
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · obtain ⟨h1, h2⟩ := hD.2 hneg
      split_ifs with h
      · have hε : ε ≤ 0 := by by_contra! h'; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hε)]
      · have hε : 0 ≤ ε := by by_contra! h'; exact h (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left h1 hε]
    · obtain ⟨h1, h2⟩ := hD.1 hpos
      split_ifs with h
      · have hε : 0 ≤ ε := by by_contra! h'; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hε]
      · have hε : ε ≤ 0 := by by_contra! h'; exact h (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.2 hε)]
  simp only [D, mul_sub] at key
  linarith

/-- Half a step away from the ends of the range the first order remainder is at most `π / 20`. -/
theorem abs_re_qdilog_sub_lobachevsky_le {N : ℕ} (hN : 32 ≤ N) {t : ℝ}
    (h0 : 1 / (2 * (N : ℝ)) ≤ t) (h1 : t ≤ 1 - 1 / (2 * (N : ℝ))) :
    |(qdilog N (t : ℂ)).re - N * (lobachevsky (π * t) / π)| ≤ π / 20 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hl : 0 < 1 / (2 * (N : ℝ)) := by positivity
  have hre : (dilog (t : ℂ)).re = lobachevsky (π * t) / π := by
    rw [← re_dilog_real (hl.trans_le h0) (by linarith), dilog_half]
    simp
  have hsin : 1 ≤ N * Real.sin (π * t) := by
    have key : ∀ w : ℝ, 1 / (2 * (N : ℝ)) ≤ w → w ≤ 1 / 2 → 1 ≤ N * Real.sin (π * w) :=
      fun w hw hw' => by
        have h : 2 / π * (π * w) ≤ Real.sin (π * w) :=
          Real.mul_le_sin (mul_nonneg Real.pi_pos.le (hl.le.trans hw)) (by nlinarith [Real.pi_pos])
        rw [show 2 / π * (π * w) = 2 * w by field_simp] at h
        rw [div_le_iff₀ (by positivity)] at hw
        nlinarith
    rcases le_total t (1 / 2) with h | h
    · exact key t h0 h
    · rw [← Real.sin_pi_sub, show π - π * t = π * (1 - t) by ring]
      exact key _ (by linarith) (by linarith)
  have h := (abs_re_le_norm _).trans (norm_qdilog_sub_mul_dilog_le hN (t := (t : ℂ))
    (by simpa using hl.trans_le h0) (by rw [ofReal_re]; linarith))
  simp only [sub_re, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, zero_mul, sub_zero, hre,
    mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  refine h.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_)
  linarith

/-- **A symbol against Lobachevsky's function**: the exact endpoint and the first order
remainder. -/
theorem abs_log_norm_qPochhammer_sub_le {N m : ℕ} (hN : 32 ≤ N) (hm : m < N) :
    |Real.log ‖qPochhammer (root N) m‖ - Real.log N / 2 +
        N * (lobachevsky (π * ((2 * m + 1) / (2 * N))) / π)| ≤ π / 20 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set t : ℝ := (2 * (m : ℝ) + 1) / (2 * N) with ht
  have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
  have hend : (qdilog N (1 / (2 * N))).re = Real.log N / 2 := by
    rw [qdilog_endpoint (by omega)]
    simp [Complex.div_re, Complex.log_re]
  have hlog : Real.log ‖qPochhammer (root N) m‖ = Real.log N / 2 - (qdilog N (t : ℂ)).re := by
    rw [qPochhammer, root, prod_one_sub_eq hm, norm_exp, Real.log_exp, sub_re, hend,
      show (2 * (m : ℂ) + 1) / (2 * N) = (t : ℂ) by rw [ht]; push_cast; rfl]
  rw [hlog, show Real.log N / 2 - (qdilog N (t : ℂ)).re - Real.log N / 2 +
      N * (lobachevsky (π * t) / π) =
      -((qdilog N (t : ℂ)).re - N * (lobachevsky (π * t) / π)) by ring, abs_neg]
  refine abs_re_qdilog_sub_lobachevsky_le hN
    (div_le_div_of_nonneg_right (by linarith [m.cast_nonneg (α := ℝ)]) (by positivity)) ?_
  rw [ht, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
  linarith

variable {n : ℕ} {D : DilogData n}

/-- **A summand is at most the prefactor times the exponential of `N` times the real value at its
cell centre and of the costs of the symbols.** -/
theorem norm_summandAt_root_le {N : ℕ} (hN : 32 ≤ N)
    (hshift : ∀ j, |(D.term j).shift.re| ≤ N) {k : Fin n → ℤ} (hk : k ∈ D.indices N) :
    ‖summandAt D N k (root N)‖ ≤ ‖D.prefactor N‖ *
      Real.exp (N * D.realValue (cellCenter N k) + ∑ j, (D.term j).slack N) := by
  have hN0 : 0 < N := by omega
  have hpre : ‖D.prefactor N‖ = Real.exp (∑ j, ((D.term j).sign : ℝ) * (Real.log N / 2)) := by
    rw [DilogData.prefactor, norm_exp, ← sum_mul, qdilog_endpoint hN0, dilog_half, mul_re]
    simp [Complex.div_re, Complex.log_re]
  have hone : ‖root N‖ = 1 := (isPrimitiveRoot_root hN0.ne').norm'_eq_one hN0.ne'
  rw [summandAt, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one, hone, one_zpow,
    one_zpow, mul_one, mul_one, norm_prod, hpre, ← Real.exp_add,
    show (∑ j, ((D.term j).sign : ℝ) * (Real.log N / 2)) +
      (N * D.realValue (cellCenter N k) + ∑ j, (D.term j).slack N) =
      ∑ j, (((D.term j).sign : ℝ) * (Real.log N / 2) +
        (-(N * (((D.term j).sign : ℝ) *
          (lobachevsky (π * (D.term j).realArg (cellCenter N k)) / π))) +
          (D.term j).slack N)) by
      simp only [DilogData.realValue, sum_add_distrib, mul_neg, mul_sum, sum_neg_distrib],
    Real.exp_sum]
  refine prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
  obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hm] at h1
  have hmN : m < N := by omega
  rw [hm, Int.toNat_natCast, norm_zpow]
  have hpos : 0 < ‖qPochhammer (root N) m‖ :=
    norm_pos_iff.2 (prod_ne_zero_iff.2 fun r hr => sub_ne_zero.2
      ((isPrimitiveRoot_root hN0.ne').pow_ne_one_of_pos_of_lt r.succ_ne_zero
        (by have := mem_range.1 hr; omega)).symm)
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  have harg : (D.term j).realArg (cellCenter N k) + ((D.term j).shift).re / N =
      (2 * (m : ℝ) + 1) / (2 * N) := by
    have h := congrArg re ((D.term j).arg_cellCenter hN0 k)
    rw [DilogTerm.arg_complexPoint, hm,
      show (2 * ((m : ℤ) : ℂ) + 1) / (2 * N) = (((2 * (m : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by
        push_cast; ring] at h
    rw [ofReal_re] at h
    simpa [Complex.div_natCast_re] using h
  set ε : ℝ := ((D.term j).sign : ℝ)
  have hd := neg_sign_mul_lobachevsky_le hN0 ε ((D.term j).shift).re
    ((D.term j).realArg (cellCenter N k)) (hshift j)
  rw [harg] at hd
  have he := mul_le_mul_of_nonneg_left (abs_log_norm_qPochhammer_sub_le hN hmN) (abs_nonneg ε)
  rw [← abs_mul] at he
  have := le_abs_self (ε * (Real.log ‖qPochhammer (root N) m‖ - Real.log N / 2 +
        N * (lobachevsky (π * ((2 * m + 1) / (2 * N))) / π)))
  rw [DilogTerm.slack]
  linarith

end VolumeConjecture.ModularityAux

end
