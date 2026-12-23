import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers

/-!
# The exponential rate for the knot `5₂` as a sum of Rogers values

Kashaev's sum for `5₂` grows like `exp (N ς)`, `ς = potential t₀ u₀ - 3πi/8` at a saddle. With
`q = exp (-πi t₀)`, the three tetrahedra of `Canon.FiveTwo.gluing q` have the cross ratios
`q⁻²` once and, with the other orientation, `-q⁻³` twice; the logarithms of the determinants of
their vertices flatten the first at `0` and the second at `p = 1`, and `2π i ς` is the sum of
their extended Rogers values.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.two_mul_snd`
* `VolumeConjecture.Expansion.FiveTwo.two_pi_I_mul_rate`
-/

noncomputable section

open Complex RogersSheets
open scoped Real

open Canon.FiveTwo (IsSaddle potential logTerm)

namespace VolumeConjecture.Expansion.FiveTwo

variable {t₀ u₀ : ℂ}

/-- At a saddle `2 u = 3 t + 1`. -/
theorem two_mul_snd (hs : IsSaddle t₀ u₀) : 2 * u₀ = 3 * t₀ + 1 := by
  obtain ⟨hu, hu'⟩ := hs.re_snd
  obtain ⟨ht, ht'⟩ := hs.re_fst
  have h₁ := congrArg exp hs.logTerm_snd
  rw [logTerm, exp_log (slitPlane_ne_zero (Canon.QuantumDilog.one_sub_exp_mem_slitPlane _
    (by linarith) (by linarith)))] at h₁
  have hE : exp (2 * π * I * u₀) = exp (3 * (π * I * t₀) + π * I) := by
    rw [exp_add, exp_pi_mul_I, show (3 : ℂ) * (π * I * t₀) = ((3 : ℕ) : ℂ) * (π * I * t₀) by
      norm_num, exp_nat_mul]
    linear_combination hs.cube_root - h₁
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hE
  have hn' : 2 * u₀ = 3 * t₀ + 1 + 2 * n :=
    mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
      (by linear_combination hn)
  have hre := congrArg re hn'
  simp at hre
  have hlo : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have hhi : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  rw [show n = 0 by omega] at hn'
  simpa using hn'

/-- At a saddle `2π i` times the exponential rate is the sum over the three tetrahedra of the
extended Rogers values of the flattenings given by the determinants of their vertices. -/
theorem two_pi_I_mul_rate (hs : IsSaddle t₀ u₀) :
    2 * π * I * (potential t₀ u₀ - 3 * π * I / 8) =
      principal (exp (-(π * I * t₀)) ^ (-2 : ℤ)) -
        2 * (principal (-exp (-(π * I * t₀)) ^ (-3 : ℤ)) +
          π * I / 2 * log (1 - -exp (-(π * I * t₀)) ^ (-3 : ℤ))) := by
  obtain ⟨hu, hu'⟩ := hs.re_snd
  obtain ⟨ht, ht'⟩ := hs.re_fst
  have hπ := Real.pi_pos
  set w := exp (π * I * t₀) with hw
  set E := exp (2 * π * I * u₀) with hE
  have hq2 : exp (-(π * I * t₀)) ^ (-2 : ℤ) = exp (2 * π * I * t₀) := by
    rw [← exp_int_mul]; congr 1; push_cast; ring
  have h₁ := congrArg exp hs.logTerm_snd
  rw [logTerm, exp_log (slitPlane_ne_zero (Canon.QuantumDilog.one_sub_exp_mem_slitPlane _
    (by linarith) (by linarith))), ← hw, ← hE] at h₁
  have hwE : E = 1 - w := by linear_combination -h₁
  have hq3 : -exp (-(π * I * t₀)) ^ (-3 : ℤ) = E := by
    rw [hE, show 2 * (π : ℂ) * I * u₀ = ((-3 : ℤ) : ℂ) * -(π * I * t₀) + π * I by
      push_cast; linear_combination (π : ℂ) * I * two_mul_snd hs, exp_add, exp_pi_mul_I,
      exp_int_mul]
    ring
  have hlt : log (exp (2 * π * I * t₀)) = 2 * π * I * t₀ :=
    log_exp (by simp; nlinarith) (by simp; nlinarith)
  have hl1 : log (1 - exp (2 * π * I * t₀)) = -(π * I * t₀) := by
    have hc := hs.cube_root
    rw [← hw] at hc
    have e : 1 - exp (2 * π * I * t₀) = exp (-(π * I * t₀)) := by
      rw [show 2 * (π : ℂ) * I * t₀ = π * I * t₀ + π * I * t₀ by ring, exp_add, exp_neg, ← hw]
      exact (inv_eq_of_mul_eq_one_left (by linear_combination -hc)).symm
    rw [e, log_exp (by simp; nlinarith) (by simp; nlinarith)]
  have hlE : log E = 2 * π * I * (u₀ - 1) := by
    rw [hE, show exp (2 * π * I * u₀) = exp (2 * π * I * (u₀ - 1)) by
      rw [mul_sub, mul_one, exp_sub, exp_two_pi_mul_I, div_one],
      log_exp (by simp; nlinarith) (by simp; nlinarith)]
  have hlw : log (1 - E) = π * I * t₀ := hs.logTerm_snd
  have hd := dilog_add_dilog_one_sub (t := t₀) (by linarith) (by linarith)
  have du := two_pi_I_mul_dilog (t := u₀) (by linarith) (by linarith)
  have dt := two_pi_I_mul_dilog (t := t₀) (by linarith) (by linarith)
  rw [hq2, hq3, principal, principal, hlt, hl1, hlE, hlw, potential, dilog_half, hE, ← du, ← dt]
  linear_combination (-(2 * π * I)) * hd + (π : ℂ) ^ 2 * t₀ * two_mul_snd hs +
    ((π : ℂ) ^ 2 * (3 * t₀ ^ 2 - 2 * t₀ * u₀ + t₀ - 1 / 6)) * I_sq

end VolumeConjecture.Expansion.FiveTwo
