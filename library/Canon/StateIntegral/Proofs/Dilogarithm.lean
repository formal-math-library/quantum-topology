import Canon.Lemmas.StateIntegral.RationalPhi
import Canon.StateIntegral.Statements

/-!
# The quantum dilogarithm at a rational point: proof
-/

noncomputable section

open Complex

namespace StateIntegral

/-- The quantum dilogarithm at `b = √(M / N)` in closed form on the right half of its strip.

Route: Garoufalidis and Kashaev, *Evaluation of state integrals at rational points*, proof of
Theorem 1.9: the logarithmic derivative is a finite sum of residues.
`StateIntegral.one_sub_mul_integral_sinhPairKernel` shows this for the kernel at hand, in place of
their lemma on integrals of quasi-periodic functions, and their lemma on sums over a root of unity,
`StateIntegral.two_div_mul_sum_pow_div_one_sub_pow`, turns the residues into the logarithmic
derivatives of the cyclic dilogarithms.  The constant comes from the limit at minus infinity
(`StateIntegral.tendsto_ratExponent_neg`) and the inversion formula
(`StateIntegral.integral_phiKernel_add_neg`). -/
theorem faddeevPhi_rational_proved (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (x : ℂ)
    (hx : 0 < x.re) (hx' : |x.im| < Real.pi * (M + N)) :
    let b : ℝ := √((M : ℝ) / N)
    let z : ℂ := x / (2 * Real.pi * √((M : ℝ) * N))
    let v : ℂ := (-1) ^ (M + N) * exp (-x)
    let yM : ℂ := -exp (Real.pi * I * N / M) * exp (-x / M)
    let yN : ℂ := -exp (Real.pi * I * M / N) * exp (-x / N)
    |z.im| < (b + b⁻¹) / 2 ∧ ‖v‖ < 1 ∧ ‖yM‖ < 1 ∧ ‖yN‖ < 1 ∧
      faddeevPhi b z =
        exp (Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
            I * x ^ 2 / (4 * Real.pi * M * N) +
            I / (2 * Real.pi * M * N) * (x * log (1 - v) - dilog v)) *
          (1 - v) ^ (((M : ℂ) + N) / (2 * M * N) - 1) *
          cyclicDilog M yM (rootOfUnity N M) * cyclicDilog N yN (rootOfUnity M N) := by
  intro b z v yM yN
  refine ⟨abs_ratPoint_im_lt hM hN hx', norm_dualVar_lt_one hx, norm_rootVar_lt_one hM hx,
    norm_rootVar_lt_one hN hx, ?_⟩
  exact (faddeevPhi_eq_exp_closedExponent hM hN hMN hx hx').trans (exp_closedExponent hM hN hx)

end StateIntegral

end
