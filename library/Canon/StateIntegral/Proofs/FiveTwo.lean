import Canon.Lemmas.StateIntegral.FiveTwoSummand
import Canon.Lemmas.StateIntegral.GenericBandEvaluation
import Canon.Lemmas.StateIntegral.ResidueSum
import Canon.StateIntegral.Statements

/-!
# The state integral of the knot 5₂ at rational points

Garoufalidis and Kashaev evaluate the state integral of the knot `5₂` at `b = √(M/N)` by a sum over
the solutions of `z ^ 2 = (1 - z) ^ 3` in a band. Read with principal logarithms the printed sum,
which is the statement `StateIntegral.value_two_three_rational`, is not the integral: see
`StateIntegral.value_two_three_rational_refuted`. Here the formula is proved with the factor that
each term lacks in print.

## Main results

* `StateIntegral.value_two_three_eq_finsum_saddles`: the evaluation.
-/

noncomputable section

open Complex MeasureTheory

-- The statements are elaborated with the instances of `ℂ` that come from `NormedField`.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace StateIntegral

/-- **The state integral of the knot 5₂ at a rational point**, with principal logarithms. Each term
of the printed sum is multiplied by `exp (2πim (1 + 2 (M + N) - 2isw) / (4MN))`, the last factor of
the integrand in the printed proof, where `2πim = 2 (2πsw - πi) - 3 log (1 - z)`.

Route: the lemma on integrals of quasi-periodic functions of Garoufalidis and Kashaev is
`StateIntegral.integral_eq_finsum_saddles`, applied in one band and moved to the band of the given
height by the periodicity of the summands (`StateIntegral.finsum_saddles_eq_finsum_saddles`). Their
evaluation of the quantum dilogarithm is `StateIntegral.bandPhi_eq_exp_leftExponent`, written with
cyclic dilogarithms in `StateIntegral.exp_leftExponent_eq` and continued to the cut plane in
`StateIntegral.bandIntegrand_eq_leftIntegrand`. Their lemma on the independence of `P` and `Q` is
not needed, as both are given. Keeping principal logarithms gives each summand its branch factor. -/
theorem value_two_three_eq_finsum_saddles (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    (∀ β : ℝ, 0 < β → ∀ ε ε' : ℝ, 0 < ε → ε < (β + β⁻¹) / 2 → 0 < ε' → ε' < (β + β⁻¹) / 2 →
      Integrable (integrand 2 3 β ε) ∧ value 2 3 β ε = value 2 3 β ε') ∧
    ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 →
      ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
        (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * s * w)) = 1 →
          ∀ k : ℤ, s * w.im - h ≠ k) →
        (saddles 2 3 s h).Finite ∧
        (∀ w ∈ saddles 2 3 s h,
          (∃ m : ℤ, 2 * (2 * Real.pi * s * w - Real.pi * I) -
            3 * log (1 - exp (2 * Real.pi * s * w)) = 2 * Real.pi * I * m) ∧
          let θp : ℂ := exp (2 * Real.pi * b * w)
          let θm : ℂ := exp (2 * Real.pi * w / b)
          let qp : ℂ := rootOfUnity M N
          let qm : ℂ := rootOfUnity N M
          stateSum 2 3 M N P Q θp θm =
            ∑ k ∈ Finset.range (M * N),
              let i : ℕ := ((k * P) % (N : ℤ)).toNat
              let j : ℕ := ((k * Q) % (M : ℤ)).toNat
              qp ^ (i * (i + 1)) * θp ^ (2 * i) / (∏ l ∈ Finset.Icc 1 i, (1 - qp ^ l * θp) ^ 3) *
                (qm ^ (j * (j + 1)) * θm ^ (2 * j) /
                  ∏ l ∈ Finset.Icc 1 j, (1 - qm ^ l * θm) ^ 3)) ∧
        ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
          value 2 3 b ε =
            exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
              (s : ℂ)⁻¹ *
              ∑ᶠ w ∈ saddles 2 3 s h,
                let z : ℂ := exp (2 * Real.pi * s * w)
                let θp : ℂ := exp (2 * Real.pi * b * w)
                let θm : ℂ := exp (2 * Real.pi * w / b)
                exp (3 * I * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
                    exp (3 * (2 * (M : ℂ) + 1) * (2 * N + 1) / (4 * M * N) * log (1 - z)) *
                    exp ((2 * (2 * Real.pi * s * w - Real.pi * I) - 3 * log (1 - z)) *
                      (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) *
                    stateSum 2 3 M N P Q θp θm /
                  ((2 + 3 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 3 *
                    cyclicDilogFull M θm (rootOfUnity N M) ^ 3) := by
  intro b s
  have hs : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
  have hsq : (s : ℂ) * s = M * N := by
    rw [← ofReal_mul, show s * s = _ from ratS_mul_self M N]; push_cast; rfl
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hb : (b : ℂ) = s / N := by
    rw [show b = (M : ℝ) / s from ratB_eq_div hM hN, ofReal_div, ofReal_natCast,
      div_eq_div_iff hs hN', hsq]
  have hb' : (b : ℂ)⁻¹ = s / M := by rw [hb]; field_simp; linear_combination -hsq
  refine ⟨fun β hβ ε ε' h0 h1 h0' h1' =>
    ⟨integrable_integrand two_pos (by norm_num) hβ h0 h1,
      value_eq_value two_pos (by norm_num) hβ h0 h1 h0' h1'⟩,
    fun P Q hPQ h _ _ hgen => ⟨finite_saddles two_pos (by norm_num) (ratS_pos hM hN).ne',
      fun w hw => ?_, fun ε hε hε' => ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · refine exp_eq_one_iff.1 ?_ |>.imp fun m hm => hm.trans (by ring)
      have hg : (-exp (2 * Real.pi * s * w)) ^ 2 / (1 - exp (2 * Real.pi * s * w)) ^ 3 = 1 := hw.1
      have h1 : 1 - exp (2 * Real.pi * s * w) ≠ 0 := fun h1 => by simp [h1] at hg
      generalize 2 * (Real.pi : ℂ) * s * w = X at *
      rw [div_eq_one_iff_eq (pow_ne_zero 3 h1)] at hg
      rw [exp_sub, show (3 : ℂ) * log (1 - exp X) = (3 : ℕ) * log (1 - exp X) by norm_num,
        exp_nat_mul, exp_log h1, show (2 : ℂ) * (X - Real.pi * I) = (2 : ℕ) * (X - Real.pi * I) by
          norm_num, exp_nat_mul, exp_sub, exp_pi_mul_I, div_neg, div_one, hg,
        div_self (pow_ne_zero 3 h1)]
    intro θp θm qp qm
    simp only [θp, θm, qp, qm]
    have eb : 2 * (Real.pi : ℂ) * b * w = 2 * Real.pi * s * w / N := by rw [hb]; ring
    have eb' : 2 * (Real.pi : ℂ) * w / b = 2 * Real.pi * s * w / M := by
      rw [div_eq_mul_inv, hb']; ring
    rw [eb, eb', stateSum_eq_sum_residues two_pos (by norm_num) hM hN hMN
      ((bandVar_pow hN w).trans (bandVar_pow hM w).symm) (by rw [bandVar_pow hN w]; exact hw.1)]
    refine Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_
    · conv_lhs => rw [← Int.toNat_of_nonneg (Int.emod_nonneg ((k : ℤ) * P)
        (Int.natCast_ne_zero.2 hN.ne'))]
      exact summand_two_three_natCast _ _ _
    · conv_lhs => rw [← Int.toNat_of_nonneg (Int.emod_nonneg ((k : ℤ) * Q)
        (Int.natCast_ne_zero.2 hM.ne'))]
      exact summand_two_three_natCast _ _ _
  rw [show value 2 3 b ε = _ from value_eq_finsum_rogers two_pos (by norm_num) (by decide) hM hN
    hMN hPQ hgen hε hε']
  rw [show ratS M N = s from rfl]
  refine congrArg₂ (· * ·) (by norm_num) (finsum_congr fun w => finsum_congr fun _ => ?_)
  simp only []
  rw [show 2 * (Real.pi : ℂ) * b * w = 2 * Real.pi * s * w / N by rw [hb]; ring,
    show 2 * (Real.pi : ℂ) * w / b = 2 * Real.pi * s * w / M by rw [div_eq_mul_inv, hb']; ring]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize hX : 2 * (Real.pi : ℂ) * s * w = X
  have harg : -((3 * log (1 - exp X) - 2 * (X - I * Real.pi)) / (2 * Real.pi * I)) *
      (X + I * Real.pi * (2 * ((M : ℂ) + N) + 1)) / (2 * M * N) =
      (2 * (X - Real.pi * I) - 3 * log (1 - exp X)) *
        (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N) := by
    generalize log (1 - exp X) = l
    rw [← hX]
    field_simp
    ring_nf
    linear_combination (-16 * Real.pi * s * w * I + 32 * Real.pi * (s : ℂ) ^ 2 * w ^ 2 -
      24 * s * w * l) * I_sq
  push_cast
  rw [harg]
  ring_nf

end StateIntegral

end
