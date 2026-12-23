import Canon.Lemmas.StateIntegral.FigureEightGenericBand
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.Lemmas.StateIntegral.InversionPlane
import Canon.StateIntegral.Statements

/-!
# The state integral of the figure-eight knot at rational points: proofs
-/

noncomputable section

open Complex MeasureTheory

-- The statements are elaborated with the instances of `ℂ` that come from `NormedField`.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace StateIntegral

/-- The state integral `I_{1,2}` at a rational point, in every generic band.

Route: the lemma on integrals of quasi-periodic functions of Garoufalidis and Kashaev is
`StateIntegral.integral_eq_finsum_saddles`, applied in one band and moved to any generic band by the
periodicity of the summands (`StateIntegral.finsum_saddles_eq_finsum_saddles`). In it the integral
becomes a difference over two parallel lines by `StateIntegral.stateSum_shift`, in place of their
first lemma, and the residue theorem is `Complex.integral_sub_eq_sum_residues`. Their evaluation of
the quantum dilogarithm is `StateIntegral.bandPhi_eq_exp_leftExponent`, written with cyclic
dilogarithms in `StateIntegral.exp_leftExponent_eq`, and their lemma on the independence of `P` and
`Q` is `StateIntegral.stateSum_independent`. The first two give the value of the integral
(`StateIntegral.value_eq_finsum_rogers`, `StateIntegral.value_one_two_eq_of_generic`); next to the
real axis the branch factor is 1 (`StateIntegral.two_mul_log_one_sub_saddle`). The inversion formula
is `StateIntegral.faddeevPhi_mul_neg'`. -/
theorem value_one_two_rational_proved (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    V = Hyperbolic.figureEightVolume 0 ∧
    (∀ β : ℝ, 0 < β →
      faddeevPhi β 0 = exp (Real.pi * I * ((β : ℂ) ^ 2 + ((β : ℂ) ^ 2)⁻¹) / 24) ∧
      (∀ x : ℂ, |x.im| < (β + β⁻¹) / 2 ∨ faddeevPhi β x * faddeevPhi β (-x) ≠ 0 →
        faddeevPhi β x * faddeevPhi β (-x) =
          faddeevPhi β 0 ^ 2 * exp (Real.pi * I * x ^ 2)) ∧
      ∀ ε ε' : ℝ, 0 < ε → ε < (β + β⁻¹) / 2 → 0 < ε' → ε' < (β + β⁻¹) / 2 →
        Integrable (integrand 1 2 β ε) ∧ value 1 2 β ε = value 1 2 β ε') ∧
    (∀ P Q P' Q' : ℤ, (M : ℤ) * P + N * Q = 1 → (M : ℤ) * P' + N * Q' = 1 →
      ∀ x y : ℂ, x ^ N = y ^ M → x ^ N ≠ 1 →
        stateSum 1 2 M N P Q x y = stateSum 1 2 M N P' Q' x y ∧
        (M = 1 → stateSum 1 2 M N P Q x y =
          ∑ k ∈ Finset.range N, summand 1 2 x (rootOfUnity 1 N) k)) ∧
    (∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
      (∀ w : ℂ, gluingFunction 1 2 (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) →
      (saddles 1 2 s h).Finite ∧
      (∀ w ∈ saddles 1 2 s h,
        exp (2 * Real.pi * s * w) ∈
            ({exp (Real.pi * I / 3), exp (-Real.pi * I / 3)} : Set ℂ) ∧
          exp (2 * Real.pi * b * w) ^ N = exp (2 * Real.pi * s * w) ∧
          exp (2 * Real.pi * w / b) ^ M = exp (2 * Real.pi * s * w)) ∧
      ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 → ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand 1 2 b ε) ∧
        value 1 2 b ε =
          exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
            (s : ℂ)⁻¹ *
            ∑ᶠ w ∈ saddles 1 2 s h,
              let z : ℂ := exp (2 * Real.pi * s * w)
              let θp : ℂ := exp (2 * Real.pi * b * w)
              let θm : ℂ := exp (2 * Real.pi * w / b)
              exp (I * rogersDilogAt z (2 * Real.pi * s * w) / (Real.pi * M * N)) *
                  (1 - z) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) *
                  exp ((2 * Real.pi * s * w - Real.pi * I - 2 * log (1 - z)) *
                    (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) /
                ((1 + 2 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 2 *
                  cyclicDilogFull M θm (rootOfUnity N M) ^ 2) *
                stateSum 1 2 M N P Q θp θm) ∧
    ∀ h : ℝ, -(1 / 6 : ℝ) < h → h < 0 →
      (∀ w : ℂ, gluingFunction 1 2 (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) ∧
      (∀ w ∈ saddles 1 2 s h,
        2 * log (1 - exp (2 * Real.pi * s * w)) = 2 * Real.pi * s * w - Real.pi * I) ∧
      saddles 1 2 1 h = {I / 6, 5 * I / 6} ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → value 1 2 1 ε =
        exp (Real.pi * I / 6) *
          (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) := by
  intro b s V
  have hb : 0 < b := ratB_pos hM hN
  refine ⟨two_mul_im_dilog_eq_figureEightVolume, fun β hβ => ⟨faddeevPhi_zero hβ,
    fun x hx => hx.elim (faddeevPhi_mul_neg' hβ) (faddeevPhi_mul_neg_of_ne_zero hβ),
    fun ε ε' h0 h1 h0' h1' =>
      ⟨integrable_integrand one_pos one_lt_two hβ h0 h1,
        value_eq_value one_pos one_lt_two hβ h0 h1 h0' h1'⟩⟩, ?_,
    fun h _ _ hgen => ⟨finite_saddles one_pos one_lt_two (ratS_pos hM hN).ne',
      fun w hw => saddles_one_two_pow hM hN hw, fun P Q hPQ ε hε hε' =>
        ⟨integrable_integrand one_pos one_lt_two hb hε hε',
          value_one_two_eq_of_generic hM hN hMN hPQ hgen hε hε'⟩⟩,
    fun h h0 h1 => ⟨fun w hw => im_sub_ne_intCast_of_mem_Ioo h0 h1 hw,
      fun w hw => two_mul_log_one_sub_saddle (ratS_pos hM hN) h0 h1 hw, ?_,
      fun ε hε hε' => value_one_two_one ε hε hε'⟩⟩
  · intro P Q P' Q' hPQ hPQ' x y hxy hx1
    refine ⟨stateSum_independent one_pos hM hN hMN hPQ hPQ' hxy hx1, ?_⟩
    rintro rfl
    exact stateSum_of_M_eq_one one_pos hN (by simpa using hPQ) (by simpa using hxy) hx1
  · simpa using saddles_one_two one_pos h0 h1

/-- The state integral of the figure-eight knot at a rational point.

Route: the value of `I_{1,2}` at a rational point, the main theorem of Garoufalidis and Kashaev, is
`StateIntegral.value_one_two_eq`; beneath it their lemma on integrals of quasi-periodic functions is
`StateIntegral.integral_eq_finsum_saddles`, with the residue theorem
`Complex.integral_sub_eq_sum_residues`, and their evaluation of the quantum dilogarithm is
`StateIntegral.bandPhi_eq_exp_leftExponent`. That the integrand is quasi-periodic is
`StateIntegral.bandIntegrand_add_two_pi_I`, read off this evaluation and not, as there, from the
functional equation of the quantum dilogarithm. The inversion formula
`StateIntegral.faddeevPhi_mul_neg` relates the two integrands
(`StateIntegral.dilogRatioIntegral_eq`), and the two saddle summands become sums over roots in
`StateIntegral.saddleSum_eq_rootSums`. That `V` is the volume is
`Complex.two_mul_im_dilog_eq_figureEightVolume`. -/
theorem dilogRatioIntegral_rational_proved (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    let ζN : ℂ := exp (-2 * Real.pi * I * M / N)
    let ζM : ℂ := exp (-2 * Real.pi * I * N / M)
    let ωp : ℂ := exp (Real.pi * I / 3)
    let ωm : ℂ := exp (-Real.pi * I / 3)
    V = Hyperbolic.figureEightVolume 0 ∧ 2.02988 < V ∧ V < 2.02989 ∧
    (∀ ω ∈ ({ωp, ωm} : Set ℂ), ∀ x : ℂ,
      (x ^ N = ω → ∀ j : ℕ, 0 < j → j < N → 1 - ζN ^ j * x ≠ 0) ∧
        (x ^ M = ω → ∀ j : ℕ, 0 < j → j < M → 1 - ζM ^ j * x ≠ 0)) ∧
    (∀ x : ℂ, |x.im| < (b + b⁻¹) / 2 ∨ faddeevPhi b x * faddeevPhi b (-x) ≠ 0 →
      faddeevPhi b x * faddeevPhi b (-x) =
        exp (Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) *
          exp (Real.pi * I * x ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
      Integrable (dilogRatioIntegrand b ε) ∧
      dilogRatioIntegral b ε =
        exp (-(Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) * value 1 2 b ε ∧
      dilogRatioIntegral b ε = ((((3 : ℝ) * M * N).sqrt)⁻¹ *
        (Real.exp (V / (2 * Real.pi * M * N)) * sumNormSqCyclicDilog N ωm ζN *
            sumNormSqCyclicDilog M ωm ζM -
          Real.exp (-(V / (2 * Real.pi * M * N))) * sumNormSqCyclicDilog N ωp ζN *
            sumNormSqCyclicDilog M ωp ζM) : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → dilogRatioIntegral 1 ε =
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) := by
  intro b V ζN ζM ωp ωm
  have hb : 0 < b := ratB_pos hM hN
  have hV : V = Hyperbolic.figureEightVolume 0 := two_mul_im_dilog_eq_figureEightVolume
  obtain ⟨hlo, hhi⟩ := Hyperbolic.figureEightVolume_zero_bounds
  refine ⟨hV, hV ▸ hlo, hV ▸ hhi, fun ω hω x =>
    ⟨fun hx j _ _ => one_sub_exp_pow_mul_ne_zero hN hω hx j,
      fun hx j _ _ => one_sub_exp_pow_mul_ne_zero hM hω hx j⟩,
    fun x hx => ?_, fun ε hε hε' => ?_, fun ε hε hε' => ?_⟩
  · rcases hx with hx | hx
    · exact faddeevPhi_mul_neg hb hx
    · rw [faddeevPhi_mul_neg_of_ne_zero hb hx, faddeevPhi_zero hb, ← exp_nat_mul]
      push_cast
      ring_nf
  · refine ⟨integrable_dilogRatioIntegrand hb hε hε', dilogRatioIntegral_eq hb hε hε', ?_⟩
    obtain ⟨P, Q, hPQ⟩ : ∃ P Q : ℤ, (M : ℤ) * P + N * Q = 1 := by
      obtain ⟨a, c, h⟩ := (Nat.isCoprime_iff_coprime.2 hMN)
      exact ⟨a, c, by linear_combination h⟩
    rw [dilogRatioIntegral_eq hb hε hε', value_one_two_eq M N hM hN hMN
      (h := -(1 / 12)) (by norm_num) (by norm_num) hPQ hε hε']
    exact saddleSum_eq_rootSums hM hN hMN hPQ (by norm_num) (by norm_num)
  · exact dilogRatioIntegral_one ε hε hε'

end StateIntegral

end
