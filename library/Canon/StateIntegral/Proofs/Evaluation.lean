import Canon.Lemmas.StateIntegral.AlgebraicTerms
import Canon.Lemmas.StateIntegral.Band
import Canon.StateIntegral.Statements

/-!
# The evaluation of a state integral at a rational point: proof

The band evaluation writes the integral as a sum over the saddles above the line `s Im w = -1/2`,
where no root of `g = 1` lies, and each saddle gives a coefficient times the exponential of a
rational multiple of a Rogers dilogarithm.
-/

open Complex MeasureTheory
open scoped Real

namespace StateIntegral

variable {A B M N : ℕ}

/-- The integrand at a saddle is a Rogers term. -/
theorem isRogersTerm_bandIntegrand (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {X : ℂ} (hX : |X.im| < 2 * π) (hg : gluingFunction A B (exp X) = 1) :
    IsRogersTerm A B M N (bandIntegrand A B M N X) := by
  have hg' : gluingFunction A B ((-1) ^ (M + N) * exp (bandArg M N X)) = 1 := by
    rwa [neg_one_pow_mul_exp_bandArg]
  rcases lt_or_ge 0 X.re with h | h
  · rw [bandIntegrand_eq_of_re_pos hM hN hMN h hX, mul_comm (A : ℂ) I]
    exact exists_rogersTerm_right hA hAB hM hN hMN (by rw [bandArg_re]; exact h.le) hg'
  · have h0 : X ≠ 0 := fun h0 =>
      ne_one_of_gluingFunction_eq_one (hA.trans hAB) hg (by rw [h0, exp_zero])
    rw [bandIntegrand_eq_of_re_nonpos hM hN hMN h hX h0, mul_comm (A : ℂ) I, leftExponent,
      phiQuadratic]
    exact exists_rogersTerm_left hA hAB hM hN hMN (by rwa [bandArg_re]) hg'

/-- A summand of the band evaluation is a Rogers term. -/
theorem isRogersTerm_saddle (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (P Q : ℤ) {w : ℂ} (hw : w ∈ saddles A B (ratS M N) (-(1 / 2))) :
    IsRogersTerm A B M N ((I * (ratS M N : ℂ))⁻¹ *
      (bandIntegrand A B M N (2 * π * ratS M N * w) * bandSum A B M N P Q (ratS M N) w /
        ((A : ℂ) + B * exp (2 * π * ratS M N * w) / (1 - exp (2 * π * ratS M N * w))))) := by
  obtain ⟨hg, h1, h2⟩ := hw
  have hX : |(2 * π * ratS M N * w : ℂ).im| < 2 * π := by
    rw [show (2 * π * ratS M N * w : ℂ).im = 2 * π * (ratS M N * w.im) by simp; ring, abs_mul,
      abs_of_pos Real.two_pi_pos]
    exact mul_lt_of_lt_one_right Real.two_pi_pos (abs_lt.2 ⟨by linarith, by linarith⟩)
  set z : ℂ := exp (2 * π * ratS M N * w) with hz
  have hxN : gluingFunction A B (exp (2 * π * ratS M N * w / N) ^ N) = 1 := by
    rwa [bandVar_pow hN]
  have hyM : gluingFunction A B (exp (2 * π * ratS M N * w / M) ^ M) = 1 := by
    rwa [bandVar_pow hM]
  have hz' : z ∈ coefficientField A B M N := by
    rw [hz, ← bandVar_pow hN]
    exact pow_mem (self_mem_coefficientField (Or.inl rfl) hxN) N
  have hI : I ∈ coefficientField A B M N := by
    rw [← exp_pi_div_two_mul_I]
    exact exp_mem_of_eq (exp_rat_pi_I_mem (1 / 2)) (by push_cast; ring)
  have hs : (ratS M N : ℂ) ∈ coefficientField A B M N :=
    mem_coefficientField_of_sq_eq_intCast (k := (M : ℤ) * N)
      (by rw [sq, ← ofReal_mul, ratS_mul_self]; push_cast; ring)
  have hc : (I * (ratS M N : ℂ))⁻¹ * (bandSum A B M N P Q (ratS M N) w /
      ((A : ℂ) + B * z / (1 - z))) ∈ coefficientField A B M N :=
    mul_mem (inv_mem (mul_mem hI hs)) (div_mem (stateSum_mem hxN hyM)
      (add_mem (natCast_mem _ A) (div_mem (mul_mem (natCast_mem _ B) hz')
        (sub_mem (one_mem _) hz'))))
  convert (isRogersTerm_bandIntegrand hA hAB hM hN hMN hX hg).mul_left hc using 1
  ring

/-- The state integral at `b = √(M / N)` is a finite sum of algebraic coefficients times
exponentials of rational combinations of Rogers dilogarithms.

Route: the proof of Garoufalidis and Kashaev. Their main lemma on integrals of quasi-periodic
functions is `StateIntegral.integral_eq_finsum_saddles`, which evaluates the integral in a band of
height `1 / √(MN)` (`StateIntegral.value_eq_finsum_saddles`) by the residue theorem on a strip
(`Complex.integral_sub_eq_sum_residues`), from the functional equation of the integrand
(`StateIntegral.bandIntegrand_add_two_pi_I`) and its decay, which they prove in an appendix
(`StateIntegral.exists_bound_bandIntegrand`); the band is the one with lower edge `s Im w = -1/2`,
on which no root of `g = 1` lies. Departure: their lemma that writes an integral as the difference
of two contours is not needed, as the state sum has the shift `StateIntegral.stateSum_shift`, nor
that it is the same for all `P` and `Q`. The quantum dilogarithm at the saddles is their evaluation
at `b ^ 2 = M / N` (`StateIntegral.faddeevPhi_eq_exp_closedExponent`), carried to the left half of
the band by the inversion formula (`StateIntegral.faddeevPhi_mul_neg`), and
`StateIntegral.exists_evaluation_form` brings the sum to the stated form. -/
theorem value_rational_proved (A B : ℕ) (hA : 0 < A) (hAB : A < B) (M N : ℕ) (hM : 0 < M)
    (hN : 0 < N) (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    ∃ (m n : ℕ) (c : Fin m → ℂ) (z : Fin m → Fin n → ℂ) (r : Fin m → Fin n → ℚ),
      (∀ j, IsAlgebraic ℚ (c j) ∧
        c j ∈ Subfield.closure
          ({y | ∃ x : ℂ, gluingFunction A B (x ^ N) = 1 ∧
              (y = cyclicDilog N x (rootOfUnity 1 N) ∨
                ∃ k : ℕ, y = Ring.qPochhammer x (rootOfUnity 1 N) k)} ∪
            {y | ∃ x : ℂ, gluingFunction A B (x ^ M) = 1 ∧
              (y = cyclicDilog M x (rootOfUnity 1 M) ∨
                ∃ k : ℕ, y = Ring.qPochhammer x (rootOfUnity 1 M) k)} ∪
            {y | ∃ w : ℂ, gluingFunction A B w = 1 ∧
              (y ^ (4 * M * N) = w ∨ y ^ (4 * M * N) = 1 - w)} ∪
            {y | (∃ k : ℕ, 0 < k ∧ y ^ k = 1) ∨ ∃ k : ℤ, y ^ 2 = (k : ℂ)})) ∧
      (∀ j l, IsAlgebraic ℚ (z j l) ∧ z j l ∈ slitPlane ∧ 1 - z j l ∈ slitPlane) ∧
      ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand A B b ε) ∧
          value A B b ε = ∑ j, c j *
            exp (I / (2 * Real.pi * M * N) * ∑ l, (r j l : ℂ) *
              (rogersDilogAt (z j l) (log (z j l)) + (Real.pi : ℂ) ^ 2 / 6)) := by
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : ℤ, (M : ℤ) * P + N * Q = 1 :=
    ⟨Nat.gcdA M N, Nat.gcdB M N, by rw [← Nat.gcd_eq_gcd_ab, hMN.gcd_eq_one, Nat.cast_one]⟩
  have hfin := finite_saddles (A := A) (B := B) (h := -(1 / 2)) hA hAB (ratS_pos hM hN).ne'
  refine exists_evaluation_form hA hAB hM hN hfin.toFinset _
    (fun w hw => isRogersTerm_saddle hA hAB hM hN hMN P Q (hfin.mem_toFinset.1 hw))
    fun ε h1 h2 => ?_
  rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact value_eq_finsum_saddles hA hAB hM hN hMN hPQ (by norm_num) (by norm_num)
    (fun w hw => gluingFunction_ne_one_of_im_eq hA hAB hw) h1 h2

end StateIntegral
