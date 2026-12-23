import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerSum

/-!
# The sum of the twist knots

The invariant of a twist knot is a sum over three colours `c + i + j + 1 = N` with the weights
`1 / (S c * (S i * S j) ^ 2)`.  Its terms are values of the interpolated weights and their
derivatives in the outer colour.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.twistPhase`: the factor of the outer colour.
* `KashaevVolumeConjecture.TwistKnots.twistSum`: the sum.

## Main results

* `KashaevVolumeConjecture.TwistKnots.innerFun_lattice`: the terms of the sum.
* `KashaevVolumeConjecture.TwistKnots.exists_norm_innerFun_lattice_le`: the terms away from the
  saddle.
-/

noncomputable section

open Complex Set Filter Topology
open WRT.FigureEightAsymptotics (factor factorExponent sineProduct)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {B : ℝ} {N c i j : ℕ} {D E : ℂ}

/-- The weight of three colours. -/
def colourWeight (N c i j : ℕ) : ℝ :=
  (sineProduct (2 * N) c * (sineProduct (2 * N) i * sineProduct (2 * N) j) ^ 2)⁻¹

/-- The angles of the colours. -/
theorem angle_lattice (h : c + i + j + 1 = N) :
    (π : ℂ) / 2 + π * colour N c = π * (2 * c + 1) / ((2 * N : ℕ) : ℂ) ∧
      innerAngle N (colour N c) + π * ((2 * i + 1 - (N - c)) / (2 * N)) =
          π * (2 * i + 1) / ((2 * N : ℕ) : ℂ) ∧
        innerAngle N (colour N c) - π * ((2 * i + 1 - (N - c)) / (2 * N)) =
          π * (2 * j + 1) / ((2 * N : ℕ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : (c : ℂ) + i + j + 1 = N := by exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · rw [colour]
    push_cast
    field_simp
    ring
  · rw [innerAngle, colour]
    push_cast
    field_simp
    ring
  · rw [innerAngle, colour]
    push_cast
    field_simp
    linear_combination (-16 : ℂ) * hsum

/-- **The terms of the sum** are values of the interpolated weights. -/
theorem innerFun_lattice (h : c + i + j + 1 = N) (D E : ℂ) :
    innerFun N (colour N c) D E ((2 * i + 1 - (N - c)) / (2 * N)) =
      colourWeight N c i j * (D + π * E * (cotSum N i + cotSum N j - cotSum N c) -
        π * E * deriv (factorExponent (2 * N)) (π / (2 * N))) := by
  obtain ⟨h0, h1, h2⟩ := angle_lattice h
  have ht : innerTerm N (colour N c) ((2 * i + 1 - (N - c)) / (2 * N)) = colourWeight N c i j := by
    rw [innerTerm, h0, h1, h2, WRT.FigureEightAsymptotics.factor_lattice (by omega),
      WRT.FigureEightAsymptotics.factor_lattice (by omega),
      WRT.FigureEightAsymptotics.factor_lattice (by omega), colourWeight]
    push_cast
    rw [mul_inv, ← inv_pow, mul_inv]
  have hd : ∀ a < N, deriv (factorExponent (2 * N)) (π * (2 * a + 1) / ((2 * N : ℕ) : ℂ)) =
      deriv (factorExponent (2 * N)) (π / (2 * N)) - cotSum N a := fun a ha => by
    rw [← deriv_factorExponent_lattice ha]
    push_cast
    rfl
  rw [innerFun, innerDeriv, ht, h0, h1, h2, hd c (by omega), hd i (by omega), hd j (by omega)]
  ring

/-- **The terms away from the saddle.** -/
theorem exists_norm_innerFun_lattice_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ c i j : ℕ,
    c + i + j + 1 = N → ((6 / 25 : ℝ) ≤ |colour N c| ∨ (57 / 500 : ℝ) ≤ |((i : ℝ) - j) / (2 * N)|) →
      ∀ D E : ℂ, ‖innerFun N (colour N c) D E ((2 * i + 1 - (N - c)) / (2 * N))‖ ≤
        C * (N : ℝ) ^ 2 * (‖D‖ + ‖E‖) * Real.exp (N * tailRate) := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK0, hK⟩ := exists_norm_deriv_factorExponent_pi_div_le
  refine ⟨1 + π * (3 + K), by positivity, ?_⟩
  filter_upwards [hK, eventually_inv_sineProducts_le, eventually_ge_atTop 1] with
    N hKN hw hN c i j h hfar D E
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  have hw0 : 0 ≤ colourWeight N c i j := inv_nonneg.2 (mul_nonneg (sineProduct_pos (by omega)).le
    (sq_nonneg _))
  have hcot : ‖((cotSum N i : ℂ) + cotSum N j - cotSum N c)‖ ≤ 3 * (N : ℝ) ^ 2 := by
    have hb : ∀ a < N, ‖(cotSum N a : ℂ)‖ ≤ (N : ℝ) ^ 2 := fun a ha => by
      rw [norm_real]
      exact abs_cotSum_le ha
    refine (norm_sub_le_of_le (norm_add_le_of_le (hb i (by omega)) (hb j (by omega)))
      (hb c (by omega))).trans_eq ?_
    ring
  have hπE : ‖(π : ℂ) * E‖ = π * ‖E‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hsum : ‖D + π * E * (cotSum N i + cotSum N j - cotSum N c) -
      π * E * deriv (factorExponent (2 * N)) (π / (2 * N))‖ ≤
        (1 + π * (3 + K)) * (N : ℝ) ^ 2 * (‖D‖ + ‖E‖) := by
    have h1 := norm_sub_le_of_le (norm_add_le_of_le (le_refl ‖D‖) ((norm_mul_le (π * E) _).trans
      (mul_le_mul_of_nonneg_left hcot (norm_nonneg _)))) ((norm_mul_le (π * E) _).trans
      (mul_le_mul_of_nonneg_left hKN (norm_nonneg _)))
    rw [hπE] at h1
    have h2 : ‖D‖ ≤ (N : ℝ) ^ 2 * ‖D‖ := le_mul_of_one_le_left (norm_nonneg D) hN2
    have h3 : 0 ≤ π * (3 + K) * (N : ℝ) ^ 2 * ‖D‖ := by positivity
    have h4 : 0 ≤ (N : ℝ) ^ 2 * ‖E‖ := by positivity
    linarith
  rw [innerFun_lattice h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, mul_comm]
  exact mul_le_mul hsum (hw c i j h hfar) hw0 (by positivity)

/-- The factor of the outer colour. -/
def twistPhase (B : ℝ) (N : ℕ) (u : ℂ) : ℂ :=
  Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2)

/-- The derivative of the factor of the outer colour. -/
theorem hasDerivAt_twistPhase (B : ℝ) (N : ℕ) (u : ℂ) :
    HasDerivAt (twistPhase B N) (cexp (I * π * B * N * u ^ 2 / 2) *
      (2 * π * Complex.cos (2 * π * u) + I * π * B * N * u * Complex.sin (2 * π * u))) u := by
  have h1 : HasDerivAt (fun u : ℂ => Complex.sin (2 * π * u))
      (Complex.cos (2 * π * u) * (2 * π)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * π : ℂ)).csin
  have h2 : HasDerivAt (fun u : ℂ => cexp (I * π * B * N * u ^ 2 / 2))
      (cexp (I * π * B * N * u ^ 2 / 2) * (I * π * B * N * u)) u :=
    (((hasDerivAt_pow 2 u).const_mul (I * π * B * N)).div_const 2).cexp.congr_deriv
      (by push_cast; ring)
  exact (h1.mul h2).congr_deriv (by ring)

/-- The size of the factor of the outer colour. -/
theorem norm_twistPhase_le (B : ℝ) (hN : 1 ≤ N) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖twistPhase B N u‖ ≤ 1 ∧ ‖deriv (twistPhase B N) u‖ ≤ π * (2 + |B|) * N := by
  have hπ := Real.pi_pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : ‖cexp (I * π * B * N * (u : ℂ) ^ 2 / 2)‖ = 1 := by
    rw [show I * π * B * N * (u : ℂ) ^ 2 / 2 = ((π * B * N * u ^ 2 / 2 : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have hs : ‖Complex.sin (2 * π * (u : ℂ))‖ ≤ 1 := by
    rw [show 2 * π * (u : ℂ) = ((2 * π * u : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin, norm_real]
    exact Real.abs_sin_le_one _
  have hc : ‖Complex.cos (2 * π * (u : ℂ))‖ ≤ 1 := by
    rw [show 2 * π * (u : ℂ) = ((2 * π * u : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, norm_real]
    exact Real.abs_cos_le_one _
  refine ⟨by rw [twistPhase, norm_mul, he, mul_one]; exact hs, ?_⟩
  rw [(hasDerivAt_twistPhase B N u).deriv, norm_mul, he, one_mul]
  have h1 : ‖2 * π * Complex.cos (2 * π * (u : ℂ))‖ ≤ 2 * π := by
    rw [show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by simpa using hc)
  have h2 : ‖I * π * B * N * u * Complex.sin (2 * π * (u : ℂ))‖ ≤ π * |B| * N := by
    rw [show I * π * B * N * (u : ℂ) = ((π * B * N * u : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos hπ, abs_of_pos (by linarith : (0 : ℝ) < N)]
    refine (mul_le_of_le_one_right (by positivity) hs).trans ?_
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine (norm_add_le_of_le h1 h2).trans ?_
  nlinarith [mul_nonneg hπ.le (by linarith : (0 : ℝ) ≤ N - 1)]

/-- The factor of the outer colour is odd. -/
theorem twistPhase_neg (B : ℝ) (N : ℕ) (u : ℂ) : twistPhase B N (-u) = -twistPhase B N u := by
  rw [twistPhase, twistPhase, mul_neg, Complex.sin_neg, neg_sq, neg_mul]

/-- Its derivative is even. -/
theorem deriv_twistPhase_neg (B : ℝ) (N : ℕ) (u : ℂ) :
    deriv (twistPhase B N) (-u) = deriv (twistPhase B N) u := by
  rw [(hasDerivAt_twistPhase B N _).deriv, (hasDerivAt_twistPhase B N _).deriv, neg_sq, mul_neg,
    Complex.sin_neg, Complex.cos_neg]
  ring

/-- Reflected colours. -/
theorem colour_reflect {c : ℕ} (hc : c < N) : colour N (N - 1 - c) = -colour N c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h : ((N - 1 - c : ℕ) : ℝ) = N - 1 - c := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [colour, colour, h]
  field_simp
  ring

/-- **The sum of the twist knots.** -/
def twistSum (B : ℝ) (N : ℕ) : ℂ :=
  ∑ c ∈ Finset.range N, ∑ i ∈ Finset.range (N - c), colourWeight N c i (N - 1 - c - i) *
    (deriv (twistPhase B N) (colour N c) + π * twistPhase B N (colour N c) *
      (cotSum N i + cotSum N (N - 1 - c - i) - cotSum N c))

/-- The sum in terms of the interpolated weights. -/
theorem twistSum_eq (h : ∑ c ∈ Finset.range N, ∑ i ∈ Finset.range (N - c),
    colourWeight N c i (N - 1 - c - i) * twistPhase B N (colour N c) = 0) :
    twistSum B N = ∑ c ∈ Finset.range N, ∑ i ∈ Finset.range (N - c),
      innerFun N (colour N c) (deriv (twistPhase B N) (colour N c)) (twistPhase B N (colour N c))
        ((2 * i + 1 - (N - c)) / (2 * N)) := by
  have h1 := congrArg (· * (π * deriv (factorExponent (2 * N)) (π / (2 * N)))) h
  simp only [Finset.sum_mul, zero_mul] at h1
  rw [twistSum, ← sub_zero (∑ c ∈ _, _), ← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc' := Finset.mem_range.1 hc
  have hi' := Finset.mem_range.1 hi
  rw [innerFun_lattice (j := N - 1 - c - i) (by omega)]
  ring

end KashaevVolumeConjecture.TwistKnots
