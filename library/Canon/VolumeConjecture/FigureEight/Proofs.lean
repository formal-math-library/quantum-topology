import Canon.VolumeConjecture.FigureEight.Statements
import Canon.Lemmas.VolumeConjecture.FigureEightGrowth
import Canon.Lemmas.VolumeConjecture.FigureEightLimit
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Canon.Lemmas.VolumeConjecture.IrrationalityMeasure
import Canon.Lemmas.VolumeConjecture.LimitValue

/-!
# The generalized volume conjecture for the figure-eight knot: proof

At `q = exp (2πi a / N)` the coloured Jones polynomial of the figure-eight knot is Habiro's real
sum of products of the factors `2 cos 2πa - 2 cos (2πa i / N)`.  For `|a - 1| < 1/10` the sum is
comparable to its largest partial product, whose logarithm is a Riemann sum of `log |2 sin t|`,
and the limit is the closed form of the volume function on the A-polynomial curve.
-/

open scoped Manifold

namespace VolumeConjecture

open Filter Topology

/-- The generalized volume conjecture for the figure-eight knot: for a knot `K` of the 3-sphere
isotopic to the figure-eight knot there is a neighbourhood `U` of `1` such that for `a ∈ U` with
`a = 1`, or `a` irrational and `log ‖N/a‖ / N → 0`, the values of the coloured Jones polynomials
of `K` at `exp (2πi a / N)` are not zero for large `N` and `(2πa / N) log |J_N|` tends to the
volume function of the knot at `y = π|a - 1|`; and `log ‖N/a‖ / N → 0` for the irrational numbers
`a` of finite irrationality measure.

Route: the argument of Gukov, §5.3, with the limit (5.15) obtained as in H. Murakami, Some limits
of the colored Jones polynomials of the figure-eight knot.
The formula (5.14) of Habiro and Masbaum for the coloured Jones polynomials of the figure-eight
knot is `ColoredJones.normalized_figureEight_eq_sum`, for the braid of the word
`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`, of which the figure-eight knot is a closure
(`Braid.ClosedBraid.isClosure_figureEight`); a knot of the 3-sphere isotopic to the figure-eight
knot has the same polynomials (`ColoredJones.eval₂_ofLink`), so that its value at
`T = exp (2πi a / (4N))` is the real sum `S_N` of the products of the factors
`2 cos 2πa - 2 cos (2πa i / N)` (`VolumeConjecture.eval₂_ofLink_figureEight`).
The limit (5.15)–(5.16): with `y = π|a - 1|`, `θ = arccos (cos 2y - 1/2) / 2` and `η = πa / N`
the factor number `i` is `4 sin (iη + y) sin (iη - y)`; for `|a - 1| ≤ 1/10` the partial
products change sign only while the factors are at most `1/2` in absolute value, and
`|P| - 2 ≤ |S_N| ≤ N max (1, |P|)` for the product `P` of the factors with `iη ≤ π - θ`
(`VolumeConjecture.figureEightSum_bounds`, from `VolumeConjecture.abs_sum_prod_bounds`).
The logarithm of `|P|` is a sum of two Riemann sums of `log |2 sin t|`, which converge to
differences of values of the Lobachevsky function
(`VolumeConjecture.tendsto_sum_log_abs_two_mul_sin`); the sample point nearest to the zero of
the second sine is at the distance `η ‖N/a‖` from it, where the hypothesis on `a` enters. Hence
`η log |P| → Λ(θ + y) + Λ(θ - y)` (`VolumeConjecture.tendsto_log_abs_figureEightProd`), a
positive number, and the same holds for `S_N`, which is not zero for large `N`
(`VolumeConjecture.figureEightSum_growth`).
The A-polynomial (5.24) of Cooper, Culler, Gillet, Long and Shalen enters by its geometric root
(5.27), `Hyperbolic.figureEightVolume.longitude`; the formula (5.25) for the volume on its curve is
the definition of `Hyperbolic.figureEightVolume`.
The identity of (5.22) and (5.28): the function `2 (Λ(θ + y) + Λ(θ - y))` and the integral (5.25)
have the same derivative in `y` and the same value `6 Λ(π/3)` at `y = 0`, that of (5.19), by the
formula for `Λ(2z)` and the period `π` (`Hyperbolic.lobachevsky_pi_div_six`); so they are equal
(`Hyperbolic.FigureEightLongitude.sub_two_mul_integral_log_norm_eq`), which gives the limit
(`VolumeConjecture.figureEightVolume_eq_lobachevsky_figureEightAngle`) and its positivity
(`VolumeConjecture.figureEightVolume_pos_of_abs_sub_one_le`).
The irrational numbers of finite irrationality measure satisfy the hypothesis by
`VolumeConjecture.tendsto_log_abs_sub_round_div`.
Departures: the source quotes the limit (5.15) from a saddle point approximation; here the sum is
compared with its largest partial product and the Riemann sums are estimated directly, with the
sample point next to the zero of the sine treated apart, which is where `log ‖N/a‖ / N → 0` is
needed. The limit is found in the form `2 (Λ(θ + y) + Λ(θ - y))`, which is the source's
`2 (Λ(πa + θ) - Λ(πa - θ))` since `Λ` is odd and has the period `π`. The neighbourhood is
`|a - 1| < 1/10`. -/
theorem generalizedVolumeConjecture_figureEight_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∀ a : ℝ, Real.HasFiniteIrrationalityMeasure a →
        Filter.Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N)
          Filter.atTop (nhds 0)) ∧
      ∃ U ∈ nhds (1 : ℝ), ∀ a ∈ U,
        (a = 1 ∨
            (Irrational a ∧
              Filter.Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N)
                Filter.atTop (nhds 0))) →
          (∀ᶠ N : ℕ in Filter.atTop,
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0
                  (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
                  (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K N) ≠ 0) ∧
            Filter.Tendsto
              (fun N : ℕ =>
                2 * Real.pi / ((N : ℝ) / a) *
                  Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0
                      (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
                      (Complex.exp_ne_zero _))
                    (ColoredJones.ofLink K N)‖)
              Filter.atTop (nhds (Hyperbolic.figureEightVolume (Real.pi * |a - 1|))) := by
  refine ⟨fun a ha => tendsto_log_abs_sub_round_div ha, Metric.ball 1 (1 / 10),
    Metric.ball_mem_nhds _ (by norm_num), fun a haU h => ?_⟩
  have ha : |a - 1| ≤ 1 / 10 := by
    rw [Metric.mem_ball, Real.dist_eq] at haU
    exact haU.le
  have ha0 : a ≠ 0 := by
    have := (abs_le.1 ha).1
    intro h0
    rw [h0] at this
    norm_num at this
  -- the values of the polynomials are Habiro's real sums
  have hval : ∀ N : ℕ, N ≠ 0 →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
          (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) = ((figureEightSum a N : ℝ) : ℂ) :=
    fun N hN => eval₂_ofLink_figureEight hK ha0 hN
  -- the growth of the sums
  have hvol := figureEightVolume_eq_lobachevsky_figureEightAngle ha
  have hpos : 0 < Hyperbolic.lobachevsky (figureEightAngle a + Real.pi * |a - 1|) +
      Hyperbolic.lobachevsky (figureEightAngle a - Real.pi * |a - 1|) := by
    have := figureEightVolume_pos_of_abs_sub_one_le ha
    rw [hvol] at this
    linarith
  obtain ⟨hne, hlim⟩ := figureEightSum_growth ha hpos (tendsto_log_abs_figureEightProd ha h)
  refine ⟨?_, ?_⟩
  · filter_upwards [hne, eventually_ne_atTop 0] with N hN hN0
    rw [hval N hN0]
    exact_mod_cast hN
  · rw [hvol]
    refine (hlim.const_mul 2).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN0
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
    rw [hval N hN0, Complex.norm_real, Real.norm_eq_abs]
    field_simp

end VolumeConjecture
