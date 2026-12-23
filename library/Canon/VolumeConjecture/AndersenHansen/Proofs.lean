import Canon.VolumeConjecture.AndersenHansen.Statements
import Canon.Bridge.Proofs.Hyperbolic.FigureEightKnot
import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Expansion

/-!
# The expansion of the Kashaev invariants of the figure-eight knot: proof

The Kashaev invariant of the figure-eight knot is the finite sum of Habiro's formula at a root of
unity, its complement is the orbit space of the figure-eight group, and the sum is expanded by
Laplace's method.
-/

open scoped Manifold Real

open Filter Asymptotics

namespace VolumeConjecture

/-- The value of Habiro's sum at `a = 1` is the sum of the products of the `|1 - q ^ k| ^ 2`. -/
theorem figureEightSum_one_eq (N : ℕ) :
    figureEightSum 1 N = ∑ n ∈ Finset.range N, ∏ k ∈ Finset.range n,
      ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun k _ => ?_
  rw [figureEightFactor, ← Complex.exp_nat_mul,
    show ((k + 1 : ℕ) : ℂ) * (2 * π * Complex.I / N) =
      (((2 * π * ((k + 1 : ℕ) : ℝ) / N : ℝ)) : ℂ) * Complex.I by push_cast; ring,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [mul_one, Real.cos_two_pi]
  linear_combination -Real.sin_sq_add_cos_sq (2 * π * ((k + 1 : ℕ) : ℝ) / N)

/-- The Kashaev invariant of a figure-eight knot is the sum of the products of `|1 - q ^ k| ^ 2`. -/
theorem kashaev_ofLink_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {N : ℕ} (hN : N ≠ 0) :
    Kashaev.ofLink K N = ((∑ n ∈ Finset.range N, ∏ k ∈ Finset.range n,
      ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
  have h := eval₂_ofLink_figureEight hK one_ne_zero hN
  rw [div_one, Complex.ofReal_natCast] at h
  rw [Kashaev.ofLink_eq_eval₂_ofLink K hN, h, figureEightSum_one_eq]

/-- Andersen–Hansen: the finite-sum formula for the Kashaev invariants of the figure-eight knot,
the value `2 Im Li₂ (exp (πi/3))` of its volume, and the expansion of the invariants to all orders
in `1/N`.

Route: the source records the expansion as the saddle point expansion proved by Andersen and
Hansen; the formula for the invariant is Habiro's
(`VolumeConjecture.eval₂_ofLink_figureEight`, through the theorem of Murakami and Murakami,
`Kashaev.ofLink_eq_eval₂_ofLink`). The volume is that of two regular ideal tetrahedra
(`Canon.UpperHalfSpace3.FigureEight.hasHyperbolicVolume_quotient`), as the complement is the orbit
space of the figure-eight group (`Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace`).
Departure: Andersen and Hansen write the sum as a contour integral of the quantum dilogarithm and
move it to the saddle. Here the sum is expanded directly, all its terms being positive: the
Euler–Maclaurin formula between symmetric indices gives the logarithms of the terms
(`VolumeConjecture.FigureEightExpansion.exists_two_mul_partialSum_sub_le`), the terms away from
`n = 5N/6` are negligible, and the remaining Gaussian lattice sum is expanded term by term
(`GaussianWindow.exists_windowSum_expansion`,
`VolumeConjecture.FigureEightExpansion.exists_asymptotic_expansion`). -/
theorem andersenHansen_figureEight_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∀ N : ℕ, 2 ≤ N →
        Kashaev.ofLink K N = ∑ n ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 n,
            (1 - Complex.exp (2 * π * Complex.I / N) ^ k) *
              (1 - (Complex.exp (2 * π * Complex.I / N))⁻¹ ^ k) ∧
          Kashaev.ofLink K N = ((∑ n ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 n,
            ‖1 - Complex.exp (2 * π * Complex.I / N) ^ k‖ ^ 2 : ℝ) : ℂ)) ∧
      Hyperbolic.volume ↥K.complement =
        ENNReal.ofReal (2 * (Complex.dilog (Complex.exp (π * Complex.I / 3))).im) ∧
      ∃ κ : ℕ → ℂ, ∀ n : ℕ, 1 ≤ n →
        (fun N : ℕ =>
            Kashaev.ofLink K N /
              ((Real.exp
                (N * (2 * (Complex.dilog (Complex.exp (π * Complex.I / 3))).im / (2 * π))) *
                (N : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) -
              (1 + ∑ i ∈ Finset.Icc 1 n, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ => ((N : ℝ) ^ (n + 1))⁻¹ := by
  have him : (Complex.dilog (Complex.exp (π * Complex.I / 3))).im =
      2 * Hyperbolic.lobachevsky (π / 6) := by
    rw [show (π : ℂ) * Complex.I / 3 = ((π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.dilog_exp_mul_I_im, show π / 3 / 2 = π / 6 by ring]
  have hIcc : ∀ (n : ℕ) (f : ℕ → ℝ),
      ∏ k ∈ Finset.Icc 1 n, f k = ∏ k ∈ Finset.range n, f (k + 1) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega), ih]
  refine ⟨fun N hN => ?_, ?_, ?_⟩
  · have h2 : Kashaev.ofLink K N = ((∑ n ∈ Finset.range N, ∏ k ∈ Finset.Icc 1 n,
        ‖1 - Complex.exp (2 * π * Complex.I / N) ^ k‖ ^ 2 : ℝ) : ℂ) := by
      rw [kashaev_ofLink_figureEight hK (by omega)]
      simp only [hIcc]
    refine ⟨?_, h2⟩
    rw [h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, map_pow,
      ← Complex.exp_conj, ← Complex.exp_neg]
    congr 3
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_natCast]
    ring_nf
  · obtain ⟨e⟩ := Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace hK
    have hv : Canon.HasHyperbolicVolume ↥K.complement
        (2 * Canon.regularIdealTetrahedronVolume) :=
      Canon.UpperHalfSpace3.FigureEight.hasHyperbolicVolume_quotient.congr e.symm
    rw [Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume
      Knot.Link.isOrientableManifold_complement hv]
    congr 1
    rw [him, Hyperbolic.lobachevsky_pi_div_six, Canon.regularIdealTetrahedronVolume,
      show Canon.lobachevsky (π / 3) = Hyperbolic.lobachevsky (π / 3) from rfl]
    ring
  · obtain ⟨κ, hκ0, hκ⟩ := FigureEightExpansion.exists_asymptotic_expansion
    refine ⟨κ, fun n _ => ?_⟩
    obtain ⟨C, hC⟩ := hκ (n + 1)
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
    have hsum : (∑ i ∈ Finset.range (n + 1), κ i * (2 * π * Complex.I / N) ^ i) =
        1 + ∑ i ∈ Finset.Icc 1 n, κ i * (2 * π * Complex.I / N) ^ i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hκ0, pow_zero, mul_one]
      rfl
    rw [kashaev_ofLink_figureEight hK (by omega), Complex.ofReal_sum, ← hsum, him, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← inv_pow,
      show (2 * (2 * Hyperbolic.lobachevsky (π / 6)) / (2 * π)) =
        2 * Hyperbolic.lobachevsky (π / 6) / π by rw [mul_div_mul_left _ _ two_ne_zero]]
    exact hN

end VolumeConjecture
