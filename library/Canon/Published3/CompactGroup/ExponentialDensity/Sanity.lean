import Canon.Lemmas.Links3.WittenVolume.AffineAdjoint
import Canon.Lemmas.Links3.WittenVolume.ExpSeries
import Canon.Lemmas.WittenVolume.TupleChart
import Canon.Published3.CompactGroup.ExponentialDensity

/-!
# Tests for the density of Haar measure in exponential coordinates

In exponential coordinates near the identity of a compact group of matrices the Haar measure has the
density `haarExpDensity`, up to a constant factor. The density is `1` at the origin, constant for an
abelian Lie algebra, and `(1 - exp (-x)) / x` at the point `x a + y b` for the affine group of the
line, whose left Haar measure differs from the right one.
-/

namespace Published3.ExponentialDensitySanity

section General

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℝ L]
  (b : Module.Basis ι ℝ L)

/-- The density is `1` at the central elements. -/
theorem haarExpDensity_of_ad_eq_zero {x : ι → ℝ} (hx : LieAlgebra.ad ℝ L (∑ i, x i • b i) = 0) :
    haarExpDensity b x = 1 := by
  rw [haarExpDensity, hx, map_zero, tsum_eq_single 0 fun n hn => by rw [zero_pow hn, smul_zero]]
  simp

/-- The density is `1` at the origin. -/
theorem haarExpDensity_zero : haarExpDensity b 0 = 1 :=
  haarExpDensity_of_ad_eq_zero b (by simp)

/-- The density is constant for an abelian Lie algebra. -/
theorem haarExpDensity_of_isLieAbelian [IsLieAbelian L] (x : ι → ℝ) : haarExpDensity b x = 1 :=
  haarExpDensity_of_ad_eq_zero b (LinearMap.ext fun y => trivial_lie_zero L L _ y)

end General

/-- For the affine group of the line, with `⁅a, b⁆ = b`, the density at `x a + y b` is
`(1 - exp (-x)) / x`, that of the left Haar measure. -/
theorem mul_haarExpDensity_affine {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {b : Module.Basis (Fin 2) ℝ L} (hb : ⁅b 0, b 1⁆ = b 1) (x : Fin 2 → ℝ) :
    x 0 * haarExpDensity b x = 1 - Real.exp (-x 0) := by
  let c (n : ℕ) : ℝ := (-1) ^ n / (n + 1).factorial
  have hs : Summable fun n => c (n + 1) * x 0 ^ n := by
    refine .of_norm_bounded (Real.summable_pow_div_factorial |x 0|) fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs (x 0), mul_comm, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Real.norm_natCast]
    exact inv_anti₀ (by positivity) (Nat.cast_le.2 (Nat.factorial_le (by omega)))
  have he : x 0 * (c 0 * (c 0 + x 0 * ∑' n, c (n + 1) * x 0 ^ n)) = 1 - Real.exp (-x 0) := by
    have h1 := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp (-x 0))
    have h2 := (hs.hasSum.mul_left (-x 0 ^ 2)).unique (h1.congr_fun fun n => ?_)
    · rw [Real.exp_eq_exp_ℝ]
      simp [Finset.sum_range_succ, c] at h2 ⊢
      linear_combination -h2
    · show -x 0 ^ 2 * ((-1) ^ (n + 1) / (n + 2).factorial * x 0 ^ n) = _
      rw [neg_pow (x 0)]
      ring
  have hd := AffineAdjoint.det_tsum_ad hb x hs.hasSum
  rw [haarExpDensity, hd, ← he]
  rcases eq_or_ne (x 0) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  · rw [abs_of_nonneg]
    refine le_of_not_gt fun hneg => ?_
    rcases h0.lt_or_gt with h0 | h0
    · linarith [mul_pos_of_neg_of_neg h0 hneg, Real.one_lt_exp_iff.2 (neg_pos.2 h0)]
    · linarith [mul_neg_of_pos_of_neg h0 hneg, Real.exp_lt_one_iff.2 (neg_lt_zero.2 h0)]

section Haar

open MeasureTheory NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In exponential coordinates near the identity of a compact group of matrices, or of elements of a
finite-dimensional normed algebra, the Haar measure has the density `haarExpDensity`, up to a
constant factor. -/
theorem exists_restrict_haar_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (ρ : G →* 𝔸) (hρ : Continuous ρ) (hinj : Function.Injective ρ)
    (𝔤 : LieSubalgebra ℝ 𝔸) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, exp (t • X) ∈ Set.range ρ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) (e : (ι → ℝ) → G)
    (he : ∀ x, ρ (e x) = exp (∑ i, x i • (b i : 𝔸))) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ 0 ∈ U ∧ IsOpen (e '' U) ∧ Set.InjOn e U ∧
      ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.restrict (e '' U) = c •
        ((volume.restrict U).withDensity fun x => ENNReal.ofReal (haarExpDensity b x)).map e := by
  have h (x : ι → ℝ) : haarExpDensity b x = WittenVolume.coordDensity b x := by
    rw [haarExpDensity, ExpSeries.abs_det_tsum_eq_expDensity b, WittenVolume.coordDensity,
      b.equivFun_symm_apply]
  simp only [h]
  refine WittenVolume.exists_coordChart μ b hρ hinj h𝔤 fun x => (he x).trans ?_
  simp [WittenVolume.ofCoordCLM, b.equivFun_symm_apply]

end Haar

end Published3.ExponentialDensitySanity
