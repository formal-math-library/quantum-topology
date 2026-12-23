/-
Tests for the logarithm of the plethystic exponential.
-/
import Canon.Published3.Plethysm.LogPlethysticExp
import Canon.KnotsQuivers.DonaldsonThomas
import Canon.KnotsQuivers.LMOV
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Tests for the logarithm of the plethystic exponential

* It is the only series without constant term whose exponential is the plethystic exponential.
* It is additive, and at a monomial `q ^ i x ^ d` it is the series of `-log (1 - q ^ i x ^ d)`.
* The first coefficients over `ℚ(q)`.
* The free energy of a generating series with given LMOV functions.
-/

namespace Published3.LogPlethysticExpSanity

open MvPowerSeries

section General

variable {K σ ι : Type} [Field K] [CharZero K] (v : ι → K) (hv : AlgebraicIndependent ℚ v)
  (hgen : Subfield.closure (Set.range v) = ⊤)

/-- The exponential is the plethystic exponential, and there is no constant term. -/
theorem exp_logPlethysticExp (f : MvPowerSeries σ K) :
    (PowerSeries.exp K).subst (logPlethysticExp v hv hgen f) =
        KnotsQuivers.adamsExp v hv hgen f ∧
      constantCoeff (logPlethysticExp v hv hgen f) = 0 :=
  ⟨rfl, KnotsQuivers.constantCoeff_adamsSum _ f⟩

/-- **It is the logarithm**: no other series without constant term has this exponential. -/
theorem eq_logPlethysticExp {f g : MvPowerSeries σ K} (h0 : constantCoeff g = 0)
    (h : (PowerSeries.exp K).subst g = KnotsQuivers.adamsExp v hv hgen f) :
    g = logPlethysticExp v hv hgen f := by
  obtain ⟨he, hc⟩ := exp_logPlethysticExp v hv hgen f
  have h1 := congrArg QuiverSeries.logDeriv (h.trans he.symm)
  rw [QuiverSeries.logDeriv_exp_subst h0, QuiverSeries.logDeriv_exp_subst hc, ← sub_eq_zero,
    ← map_sub] at h1
  have h2 := QuiverSeries.eq_C_of_euler_eq_zero h1
  rwa [map_sub, h0, hc, sub_zero, map_zero, sub_eq_zero] at h2

/-- It is additive. -/
theorem logPlethysticExp_add (f g : MvPowerSeries σ K) :
    logPlethysticExp v hv hgen (f + g) =
      logPlethysticExp v hv hgen f + logPlethysticExp v hv hgen g :=
  KnotsQuivers.adamsSum_add _ f g

/-- At a monomial `c x ^ d` whose coefficient is raised to the power `s` by `ψ_s`, the coefficient
of `x ^ (s d)` is `c ^ s / s`, and the other coefficients vanish: the series is
`-log (1 - c x ^ d)`. -/
theorem logPlethysticExp_monomial {c : K}
    (hc : ∀ s, s ≠ 0 → KnotsQuivers.adamsOperation v hv hgen s c = c ^ s) {d : σ →₀ ℕ}
    (hd : d ≠ 0) :
    logPlethysticExp v hv hgen (monomial d c) =
      -(PowerSeries.log K).subst (-monomial d c : MvPowerSeries σ K) := by
  classical
  have hs : ∀ a : K, PowerSeries.HasSubst (monomial d a : MvPowerSeries σ K) := fun a =>
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg hd.symm])
  rw [logPlethysticExp, KnotsQuivers.adamsSum_monomial _ _ hd, ← map_neg]
  ext n
  rw [map_neg, PowerSeries.coeff_subst (hs 1), PowerSeries.coeff_subst (hs (-c)),
    ← finsum_neg_distrib]
  refine finsum_congr fun k => ?_
  rw [monomial_pow, monomial_pow, coeff_monomial, coeff_monomial, PowerSeries.coeff_mk,
    PowerSeries.coeff_log]
  split_ifs with h1 h2
  · simp [h2]
  · rw [hc k h2, neg_pow c k, one_pow, smul_eq_mul, smul_eq_mul]
    have h3 : ((-1 : K) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [map_div₀, map_pow, map_neg, map_one, map_natCast, pow_succ]
    linear_combination -(k : K)⁻¹ * c ^ k * h3
  all_goals simp

end General

/-- The operations raise `q` to a power: over `ℚ(q)`, in one variable `x`, the coefficient of `x ^
2` in `log Exp (q x)` is `q ^ 2 / 2`. -/
theorem coeff_two_logPlethysticExp :
    PowerSeries.coeff 2 (logPlethysticExp (fun _ : Unit => (RatFunc.X : RatFunc ℚ))
      KnotsQuivers.algebraicIndependent_ratFuncX KnotsQuivers.closure_range_ratFuncX
      (PowerSeries.monomial 1 RatFunc.X)) = RatFunc.X ^ 2 / 2 := by
  have h := KnotsQuivers.adamsOperation_apply_var (fun _ : Unit => (RatFunc.X : RatFunc ℚ))
    KnotsQuivers.algebraicIndependent_ratFuncX KnotsQuivers.closure_range_ratFuncX two_ne_zero ()
  have e : ∀ s : ℕ, MvPowerSeries.coeff ((Finsupp.single () 2).mapRange (· / s) (Nat.zero_div s))
      (PowerSeries.monomial 1 (RatFunc.X : RatFunc ℚ)) = if 2 / s = 1 then RatFunc.X else 0 := by
    intro s
    rw [Finsupp.mapRange_single, ← PowerSeries.coeff, PowerSeries.coeff_monomial]
  rw [logPlethysticExp, PowerSeries.coeff, MvPowerSeries.coeff_apply, KnotsQuivers.adamsSum,
    Finsupp.degree_single, Finset.sum_filter]
  simp only [e]
  simp [Finset.sum_Icc_succ_top, h]
  ring

/-- **The free energy.**  A generating series of coloured HOMFLY-PT invariants with the LMOV
functions `f` is the exponential of this series for `∑ f_r x ^ r`. -/
theorem eq_exp_of_isLMOVFamily {P : PowerSeries Homfly.AQField} {f : ℕ → Homfly.AQField}
    (h : KnotsQuivers.IsLMOVFamily P f) :
    P = (PowerSeries.exp Homfly.AQField).subst (logPlethysticExp
      (fun i => (Homfly.AQField.var i : Homfly.AQField)) KnotsQuivers.algebraicIndependent_var
        KnotsQuivers.closure_range_var (PowerSeries.mk f)) :=
  h.2

end Published3.LogPlethysticExpSanity
