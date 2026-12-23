import Canon.RingTheory.FormalGroup.FormalAModule.Curves.GhostMap

noncomputable section

namespace PadicInt.GhostMapSanity

variable (p : ℕ) [Fact p.Prime]

/-- The curve `t` in `F` over `ℤ_p`. -/
def tCurve : (hazewinkelLaw p).Curve :=
  ⟨fun _ ↦ PowerSeries.X, fun _ ↦ by simp only [PowerSeries.constantCoeff_X]⟩

/-- The curve `t^p` in `F` over `ℤ_p`. -/
def tPowCurve : (hazewinkelLaw p).Curve :=
  ⟨fun _ ↦ PowerSeries.X ^ p, fun _ ↦ by
    simp only [map_pow, PowerSeries.constantCoeff_X, ne_eq, (Fact.out : p.Prime).ne_zero,
      not_false_eq_true, zero_pow]⟩

/-- The coefficient of `X^{pⁱ}` in `f` is `p⁻ⁱ`. -/
theorem coeff_hazewinkelLog_pow (i : ℕ) :
    PowerSeries.coeff (p ^ i) (hazewinkelLog p) = (p : ℚ_[p])⁻¹ ^ i := by
  simp only [hazewinkelLog, inv_pow, PowerSeries.coeff_mk, Nat.log_pow (Fact.out : p.Prime).one_lt,
    ↓reduceIte]

/-- The coefficients of `f` off the powers of `p` vanish. -/
theorem coeff_hazewinkelLog_eq_zero {d : ℕ} (h : p ^ Nat.log p d ≠ d) :
    PowerSeries.coeff d (hazewinkelLog p) = 0 := by
  simp only [hazewinkelLog, inv_pow, PowerSeries.coeff_mk, h, ↓reduceIte]

/-- `w'_{p,n}(t) = 1` for every `n` (`t = Λ_F(1)` is
the unit of `𝒞_p(F; ℤ_p)`, sent to `1` by every ghost component). -/
theorem curveGhostComponent_t (n : ℕ) : curveGhostComponent p n (tCurve p) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold curveGhostComponent
  rw [Finset.sum_eq_single n]
  · simp only [tsub_self, pow_zero, tCurve, Fin.isValue, PowerSeries.coeff_X_pow, ↓reduceIte,
      mul_one]
  · intro i _ hi
    simp only [tCurve, PowerSeries.coeff_X_pow]
    rw [if_neg, mul_zero]
    intro h
    exact hi (Nat.pow_right_injective hp (by simpa using h.symm))
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- Computation: for `γ(t) = t^p = V_p(t)`, `f(γ(t)) = Σ p⁻ⁱ t^{p^{i+1}}`, so `w'_{p,0}(t^p) = 0`
and `w'_{p,n}(t^p) = pⁿ · p^{-(n-1)} = p` for `n ≥ 1`. -/
theorem curveGhostComponent_tPow (n : ℕ) :
    curveGhostComponent p n (tPowCurve p) = if n = 0 then 0 else (p : ℤ_[p]) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : (1 : ℕ) ≠ p := by omega
  have hX : ∀ i, (PowerSeries.X ^ p : PowerSeries ℤ_[p]) ^ p ^ i = PowerSeries.X ^ p ^ (i + 1) :=
    fun i ↦ by rw [← pow_mul, pow_succ']
  unfold curveGhostComponent
  simp only [tPowCurve, hX, PowerSeries.coeff_X_pow]
  rcases n with _ | k
  · simp only [zero_add, Finset.range_one, zero_tsub, pow_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_boole, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_singleton, forall_eq, pow_one, h1, not_false_eq_true]
  · rw [Finset.sum_eq_single k, if_pos rfl, mul_one, Nat.add_sub_cancel_left, pow_one,
      if_neg (Nat.succ_ne_zero k)]
    · intro i _ hi
      rw [if_neg fun h ↦ hi (Nat.succ_injective (Nat.pow_right_injective hp h)).symm, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

/-- Agreement: for every curve `γ` over `ℤ_p`, the image of `w'_{p,n}(γ)` in `ℚ_p` is the source's
`pⁿ · [t^{pⁿ}] f(γ(t))`, with `f(γ(t))` the library's `MvFormalGroup.Curve.logCurve`. -/
theorem curveGhostComponent_eq_logCurve (n : ℕ) (γ : (hazewinkelLaw p).Curve) :
    (curveGhostComponent p n γ : ℚ_[p]) =
      (p : ℚ_[p]) ^ n * PowerSeries.coeff (p ^ n) (γ.logCurve ℚ_[p] (hazewinkelLog p)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set G := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (γ.toFun 0) with hG
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [hG, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero 0, map_zero]
  have hlog : γ.logCurve ℚ_[p] (hazewinkelLog p) = (hazewinkelLog p).subst G := by
    rw [MvFormalGroup.Curve.logCurve, Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  rw [hlog, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG0),
    finsum_eq_sum_of_support_subset (s := (Finset.range (n + 1)).image (p ^ ·)),
    Finset.sum_image (fun a _ b _ h ↦ Nat.pow_right_injective hp h), Finset.mul_sum,
    curveGhostComponent, PadicInt.coe_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpow : (p : ℚ_[p]) ^ n * (p : ℚ_[p])⁻¹ ^ i = (p : ℚ_[p]) ^ (n - i) := by
      rw [← Nat.sub_add_cancel hin, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0, one_pow,
        mul_one, Nat.add_sub_cancel]
    rw [coeff_hazewinkelLog_pow, smul_eq_mul, hG, ← map_pow, PowerSeries.coeff_map,
      PadicInt.algebraMap_apply, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      ← mul_assoc, hpow]
  · intro d hd
    rw [Function.mem_support, smul_eq_mul] at hd
    have hf : PowerSeries.coeff d (hazewinkelLog p) ≠ 0 := left_ne_zero_of_mul hd
    have hc : PowerSeries.coeff (p ^ n) (G ^ d) ≠ 0 := right_ne_zero_of_mul hd
    have hpow : p ^ Nat.log p d = d := by
      by_contra h
      exact hf (coeff_hazewinkelLog_eq_zero p h)
    have hle : d ≤ p ^ n := by
      by_contra h
      refine hc (PowerSeries.coeff_of_lt_order _ ?_)
      exact lt_of_lt_of_le (by exact_mod_cast not_le.1 h)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hG0)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Nat.log p d, Finset.mem_range.2 ?_, hpow⟩)
    have := Nat.log_mono_right (b := p) hle
    rw [Nat.log_pow hp] at this
    omega

/-- Characterisation: the full twisted ghost map of `t` is the unit sequence `(1, 1, 1, …)`. -/
theorem curveGhostMap_t : curveGhostMap p (tCurve p) = 1 := by
  funext n
  exact curveGhostComponent_t p n

/-- Computation: the full twisted ghost map of `t^p` is `(0, p, p, p, …)`, entry `0` being
`w'_{p,0}` (fails for a map indexed from `w'_{p,1}`). -/
theorem curveGhostMap_tPow :
    curveGhostMap p (tPowCurve p) = fun n ↦ if n = 0 then 0 else (p : ℤ_[p]) := by
  funext n
  exact curveGhostComponent_tPow p n

end PadicInt.GhostMapSanity
