import Canon.RingTheory.WittVector.Big.ArtinHasse
import Canon.RingTheory.WittVector.Big.Lambda.Sanity
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section

open PowerSeries

namespace PowerSeries

/-- `binom(1, 2) = 0` in `ℚ`. -/
theorem ring_choose_one_two : Ring.choose (1 : ℚ) 2 = 0 := by
  rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by norm_num), Nat.cast_zero]

/-- Agreement: for `n ≥ 1` the factor `(1 - t^n)^α`, built from Mathlib's `binomialSeries`, has
coefficient `binom(α, m/n) (-1)^{m/n}` at `t^m` when `n ∣ m` and `0` otherwise.
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem coeff_oneSubXPowRpow {n : ℕ} (hn : 0 < n) (α : ℚ) (m : ℕ) :
    coeff m (oneSubXPowRpow n α) =
      if n ∣ m then Ring.choose α (m / n) * (-1) ^ (m / n) else 0 := by
  have hs : HasSubst (-(X ^ n) : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [hn.ne'])
  have hpow (d : ℕ) : (-(X ^ n) : ℚ⟦X⟧) ^ d = C ((-1 : ℚ) ^ d) * X ^ (n * d) := by
    rw [neg_pow, pow_mul, map_pow, map_neg, map_one]
  rw [oneSubXPowRpow, coeff_subst' hs]
  simp only [hpow, coeff_C_mul, coeff_X_pow, binomialSeries_coeff, smul_eq_mul, mul_one]
  split_ifs with h
  · rw [finsum_eq_single _ (m / n), Nat.mul_div_cancel' h, if_pos rfl, mul_one]
    intro j hj
    rw [if_neg, mul_zero, mul_zero]
    contrapose! hj
    rw [hj, Nat.mul_div_cancel_left j hn]
  · refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    rw [if_neg, mul_zero, mul_zero]
    rintro rfl
    exact h ⟨j, rfl⟩

/-- Degenerate case: `Φ(0) = 1`, the constant coefficient of `Φ(t)` is `1`.
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem coeff_zero_mobiusPhi (p : ℕ) : coeff 0 (mobiusPhi p) = 1 := by
  rw [mobiusPhi, coeff_mk, Finset.Icc_eq_empty (by norm_num), Finset.filter_empty,
    Finset.prod_empty, coeff_one, if_pos rfl]

/-- `Φ(t) = 1 - t + O(t^2)` for every `p` (the factor `n = 1` is `(1 - t)^{μ(1)} = 1 - t`).
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem coeff_one_mobiusPhi (p : ℕ) : coeff 1 (mobiusPhi p) = -1 := by
  rw [mobiusPhi, coeff_mk, Finset.Icc_self, Finset.filter_singleton,
    if_pos (Nat.coprime_one_left p), Finset.prod_singleton, coeff_oneSubXPowRpow Nat.one_pos]
  simp

/-- Test (`Φ(t) = exp(-t - t^2/2 - t^4/4 - ⋯)` for `p = 2`): the `t^2`-coefficient of `Φ(t)` is
`1/2 - 1/2 = 0`; the factor `(1 - t^2)^{-1/2}` is excluded since `(2, 2) ≠ 1`.
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem coeff_two_mobiusPhi_two : coeff 2 (mobiusPhi 2) = 0 := by
  have hf : (Finset.Icc 1 2).filter (fun n ↦ n.Coprime 2) = {1} := by decide
  rw [mobiusPhi, coeff_mk, hf, Finset.prod_singleton, coeff_oneSubXPowRpow Nat.one_pos]
  simp [ring_choose_one_two]

/-- Test (`Φ(t) = exp(-t - t^3/3 - ⋯)` for `p = 3`): the `t^2`-coefficient of
`(1 - t)(1 - t^2)^{-1/2}` is `1/2`.
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem coeff_two_mobiusPhi_three : coeff 2 (mobiusPhi 3) = 1 / 2 := by
  have hf : (Finset.Icc 1 2).filter (fun n ↦ n.Coprime 3) = {1, 2} := by decide
  rw [mobiusPhi, coeff_mk, hf, Finset.prod_pair (by norm_num), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, coeff_oneSubXPowRpow Nat.one_pos,
    coeff_oneSubXPowRpow Nat.zero_lt_two, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ring_choose_one_two]
  norm_num

variable {A : Type*} [CommRing A]

/-- The constant coefficient of `Φ` in `A` is `1`. -/
theorem mobiusPhiCoeff_zero (p : ℕ) : mobiusPhiCoeff A p 0 = 1 := by
  simp [mobiusPhiCoeff, coeff_zero_mobiusPhi]

/-- The `t`-coefficient of `Φ` in `A` is `-1`. -/
theorem mobiusPhiCoeff_one (p : ℕ) : mobiusPhiCoeff A p 1 = -1 := by
  simp [mobiusPhiCoeff, coeff_one_mobiusPhi]

/-- Agreement: in the `ℤ_(3)`-algebra `ℚ` the image of the `t^2`-coefficient `1/2` of `Φ(t)`
(`p = 3`) is `1/2` itself, denominator included.
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
theorem mobiusPhiCoeff_rat_three_two : mobiusPhiCoeff ℚ 3 2 = 1 / 2 := by
  have hn : (1 / 2 : ℚ).num = 1 := by
    rw [one_div]; exact Rat.inv_ofNat_num 2
  have hd : (1 / 2 : ℚ).den = 2 := by
    rw [one_div]; exact Rat.inv_ofNat_den 2
  rw [mobiusPhiCoeff, coeff_two_mobiusPhi_three, hn, hd, Ring.inverse_eq_inv']
  norm_num

/-- `Φ(0 · t^k) = 1` for `k ≥ 1`. -/
theorem mobiusPhiAt_zero (p : ℕ) {k : ℕ} (hk : 0 < k) : mobiusPhiAt p (0 : A) k = 1 := by
  ext m
  rw [mobiusPhiAt, coeff_mk, coeff_one]
  by_cases hm : m = 0
  · subst hm
    simp [mobiusPhiCoeff_zero]
  · rw [if_neg hm]
    split_ifs with hd
    · rw [zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hk).ne', mul_zero]
    · rfl

/-- The coefficients of `Φ(a t)`. -/
theorem coeff_mobiusPhiAt_one (p : ℕ) (a : A) (m : ℕ) :
    coeff m (mobiusPhiAt p a 1) = mobiusPhiCoeff A p m * a ^ m := by
  simp [mobiusPhiAt, coeff_mk]

/-- Characterisation (degree `2` of `log f = ∑ c_i t^{p^i}`, which has no `t^2` term for `p` odd):
for `p ≠ 2` every `f = 1 + a_1 t + a_2 t^2 + ⋯ ∈ Λ_{p^∞}(A)` has `2 a_2 = a_1^2`, read off the
`t`-coefficient `2 a_2 - a_1^2` of `f'_2 f = 1`.
Catalogue: ht-def-p-typical-curves-on-g-m-and-lambda-p-infinity-a. -/
theorem two_mul_coeff_two_of_mem_lambdaPTypical {p : ℕ} (hp : p ≠ 2) {f : Lambda A}
    (hf : f ∈ lambdaPTypical p A) :
    2 * coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) = coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) ^ 2 := by
  have h := congrArg (fun g : Lambda A ↦ coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧))
    (hf 2 Nat.prime_two (Ne.symm hp))
  have h0 : coeff 1 (((0 : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = 0 := by
    show coeff 1 ((1 : A⟦X⟧ˣ) : A⟦X⟧) = 0
    simp [coeff_one]
  simp only [coeff_one_lambdaFrobenius_two] at h
  rw [h0, sub_eq_zero] at h
  exact h

/-- Non-instance: for `p ≠ 2` and `A ≠ 0`, the unit `1 - t = β(t)` of `Λ(A)` (the curve `γ(t) = t`
on `G_m`) is not `p`-typical: `f'_2(1 - t) = 1 - t ≠ 1`.
Catalogue: ht-def-p-typical-curves-on-g-m-and-lambda-p-infinity-a. -/
theorem lambdaLinear_one_not_mem_lambdaPTypical [Nontrivial A] {p : ℕ} (hp : p ≠ 2) :
    lambdaLinear A 1 ∉ lambdaPTypical p A := fun h ↦ by
  have := two_mul_coeff_two_of_mem_lambdaPTypical hp h
  simp [lambdaLinear] at this

/-- `Q_{n,i}(X)` has constant term `0` for `i ≥ 1` (it is homogeneous of degree `n i` in
the formal roots). -/
theorem constantCoeff_lambdaFrobeniusPoly (n : ℕ+) {i : ℕ} (hi : i ≠ 0) :
    MvPolynomial.constantCoeff (lambdaFrobeniusPoly n i) = 0 := by
  set N := (n : ℕ) * i
  set P : MvPolynomial (Fin N) (MvPolynomial ℕ+ ℤ) := coeff i (∏ a : Fin N,
    (1 - C (MvPolynomial.X a ^ (n : ℕ) : MvPolynomial (Fin N) (MvPolynomial ℕ+ ℤ)) * X)) with hP
  have hsym : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) (MvPolynomial ℕ+ ℤ) := by
    intro e
    rw [hP, ← AlgHom.coe_toRingHom, ← coeff_map, map_prod]
    simp only [map_sub, map_one, map_mul, map_C, map_X, map_pow, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X]
    exact congrArg (coeff i) (Equiv.prod_comp e fun a ↦
      (1 - C (MvPolynomial.X a) ^ (n : ℕ) * X : (MvPolynomial (Fin N) (MvPolynomial ℕ+ ℤ))⟦X⟧))
  obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgHom_fin_bijective (MvPolynomial ℕ+ ℤ) N).2 ⟨P, hsym⟩
  have hq' : MvPolynomial.aeval
      (fun j : Fin N ↦ MvPolynomial.esymm (Fin N) (MvPolynomial ℕ+ ℤ) (j + 1)) q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  have hP0 : MvPolynomial.constantCoeff P = 0 := by
    rw [hP, ← coeff_map, map_prod]
    simp only [map_sub, map_one, map_mul, map_C, map_X, map_pow, MvPolynomial.constantCoeff_X,
      zero_pow n.ne_zero, map_zero, zero_mul, sub_zero, Finset.prod_const_one, coeff_one, if_neg hi]
  have hq0 : MvPolynomial.constantCoeff q = 0 := by
    rw [← hP0, ← hq', MvPolynomial.map_aeval]
    have he (j : Fin N) : MvPolynomial.constantCoeff
        (MvPolynomial.esymm (Fin N) (MvPolynomial ℕ+ ℤ) (j + 1)) = 0 := by
      rw [MvPolynomial.esymm, map_sum]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; omega)
      rw [map_prod]
      exact Finset.prod_eq_zero ha (MvPolynomial.constantCoeff_X _ a)
    simp only [he]
    rw [show (fun _ : Fin N ↦ (0 : MvPolynomial ℕ+ ℤ)) = 0 from rfl,
      MvPolynomial.eval₂Hom_zero_apply]
    simp
  rw [lambdaFrobeniusPoly, evalSymmAtRoots_eq _ q hq', MvPolynomial.map_aeval]
  have hg (j : Fin N) : MvPolynomial.constantCoeff ((-1 : MvPolynomial ℕ+ ℤ) ^ (j.val + 1) *
      coeff (j.val + 1) (mk fun j ↦ if j = 0 then 1 else
        (MvPolynomial.X j.toPNat' : MvPolynomial ℕ+ ℤ))) = 0 := by
    simp [coeff_mk]
  simp only [hg]
  rw [show (fun _ : Fin N ↦ (0 : ℤ)) = 0 from rfl, MvPolynomial.eval₂Hom_zero_apply, hq0,
    map_zero]

/-- The Frobenius `f'_n` fixes the zero `1` of `Λ(A)`. -/
theorem lambdaFrobenius_zero (n : ℕ+) :
    lambdaFrobenius n (0 : Lambda A) = 0 := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  show ((lambdaFrobenius n (0 : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = ((1 : A⟦X⟧ˣ) : A⟦X⟧)
  ext i
  rw [lambdaFrobenius, coeff_lambdaMk, Units.val_one, coeff_one]
  split_ifs with hi
  · rfl
  · have h0 : (fun j : ℕ+ ↦ coeff (j : ℕ) (((0 : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧)) = 0 := by
      funext j
      show coeff (j : ℕ) ((1 : A⟦X⟧ˣ) : A⟦X⟧) = 0
      simp [coeff_one]
    rw [h0, MvPolynomial.aeval_zero, constantCoeff_lambdaFrobeniusPoly n hi, map_zero]

/-- Degenerate instance: the zero `1` of `Λ(A)` (the zero curve on `G_m`) lies in `Λ_{p^∞}(A)`, so
the set is not empty.
Catalogue: ht-def-p-typical-curves-on-g-m-and-lambda-p-infinity-a. -/
theorem zero_mem_lambdaPTypical (p : ℕ) : (0 : Lambda A) ∈ lambdaPTypical p A :=
  fun q _ _ ↦ lambdaFrobenius_zero q

section Helpers

variable {R : Type*} [CommRing R]

/-- `t`-coefficients add under products of series with constant coefficient `1`. -/
theorem coeff_one_mul_of_constantCoeff {f g : R⟦X⟧} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, hf, hg, add_comm]

/-- `coeff_1 (f^n) = n coeff_1 f` when `f(0) = 1`. -/
theorem coeff_one_pow_of_constantCoeff {f : R⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    coeff 1 (f ^ n) = n * coeff 1 f := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_one_mul_of_constantCoeff (by simp [hf]) hf, ih]
    push_cast
    ring

/-- `coeff_1 (∏ f_i) = ∑ coeff_1 f_i` when every `f_i(0) = 1`. -/
theorem coeff_one_prod_of_constantCoeff (s : Finset ℕ) (f : ℕ → R⟦X⟧)
    (hf : ∀ i, constantCoeff (f i) = 1) : coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, coeff 1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      coeff_one_mul_of_constantCoeff (hf a) (by simp [map_prod, hf]), ih]

end Helpers

end PowerSeries

namespace SupernaturalWittVector

variable {A : Type*} [CommRing A]

/-- Degenerate case: `E_{A,p}(0) = 1`, the zero of `Λ(A)`.
Catalogue: ht-con-the-p-typical-exponential-map-e-a-p-w-p-infinity-a-lambda-p. -/
theorem pTypicalExponential_zero (p : Nat.Primes) :
    ((pTypicalExponential p (0 : SupernaturalWittVector (Supernatural.primePowInfty p) A) :
      A⟦X⟧ˣ) : A⟦X⟧) = 1 := by
  have h0 (d : ℕ+) :
      (0 : SupernaturalWittVector (Supernatural.primePowInfty p) A).lift.coeff d = 0 := by
    unfold BigWittVector.QuotientOn.lift
    dsimp only
    split <;> rfl
  have h1 (i : ℕ) : mobiusPhiAt (p : ℕ) (0 : A) ((p : ℕ) ^ i) = 1 :=
    mobiusPhiAt_zero _ (pow_pos p.prop.pos i)
  ext m
  rw [pTypicalExponential, coeff_lambdaMk, coeff_one]
  split_ifs with hm
  · rfl
  · rw [Finset.prod_eq_one fun i _ ↦ ?_, coeff_one, if_neg hm]
    convert h1 i using 2
    exact h0 _

/-- `E_{A,p}(a) = 1 - a_1 t + O(t^2)`: only the factor `Φ(a_1 t)` contributes to `t^1` (sign and
`t^{p^i}` placement).
Catalogue: ht-con-the-p-typical-exponential-map-e-a-p-w-p-infinity-a-lambda-p. -/
theorem coeff_one_pTypicalExponential (p : Nat.Primes)
    (a : SupernaturalWittVector (Supernatural.primePowInfty p) A) :
    coeff 1 ((pTypicalExponential p a : A⟦X⟧ˣ) : A⟦X⟧) = -a.lift.coeff 1 := by
  have hp1 : ¬ (p : ℕ) ∣ 1 := p.prop.not_dvd_one
  rw [pTypicalExponential, coeff_lambdaMk, if_neg one_ne_zero, Finset.prod_range_succ,
    Finset.prod_range_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, mobiusPhiAt, coeff_mk, hp1, mobiusPhiCoeff_zero,
    mobiusPhiCoeff_one]

/-- Test for `p = 2`: the `t^2`-coefficient of `E_{A,2}(a)` is `-a_2` (the `t^2`-coefficient of
`Φ(t)` vanishes for `p = 2`), so the coordinate `a_{p^i}` enters linearly at `t^{p^i}`.
Catalogue: ht-con-the-p-typical-exponential-map-e-a-p-w-p-infinity-a-lambda-p. -/
theorem coeff_two_pTypicalExponential_two (p : Nat.Primes) (hp : (p : ℕ) = 2)
    (a : SupernaturalWittVector (Supernatural.primePowInfty p) A) :
    coeff 2 ((pTypicalExponential p a : A⟦X⟧ˣ) : A⟦X⟧) = -a.lift.coeff 2 := by
  have e (i : ℕ) : (⟨(p : ℕ) ^ i, pow_pos p.prop.pos i⟩ : ℕ+) = ⟨2 ^ i, pow_pos two_pos i⟩ :=
    PNat.eq (by simp [hp])
  have c2 : mobiusPhiCoeff A 2 2 = 0 := by simp [mobiusPhiCoeff, coeff_two_mobiusPhi_two]
  rw [pTypicalExponential, coeff_lambdaMk, if_neg two_ne_zero]
  simp only [e]
  rw [hp]
  simp +decide [Finset.prod_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, mobiusPhiAt, coeff_mk, mobiusPhiCoeff_zero, mobiusPhiCoeff_one, c2]

end SupernaturalWittVector

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Field A] [CharP A p] [PerfectRing A p]

/-- Degenerate case: `E(0, t) = 1`, the zero of `Λ(W_{p^∞}(A))`.
Catalogue: ht-def-artin-hasse-exponential. -/
theorem artinHasseExp_zero :
    ((artinHasseExp (0 : WittVector p A) : (WittVector p A)⟦X⟧ˣ) : (WittVector p A)⟦X⟧) = 1 := by
  have h1 : mobiusPhiAt p (0 : WittVector p A) 1 = 1 := mobiusPhiAt_zero _ one_pos
  ext m
  simp only [artinHasseExp, coeff_lambdaMk, zero_coeff, map_zero, teichmuller_zero, h1, one_pow,
    Finset.prod_const_one, PowerSeries.coeff_one]
  split_ifs
  · rfl
  · simp [coeff_mk, zero_coeff]

/-- `E(b, t) = 1 - b t + O(t^2)`, the Teichmüller expansion `b = ∑ τ(b_i^{1/p^i}) p^i`
recovered in degree `1` (so the `p^i`-th powers and the `p^i`-th roots are both needed).
Catalogue: ht-def-artin-hasse-exponential. -/
theorem coeff_one_artinHasseExp (b : WittVector p A) :
    PowerSeries.coeff 1 ((artinHasseExp b : (WittVector p A)⟦X⟧ˣ) : (WittVector p A)⟦X⟧) = -b := by
  set τ : ℕ → WittVector p A :=
    fun i ↦ teichmuller p (((_root_.frobeniusEquiv A p).symm ^ i) (b.coeff i)) with hτ
  have hc (i : ℕ) : PowerSeries.constantCoeff (mobiusPhiAt p (τ i) 1) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mobiusPhiAt_one, mobiusPhiCoeff_zero, pow_zero,
      mul_one]
  have hsum (N : ℕ) : PowerSeries.coeff 1 (∏ i ∈ Finset.range N, mobiusPhiAt p (τ i) 1 ^ p ^ i) =
      -∑ i ∈ Finset.range N, τ i * (p : WittVector p A) ^ i := by
    rw [coeff_one_prod_of_constantCoeff _ _ (fun i ↦ by simp [map_pow, hc]),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_one_pow_of_constantCoeff (hc i), coeff_mobiusPhiAt_one, mobiusPhiCoeff_one]
    push_cast
    ring
  refine WittVector.ext fun j ↦ ?_
  rw [artinHasseExp, coeff_lambdaMk, if_neg one_ne_zero, coeff_mk, hsum]
  have hdvd := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff b (j + 1)
  rw [← Nat.range_succ_eq_Iic] at hdvd
  have hmem : b - ∑ i ∈ Finset.range (j + 1 + 1), τ i * (p : WittVector p A) ^ i ∈
      Ideal.span {((p : WittVector p A) ^ (j + 1))} :=
    Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans hdvd)
  rw [mem_span_p_pow_iff_le_coeff_eq_zero] at hmem
  have key := (le_coeff_eq_iff_le_sub_coeff_eq_zero
    (x := -∑ i ∈ Finset.range (j + 1 + 1), τ i * (p : WittVector p A) ^ i) (y := -b)
    (n := j + 1)).mpr (fun i hi ↦ by rw [neg_sub_neg]; exact hmem i hi) j (Nat.lt_succ_self j)
  exact key

end WittVector

namespace BigWittVector

/-- `Z_1 = X 0` in `ℚ[Z_1, Z_2]`. -/
local notation "Z₁" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
/-- `Z_2 = X 1` in `ℚ[Z_1, Z_2]`. -/
local notation "Z₂" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)

/-- The power sums `Z_1^n + Z_2^n`, the ghost components of `(r_d)_d`. -/
def powerSumTwo (n : ℕ+) : MvPolynomial (Fin 2) ℚ := Z₁ ^ (n : ℕ) + Z₂ ^ (n : ℕ)

/-- `r_1(Z_1, Z_2) = Z_1 + Z_2` (the case `n = 1`: `Z_1 + Z_2 = 1 · r_1`).
Catalogue: ht-con-the-universal-polynomials-r-d-z-1-z-2. -/
theorem teichmullerAddPoly_one : teichmullerAddPoly 1 = Z₁ + Z₂ := by
  rw [show teichmullerAddPoly 1 = bigWittGhostInv powerSumTwo 1 from rfl, bigWittGhostInv,
    Finset.sum_attach (Nat.properDivisors _) (fun d ↦ MvPolynomial.C ((d : ℕ) : ℚ) *
      bigWittGhostInv powerSumTwo d.toPNat' ^ (((1 : ℕ+) : ℕ) / d))]
  simp [powerSumTwo]

/-- `r_2(Z_1, Z_2) = -Z_1 Z_2` (the case `n = 2`: `Z_1^2 + Z_2^2 = r_1^2 + 2 r_2`), which fails
without the factor `d` in `∑_{d ∣ n} d r_d^{n/d}`.
Catalogue: ht-con-the-universal-polynomials-r-d-z-1-z-2. -/
theorem teichmullerAddPoly_two : teichmullerAddPoly 2 = -(Z₁ * Z₂) := by
  have h1 : bigWittGhostInv powerSumTwo 1 = Z₁ + Z₂ := teichmullerAddPoly_one
  have hd : Nat.properDivisors 2 = {1} := by decide
  rw [show teichmullerAddPoly 2 = bigWittGhostInv powerSumTwo 2 from rfl, bigWittGhostInv,
    Finset.sum_attach (Nat.properDivisors _) (fun d ↦ MvPolynomial.C ((d : ℕ) : ℚ) *
      bigWittGhostInv powerSumTwo d.toPNat' ^ (((2 : ℕ+) : ℕ) / d)), PNat.val_ofNat, hd,
    Finset.sum_singleton, show Nat.toPNat' 1 = 1 from rfl, h1, powerSumTwo, PNat.val_ofNat]
  have key : Z₁ ^ 2 + Z₂ ^ 2 - MvPolynomial.C ((1 : ℕ) : ℚ) * (Z₁ + Z₂) ^ (2 / 1) =
      MvPolynomial.C (-2) * (Z₁ * Z₂) := by
    rw [Nat.cast_one, map_one, map_neg, map_ofNat, Nat.div_one]
    ring
  rw [key, ← mul_assoc, ← map_mul, Nat.cast_ofNat, show (2 : ℚ)⁻¹ * -2 = -1 by norm_num, map_neg,
    map_one, neg_one_mul]

end BigWittVector

