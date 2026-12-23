import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Injective
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Values of the Habiro ring at series with constant term one

An element of the Habiro ring over `ℤ` may be read at every complex series `e` with constant term
`1`, by putting `e - 1` for the variable of its expansion at `q = 1`. The reading is injective
unless `e = 1`. Putting `q ^ m` for `q` is an endomorphism of the ring which the reading turns
into the `m`-th power of `e`.

## Main definitions

* `Canon.HabiroRing.seriesValue`: the value at a series.
* `Canon.HabiroRing.expand`: the substitution `q ↦ q ^ m`.

## Main results

* `Canon.HabiroRing.seriesValue_injective`.
-/

noncomputable section

open Polynomial

namespace Canon.HabiroRing

section Expand

variable {R : Type*} [CommRing R]

theorem qPochhammer_dvd_expand (m n : ℕ) :
    qPochhammer (X : R[X]) n ∣ Polynomial.expand R m (qPochhammer X n) := by
  rw [map_qPochhammer, Polynomial.expand_X]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [← pow_mul, mul_comm m, pow_mul]
  exact one_sub_dvd_one_sub_pow _ m

/-- The substitution `q ↦ q ^ m` modulo `(q; q)ₙ`. -/
def expandQuotient (m n : ℕ) : R[X] ⧸ qPochhammerIdeal R n →+* R[X] ⧸ qPochhammerIdeal R n :=
  Ideal.quotientMap (qPochhammerIdeal R n) (Polynomial.expand R m).toRingHom <|
    Ideal.span_le.2 <| Set.singleton_subset_iff.2 <| Ideal.mem_comap.2 <|
      Ideal.mem_span_singleton.2 (qPochhammer_dvd_expand m n)

/-- The substitution `q ↦ q ^ m`. -/
def expand (m : ℕ) : HabiroRing R →+* HabiroRing R :=
  RingHom.codRestrict (RingHom.pi fun n ↦ (expandQuotient (R := R) m n).comp (proj n))
    (habiroSubring R) fun f k n h ↦ by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj n f)
      simp only [RingHom.pi_apply, RingHom.comp_apply, ← factor_proj f h, ← hp,
        Ideal.Quotient.factor_mk, expandQuotient, Ideal.quotientMap_mk]

theorem proj_expand (m n : ℕ) (f : HabiroRing R) {p : R[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    proj n (expand m f) = Ideal.Quotient.mk _ (Polynomial.expand R m p) := by
  change expandQuotient m n (proj n f) = _
  rw [hp]
  exact Ideal.quotientMap_mk

end Expand

/-- The value at `x ^ m` is the value at `x` after `q ↦ q ^ m`. -/
theorem eval_expand {x : ℂ} (hx : IsOfFinOrder x) (m : ℕ) (f : HabiroRing ℤ) :
    eval x hx (expand m f) = eval (x ^ m) hx.pow f := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (max (orderOf x) (orderOf (x ^ m))) f)
  rw [eval_eq_aeval hx _ (le_max_left _ _) (proj_expand m _ f hp.symm),
    eval_eq_aeval hx.pow f (le_max_right _ _) hp.symm, Polynomial.expand_aeval]

variable {e : PowerSeries ℂ} (he : PowerSeries.constantCoeff e = 1)

include he in
theorem hasSubst_sub_one : PowerSeries.HasSubst (e - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [he])

/-- The value of an element of the Habiro ring at a series with constant term `1`. -/
def seriesValue : HabiroRing ℤ →+* PowerSeries ℂ :=
  (PowerSeries.substAlgHom (R := ℤ) (hasSubst_sub_one he)).toRingHom.comp taylorOne

theorem seriesValue_apply (f : HabiroRing ℤ) :
    seriesValue he f = PowerSeries.subst (e - 1) (taylorOne f) :=
  congrFun (PowerSeries.coe_substAlgHom (R := ℤ) (hasSubst_sub_one he)) _

theorem seriesValue_ofPolynomial (p : ℤ[X]) :
    seriesValue he (ofPolynomial p) = Polynomial.aeval e p := by
  have h : taylorOne (ofPolynomial p) = (taylor 1 p : ℤ[X]) := by
    ext k
    rw [coeff_taylorOne _ k.lt_succ_self (proj_ofPolynomial _ p), Polynomial.coeff_coe]
  rw [seriesValue_apply, h, PowerSeries.subst_coe (hasSubst_sub_one he), taylor_apply,
    Polynomial.aeval_comp]
  simp

theorem seriesValue_q : seriesValue he (q ℤ) = e := by
  rw [q, seriesValue_ofPolynomial, aeval_X]

/-- The symbols are read as symbols. -/
theorem seriesValue_qPochhammer (n : ℕ) :
    seriesValue he (qPochhammer (q ℤ) n) = qPochhammer e n := by
  rw [map_qPochhammer, seriesValue_q]

/-- An element that vanishes modulo `(q; q)ₙ` has a value divisible by `t ^ n`. -/
theorem X_pow_dvd_seriesValue {f : HabiroRing ℤ} {n : ℕ} (hf : proj n f = 0) :
    (PowerSeries.X : PowerSeries ℂ) ^ n ∣ seriesValue he f := by
  obtain ⟨w, hw⟩ : (PowerSeries.X : PowerSeries ℤ) ^ n ∣ taylorOne f :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk ↦ by
      rw [coeff_taylorOne f hk (p := 0) (by simpa using hf), map_zero, coeff_zero]
  rw [seriesValue_apply, hw, PowerSeries.subst_mul (hasSubst_sub_one he),
    PowerSeries.subst_pow (hasSubst_sub_one he), PowerSeries.subst_X (hasSubst_sub_one he)]
  exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp [he])) n).mul_right _

/-- The value of an element is approximated by those of its truncations. -/
theorem X_pow_dvd_seriesValue_sub {f : HabiroRing ℤ} {n : ℕ} {p : ℤ[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    (PowerSeries.X : PowerSeries ℂ) ^ n ∣ seriesValue he f - Polynomial.aeval e p := by
  rw [← seriesValue_ofPolynomial he, ← map_sub]
  exact X_pow_dvd_seriesValue he (by simp [hp])

/-- The value of a sum `∑ aᵢ (q; q)ᵢ` is approximated by the first terms. -/
theorem X_pow_dvd_seriesValue_series_sub (a : ℕ → HabiroRing ℤ) (n : ℕ) :
    (PowerSeries.X : PowerSeries ℂ) ^ n ∣
      seriesValue he (series a) -
        ∑ i ∈ Finset.range n, seriesValue he (a i) * qPochhammer e i := by
  simp only [← seriesValue_qPochhammer he, ← map_mul, ← map_sum, ← map_sub]
  refine X_pow_dvd_seriesValue he ?_
  simp [proj_series, map_qPochhammer, q]

/-- The value at a series other than `1` determines the element. -/
theorem seriesValue_injective (hne : e ≠ 1) : Function.Injective (seriesValue he) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ taylorOne_injective ?_
  rw [map_zero]
  by_contra hne'
  classical
  have hex : ∃ k, PowerSeries.coeff k (taylorOne f) ≠ 0 := by
    by_contra hall
    exact hne' (PowerSeries.ext fun k ↦ by simpa using not_exists.1 hall k)
  obtain ⟨k₀, hk₀, hlt⟩ : ∃ k, PowerSeries.coeff k (taylorOne f) ≠ 0 ∧
      ∀ j < k, PowerSeries.coeff j (taylorOne f) = 0 :=
    ⟨_, Nat.find_spec hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj)⟩
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.2 hlt
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
    have h := hk₀
    rw [hg, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [seriesValue_apply, hg, PowerSeries.subst_mul (hasSubst_sub_one he),
    PowerSeries.subst_pow (hasSubst_sub_one he), PowerSeries.subst_X (hasSubst_sub_one he),
    mul_eq_zero] at hf
  refine hg0 ?_
  have h := congrArg PowerSeries.constantCoeff
    (hf.resolve_left (pow_ne_zero _ (sub_ne_zero.2 hne)))
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (R := ℂ),
    PowerSeries.coeff_subst' (hasSubst_sub_one he), map_zero,
    finsum_eq_single _ 0 (fun d hd ↦ by simp [map_pow, he, hd])] at h
  simpa using h

/-- The value at a power is the value after `q ↦ q ^ m`. -/
theorem seriesValue_expand {e' : PowerSeries ℂ} (he' : PowerSeries.constantCoeff e' = 1) {m : ℕ}
    (h : e' = e ^ m) (f : HabiroRing ℤ) :
    seriesValue he (expand m f) = seriesValue he' f := by
  subst h
  ext k
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) f)
  have h1 := X_pow_dvd_seriesValue_sub he (proj_expand m _ f hp.symm)
  have h2 := X_pow_dvd_seriesValue_sub he' hp.symm
  rw [Polynomial.expand_aeval] at h1
  have h3 := dvd_sub h1 h2
  rw [sub_sub_sub_cancel_right] at h3
  simpa [sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 h3 k k.lt_succ_self

end Canon.HabiroRing

end
