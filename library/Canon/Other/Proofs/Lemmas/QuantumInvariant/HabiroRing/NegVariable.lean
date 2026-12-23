import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.SeriesValue

/-!
# The sign of the variable of the Habiro ring

As `(q; q)ₙ` divides the symbol of index `2 n` in `-q`, putting `-q` for `q` is an endomorphism
of the Habiro ring. Over `ℤ` its fixed elements are those in `q ^ 2`.

## Main definitions

* `Canon.HabiroRing.negVariable`: the substitution `q ↦ -q`.

## Main results

* `Canon.HabiroRing.mem_range_expand_two_of_negVariable_eq`: the fixed elements.
-/

noncomputable section

open Polynomial Finset

namespace Canon

variable {R : Type*} [CommRing R]

/-- `(q²; q²)ₙ` divides `(q; q)₂ₙ`. -/
theorem qPochhammer_sq_dvd_qPochhammer_two_mul (q : R) (n : ℕ) :
    qPochhammer (q ^ 2) n ∣ qPochhammer q (2 * n) := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer, qPochhammer, prod_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      prod_range_succ, prod_range_succ, mul_assoc]
    refine mul_dvd_mul ih (dvd_mul_of_dvd_right (dvd_of_eq ?_) _)
    rw [← pow_mul]
    ring

namespace HabiroRing

theorem qPochhammerIdeal_le_comap_comp_neg_X (n : ℕ) :
    qPochhammerIdeal R (2 * n) ≤
      (qPochhammerIdeal R n).comap (Polynomial.compRingHom (-X : R[X])) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    Ideal.mem_span_singleton, map_qPochhammer, coe_compRingHom_apply, X_comp]
  refine dvd_trans ?_ (qPochhammer_sq_dvd_qPochhammer_two_mul _ n)
  rw [neg_sq]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ by
    rw [← pow_mul, mul_comm 2, pow_mul]
    exact one_sub_dvd_one_sub_pow _ _

/-- The substitution `q ↦ -q`. -/
def negVariable : HabiroRing R →+* HabiroRing R :=
  RingHom.codRestrict
    (RingHom.pi fun n ↦ (Ideal.quotientMap (qPochhammerIdeal R n)
      (Polynomial.compRingHom (-X : R[X])) (qPochhammerIdeal_le_comap_comp_neg_X n)).comp
        (proj (2 * n)))
    (habiroSubring R) fun f k n h ↦ by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (2 * n) f)
      simp only [RingHom.pi_apply, RingHom.comp_apply,
        ← factor_proj f (show 2 * k ≤ 2 * n by omega), ← hp, Ideal.Quotient.factor_mk,
        Ideal.quotientMap_mk]

theorem proj_negVariable (n : ℕ) (f : HabiroRing R) {p : R[X]}
    (hp : proj (2 * n) f = Ideal.Quotient.mk _ p) :
    proj n (negVariable f) = Ideal.Quotient.mk _ (p.comp (-X)) := by
  change Ideal.quotientMap (qPochhammerIdeal R n) (Polynomial.compRingHom (-X : R[X]))
    (qPochhammerIdeal_le_comap_comp_neg_X n) (proj (2 * n) f) = _
  rw [hp, Ideal.quotientMap_mk]
  rfl

theorem negVariable_q : negVariable (q R) = -q R := by
  refine HabiroRing.ext fun n ↦ ?_
  rw [proj_negVariable n _ (p := X) rfl, X_comp, map_neg, map_neg, q, proj_ofPolynomial]

theorem negVariable_expand_two (f : HabiroRing R) :
    negVariable (expand 2 f) = expand 2 f := by
  refine HabiroRing.ext fun n ↦ ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (2 * n) f)
  have h : proj n f = Ideal.Quotient.mk _ p := by
    rw [← factor_proj f (show n ≤ 2 * n by omega), ← hp, Ideal.Quotient.factor_mk]
  rw [proj_negVariable n _ (proj_expand 2 _ f hp.symm), proj_expand 2 n f h,
    Polynomial.expand_eq_comp_X_pow, Polynomial.comp_assoc, X_pow_comp, neg_sq]

/-- An element and the one in `-q` together are twice an element in `q ^ 2`. -/
theorem exists_add_negVariable_eq (f : HabiroRing R) :
    ∃ g, f + negVariable f = 2 * expand 2 g := by
  choose p hp using fun n ↦ Ideal.Quotient.mk_surjective (proj (2 * n) f)
  have key : ∀ r : R[X], r + r.comp (-X) = 2 * Polynomial.expand R 2 (contract 2 r) := fun r ↦ by
    ext i
    rw [coeff_add, show (-X : R[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, two_mul, coeff_add,
      coeff_expand two_pos]
    rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
    · rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left j two_pos,
        coeff_contract two_ne_zero, pow_mul, neg_one_sq, one_pow, mul_one, mul_comm]
    · rw [if_neg (by omega), pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
  let g : HabiroRing R := ⟨fun n ↦ Ideal.Quotient.mk _ (contract 2 (p n)), fun k n h ↦ by
    simp only
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨c, hc⟩ : qPochhammer ((X : R[X]) ^ 2) k ∣ p n - p k := by
      refine (qPochhammer_sq_dvd_qPochhammer_two_mul X k).trans ?_
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hp k,
        ← factor_proj f (show 2 * k ≤ 2 * n by omega), ← hp n, Ideal.Quotient.factor_mk]
    refine ⟨contract 2 c, ?_⟩
    have e : qPochhammer ((X : R[X]) ^ 2) k = Polynomial.expand R 2 (qPochhammer X k) := by
      rw [map_qPochhammer, Polynomial.expand_X]
    rw [sub_eq_iff_eq_add, mul_comm, ← contract_mul_expand two_ne_zero, ← e,
      ← contract_add two_ne_zero, mul_comm c, ← hc, sub_add_cancel]⟩
  refine ⟨g, HabiroRing.ext fun n ↦ ?_⟩
  have h : proj n f = Ideal.Quotient.mk _ (p n) := by
    rw [← factor_proj f (show n ≤ 2 * n by omega), ← hp, Ideal.Quotient.factor_mk]
  rw [map_add, map_mul, map_ofNat, proj_negVariable n f (hp n).symm, h,
    proj_expand 2 n g (p := contract 2 (p n)) rfl, ← map_add, key, map_mul, map_ofNat]

/-- Over `ℤ` the elements unchanged by `q ↦ -q` are those in `q ^ 2`. -/
theorem mem_range_expand_two_of_negVariable_eq {f : HabiroRing ℤ}
    (hf : negVariable f = f) : f ∈ (expand 2 : HabiroRing ℤ →+* _).range := by
  obtain ⟨g, hg⟩ := exists_add_negVariable_eq f
  rw [hf, ← two_mul] at hg
  have he : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℂ) = 1 := by simp
  have hne : (1 + PowerSeries.X : PowerSeries ℂ) ≠ 1 := by simp [PowerSeries.X_ne_zero]
  refine ⟨g, seriesValue_injective he hne ?_⟩
  have h := congrArg (seriesValue he) hg
  rw [map_mul, map_mul, map_ofNat] at h
  have h2 : (2 : PowerSeries ℂ) ≠ 0 := fun h0 ↦ by
    simpa only [map_ofNat, map_zero, OfNat.ofNat_ne_zero] using
      congrArg PowerSeries.constantCoeff h0
  exact (mul_left_cancel₀ h2 h).symm

end HabiroRing

end Canon

end
