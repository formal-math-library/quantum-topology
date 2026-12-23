import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Injective
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Roots of unity of orders `d p ^ k` separate the Habiro ring

An element that vanishes at roots of unity of the orders `d p ^ k`, for large `k`, `d` equal to `1`
or a prime and `p` a prime not dividing `d`, is zero: its expansion at a root `z` of order `d`
vanishes, since every coefficient is divisible by every power of `p`, and adjacency carries this
to the expansion at `1`.

## Main results

* `Canon.HabiroRing.eq_of_eval_eq_at_orders`
-/

open Polynomial Finset

namespace Canon.HabiroRing

/-- If an element vanishes at one root of unity, then so it does at all roots of the same order. -/
lemma eval_eq_zero_of_orderOf_eq {f : HabiroRing ℤ} {x y : ℂ} (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (ho : orderOf x = orderOf y) (h : eval x hx f = 0) :
    eval y hy f = 0 := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (proj (orderOf x) f)
  rw [eval_eq_aeval hx f le_rfl hP.symm] at h
  rw [eval_eq_aeval hy f ho.ge hP.symm]
  have hx' : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.orderOf x
  have hy' : IsPrimitiveRoot y (orderOf x) := ho ▸ IsPrimitiveRoot.orderOf y
  have hmin : minpoly ℤ y = minpoly ℤ x := by
    rw [← Polynomial.cyclotomic_eq_minpoly hx' hx.orderOf_pos,
      ← Polynomial.cyclotomic_eq_minpoly hy' hx.orderOf_pos]
  obtain ⟨U, hU⟩ := minpoly.isIntegrallyClosed_dvd
    (hx'.isIntegral hx.orderOf_pos) h
  rw [hU, map_mul, ← hmin, minpoly.aeval, zero_mul]

/-- If an element vanishes at all roots `z η`, `η` of order `p ^ k` for large `k`, then all its
expansions at `z` vanish. -/
lemma pow_dvd_of_eval_eq_zero (f : HabiroRing ℤ) {z : ℂ} {p K : ℕ} (hp : p.Prime)
    (hz : IsOfFinOrder z)
    (h : ∀ k, K ≤ k → ∀ η : ℂ, IsPrimitiveRoot η (p ^ k) → ∀ hfin : IsOfFinOrder (z * η),
      eval (z * η) hfin f = 0)
    (n : ℕ) (P : ℤ[X]) (hP : proj n f = Ideal.Quotient.mk _ P) :
    (X - C z) ^ (n / orderOf z) ∣ P.map (Int.castRingHom ℂ) := by
  classical
  rw [X_sub_C_pow_dvd_iff]
  intro j hj
  induction j using Nat.strong_induction_on generalizing n P with
  | _ j ih =>
  refine eq_zero_of_forall_isIntegral_pow_mul hp.one_lt fun e => ?_
  let S := integralClosure ℤ ℂ
  have hzi : IsIntegral ℤ z :=
    IsIntegral.of_pow hz.orderOf_pos ((pow_orderOf_eq_one z).symm ▸ isIntegral_one)
  let zS : S := ⟨z, hzi⟩
  -- the roots of the orders `p ^ k`, `K + 1 ≤ k ≤ K + e`
  let ks := Finset.Icc (K + 1) (K + e)
  let Q : ℂ[X] := ∏ k ∈ ks, ∏ η ∈ primitiveRoots (p ^ k) ℂ, (X - C (z * η))
  let m := n + orderOf z * p ^ (K + e)
  obtain ⟨P', hP'⟩ := Ideal.Quotient.mk_surjective (proj m f)
  have hnm : n ≤ m := Nat.le_add_right _ _
  have hjm : j < m / orderOf z := hj.trans_le (Nat.div_le_div_right hnm)
  have hsame : (taylor z (P.map (Int.castRingHom ℂ))).coeff j =
      (taylor z (P'.map (Int.castRingHom ℂ))).coeff j := by
    have hd : qPochhammer X n ∣ P' - P := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← hP, ← factor_proj f hnm, ← hP',
        Ideal.Quotient.factor_mk]
    have := map_dvd (mapRingHom (Int.castRingHom ℂ)) hd
    rw [map_qPochhammer, map_sub, coe_mapRingHom, map_X] at this
    have := (X_sub_C_pow_dvd_iff _ _ _).1 ((pow_dvd_qPochhammer (ξ := z) n).trans this) j hj
    rw [map_sub, coeff_sub, sub_eq_zero] at this
    exact this.symm
  have hz' : z ≠ 0 := hz.isUnit.ne_zero
  -- the roots and the lower coefficients
  have hz0 : (X - C z) ^ j ∣ P'.map (Int.castRingHom ℂ) :=
    (X_sub_C_pow_dvd_iff _ _ _).2 fun i hi => ih i hi m P' hP'.symm (hi.trans hjm)
  have hroot : ∀ k ∈ ks, ∀ η ∈ primitiveRoots (p ^ k) ℂ,
      z ≠ z * η ∧ (P'.map (Int.castRingHom ℂ)).IsRoot (z * η) := by
    intro k hk η hη
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have hη' := (mem_primitiveRoots (pow_pos hp.pos k)).1 hη
    have h1 : η ≠ 1 := hη'.ne_one (Nat.one_lt_pow (by omega) hp.one_lt)
    refine ⟨fun e => h1 (mul_left_cancel₀ hz' (by rw [← e, mul_one])), ?_⟩
    have hηf : IsOfFinOrder η :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos hp.pos k, hη'.pow_eq_one⟩
    have hfin : IsOfFinOrder (z * η) := (Commute.all z η).isOfFinOrder_mul hz hηf
    have hle : orderOf (z * η) ≤ m := by
      refine (orderOf_le_of_pow_eq_one (Nat.mul_pos hz.orderOf_pos (pow_pos hp.pos k)) ?_).trans
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hk2)).trans (Nat.le_add_left _ n))
      rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm (orderOf z), pow_mul,
        hη'.pow_eq_one, one_pow, one_mul]
    have := h k (by omega) η hη' hfin
    rw [eval_eq_aeval hfin f hle hP'.symm] at this
    rwa [IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def]
  have hQdvd : Q ∣ P'.map (Int.castRingHom ℂ) := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) fun k hk =>
      Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) fun η hη =>
        dvd_iff_isRoot.2 (hroot k hk η hη).2
    · refine IsCoprime.prod_left fun x hx => IsCoprime.prod_right fun y hy => ?_
      refine isCoprime_X_sub_C_of_isUnit_sub ?_
      have hx' := (mem_primitiveRoots (pow_pos hp.pos a)).1 hx
      have hy' := (mem_primitiveRoots (pow_pos hp.pos b)).1 hy
      refine (sub_ne_zero.2 fun e => hab ?_).isUnit
      rw [mul_right_inj' hz'] at e
      exact Nat.pow_right_injective hp.two_le (hx'.unique (e ▸ hy'))
    · refine isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.2 fun e => hab ?_).isUnit)
      exact mul_left_cancel₀ hz' e
  have hcop : IsCoprime ((X - C z) ^ j) Q :=
    (IsCoprime.prod_right fun k hk => IsCoprime.prod_right fun η hη =>
      isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.2 (hroot k hk η hη).1).isUnit)).pow_left
  -- the same over the integral closure
  let QS : S[X] := ∏ k ∈ ks, ∏ η ∈ (primitiveRoots (p ^ k) ℂ).attach,
    (X - C (zS * ⟨η.1, ((mem_primitiveRoots (pow_pos hp.pos k)).1 η.2).isIntegral
      (pow_pos hp.pos k)⟩))
  have hQS : QS.map (algebraMap S ℂ) = Q := by
    simp only [QS, Polynomial.map_prod, Polynomial.map_sub, map_X, Polynomial.map_C]
    exact Finset.prod_congr rfl fun k _ =>
      Finset.prod_attach (primitiveRoots (p ^ k) ℂ) fun η => X - C (z * η)
  have hmon : ((X - C zS) ^ j * QS).Monic :=
    ((monic_X_sub_C zS).pow j).mul
      (monic_prod_of_monic _ _ fun k _ => monic_prod_of_monic _ _ fun η _ => monic_X_sub_C _)
  have hdS : (X - C zS) ^ j * QS ∣ P'.map (Int.castRingHom S) := by
    refine (map_dvd_map (algebraMap S ℂ) Subtype.coe_injective hmon).1 ?_
    rw [Polynomial.map_mul, hQS, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      Polynomial.map_map, RingHom.ext_int ((algebraMap S ℂ).comp (Int.castRingHom S))
        (Int.castRingHom ℂ)]
    exact hcop.mul_dvd hz0 hQdvd
  obtain ⟨U, hU⟩ := hdS
  have hval : ∀ k ∈ ks, ∏ η ∈ primitiveRoots (p ^ k) ℂ, (z - z * η) =
      z ^ (p ^ k).totient * p := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    have : Fact p.Prime := ⟨hp⟩
    have h1 := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp _ (pow_ne_zero (k + 1) hp.ne_zero))
    have h2 := congrArg (Polynomial.eval 1) h1
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at h2
    simp only [eval_sub, eval_X, eval_C] at h2
    rw [h2, ← (Complex.isPrimitiveRoot_exp _ (pow_ne_zero (k + 1) hp.ne_zero)).card_primitiveRoots,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun η _ => by ring
  refine ⟨(∏ k ∈ ks, z ^ (p ^ k).totient) * (U.eval zS : S), ?_, ?_⟩
  · exact (IsIntegral.prod _ fun k _ => hzi.pow _).mul (U.eval zS).2
  · have hc : (taylor z (P'.map (Int.castRingHom ℂ))).coeff j =
        Q.eval z * (U.map (algebraMap S ℂ)).eval z := by
      have e : P'.map (Int.castRingHom ℂ) =
          (X - C z) ^ j * (Q * U.map (algebraMap S ℂ)) := by
        rw [← RingHom.ext_int ((algebraMap S ℂ).comp (Int.castRingHom S)) (Int.castRingHom ℂ),
          ← Polynomial.map_map, hU, Polynomial.map_mul, Polynomial.map_mul, hQS,
          Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, mul_assoc]
        rfl
      rw [e, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
        coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, taylor_coeff_zero, eval_mul]
    have hUe : (U.map (algebraMap S ℂ)).eval z = ((U.eval zS : S) : ℂ) := by
      rw [show z = algebraMap S ℂ zS from rfl, eval_map, eval₂_at_apply]
      rfl
    rw [hsame, hc, hUe, show Q.eval z = (∏ k ∈ ks, z ^ (p ^ k).totient) * (p : ℂ) ^ e by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_congr rfl hval, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show K + e + 1 - (K + 1) = e by omega]]
    ring

/-- Two elements that agree, for a prime `p` not dividing `d` and all large `k`, at some root of
unity of order `d p ^ k` are equal, when `d` is `1` or a prime. -/
theorem eq_of_eval_eq_at_orders {f g : HabiroRing ℤ} {d p K : ℕ} (hd : d = 1 ∨ d.Prime)
    (hp : p.Prime) (hpd : ¬ p ∣ d)
    (h : ∀ k, K ≤ k → ∃ (ξ : ℂ) (hξ : IsOfFinOrder ξ), orderOf ξ = d * p ^ k ∧
      eval ξ hξ f = eval ξ hξ g) : f = g := by
  rw [← sub_eq_zero]
  set F := f - g
  have hd0 : 0 < d := by rcases hd with rfl | hd; exacts [one_pos, hd.pos]
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd0.ne'
  have hzf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd0, hz.pow_eq_one⟩
  have hzero : ∀ k, K ≤ k → ∀ η : ℂ, IsPrimitiveRoot η (p ^ k) → ∀ hfin : IsOfFinOrder (z * η),
      eval (z * η) hfin F = 0 := by
    intro k hk η hη hfin
    obtain ⟨ξ, hξ, ho, he⟩ := h k hk
    refine eval_eq_zero_of_orderOf_eq hξ hfin ?_ (by rw [map_sub, he, sub_self])
    rw [ho, (Commute.all z η).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [← hz.eq_orderOf, ← hη.eq_orderOf]
    · rw [← hz.eq_orderOf, ← hη.eq_orderOf]
      exact ((hp.coprime_iff_not_dvd.2 hpd).symm.pow_right k)
  have hdvd := pow_dvd_of_eval_eq_zero F hp hzf hzero
  refine taylorOne_injective (?_ : taylorOne F = taylorOne 0) |>.trans rfl
  rw [map_zero]
  refine PowerSeries.ext fun k => ?_
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) F)
  have hone : (X - C (1 : ℂ)) ^ (k + 1) ∣ P.map (Int.castRingHom ℂ) := by
    rcases hd with rfl | hd
    · have hz1 : z = 1 := IsPrimitiveRoot.one_right_iff.1 hz
      simpa [hz1] using hdvd (k + 1) P hP.symm
    · have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ (hz.ne_zero hd0.ne')
      have := pow_dvd_of_pow_dvd F (η := z⁻¹) (e := 1) hd
        (by rw [pow_one, inv_pow, hz.pow_eq_one, inv_one]) hzf hdvd (k + 1) P hP.symm
      rwa [hz', orderOf_one, Nat.div_one] at this
  rw [map_zero, coeff_taylorOne F k.lt_succ_self hP.symm]
  have := (X_sub_C_pow_dvd_iff _ _ _).1 hone k k.lt_succ_self
  rw [← map_one (Int.castRingHom ℂ), ← map_taylor, coeff_map] at this
  exact Int.cast_eq_zero.1 this

end Canon.HabiroRing
