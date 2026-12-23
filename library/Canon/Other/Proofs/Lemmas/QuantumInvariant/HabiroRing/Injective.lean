import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Taylor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Injectivity of the expansion at `q = 1` and of evaluation at roots of unity

Habiro's Theorem 5.2 and Theorem 6.3 for the coefficient ring `ℤ`. If the expansion of `f` at `1`
vanishes, then so does its expansion at every root of unity, by induction on the order and
adjacency of roots whose ratio has prime power order; hence `f` is divisible by every `(q; q)ₙ`.
-/

open Polynomial Finset

namespace Canon.HabiroRing

lemma X_sub_C_pow_dvd_iff {R : Type*} [CommRing R] (a : R) (P : R[X]) (M : ℕ) :
    (X - C a) ^ M ∣ P ↔ ∀ k < M, (taylor a P).coeff k = 0 := by
  rw [← Polynomial.X_pow_dvd_iff, ← map_dvd_iff (taylorEquiv a)]
  simp [taylorEquiv]

lemma coeff_taylor_dvd {R : Type*} [CommRing R] (z a : R) (M k : ℕ) {P : R[X]}
    (h : (X - C z) ^ M ∣ P) : (a - z) ^ (M - k) ∣ (taylor a P).coeff k := by
  obtain ⟨U, rfl⟩ := h
  rw [taylor_mul, coeff_mul]
  refine dvd_sum fun ij hij => Dvd.dvd.mul_right ?_ _
  have hle : ij.1 ≤ k := by
    have := Finset.mem_antidiagonal.1 hij
    omega
  rw [taylor_pow, map_sub, taylor_X, taylor_C,
    show X + C a - C z = X + C (a - z) by rw [C_sub]; ring, coeff_X_add_C_pow]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _

lemma map_taylor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : R) (P : R[X]) :
    (taylor r P).map φ = taylor (φ r) (P.map φ) := by
  simp [taylor_apply, Polynomial.map_comp]

lemma pow_dvd_qPochhammer {ξ : ℂ} (n : ℕ) :
    (X - C ξ) ^ (n / orderOf ξ) ∣ qPochhammer (X : ℂ[X]) n := by
  rcases Nat.eq_zero_or_pos (orderOf ξ) with h0 | h0
  · simp [h0]
  have h : ∀ i ∈ (range n).filter (fun i => orderOf ξ ∣ i + 1),
      X - C ξ ∣ 1 - (X : ℂ[X]) ^ (i + 1) := fun i hi => by
    rw [dvd_iff_isRoot]
    simp [orderOf_dvd_iff_pow_eq_one.1 (mem_filter.1 hi).2]
  have := prod_dvd_prod_of_dvd (fun _ => X - C ξ) (fun i => 1 - (X : ℂ[X]) ^ (i + 1)) h
  rw [prod_const, Nat.card_multiples] at this
  exact this.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))

lemma rootMultiplicity_qPochhammer_le (ξ : ℂ) (n : ℕ) :
    (qPochhammer (X : ℂ[X]) n).roots.count ξ ≤ n / orderOf ξ := by
  classical
  have hne : ∀ i, (1 : ℂ[X]) - X ^ (i + 1) ≠ 0 := fun i h => by
    simpa using congrArg (Polynomial.eval 0) h
  have h1 : ∀ i, ((1 : ℂ[X]) - X ^ (i + 1)).roots.count ξ ≤
      if orderOf ξ ∣ i + 1 then 1 else 0 := by
    intro i
    have e : ((1 : ℂ[X]) - X ^ (i + 1)).roots = ((X : ℂ[X]) ^ (i + 1) - 1).roots := by
      rw [← roots_neg, neg_sub]
    split_ifs with hd
    · rw [e]
      exact Multiset.nodup_iff_count_le_one.1
        (nodup_roots (X_pow_sub_one_separable_iff.2 (by exact_mod_cast i.succ_ne_zero))) ξ
    · refine le_of_eq (Multiset.count_eq_zero.2 fun hm => hd ?_)
      have := (mem_roots (hne i)).1 hm
      simp [IsRoot, sub_eq_zero] at this
      exact orderOf_dvd_of_pow_eq_one this.symm
  rw [qPochhammer, roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => hne i), Multiset.count_bind,
    sum_map_val]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← card_filter, Nat.card_multiples]

/-- The adjacency step: vanishing of all expansions at `z` passes to `z * η` for `η` of prime
power order. -/
lemma pow_dvd_of_pow_dvd (f : HabiroRing ℤ) {z η : ℂ} {p e : ℕ} (hp : p.Prime)
    (hη : η ^ p ^ e = 1) (hz : IsOfFinOrder z)
    (h : ∀ n P, proj n f = Ideal.Quotient.mk _ P →
      (X - C z) ^ (n / orderOf z) ∣ P.map (Int.castRingHom ℂ))
    (n : ℕ) (P : ℤ[X]) (hP : proj n f = Ideal.Quotient.mk _ P) :
    (X - C (z * η)) ^ (n / orderOf (z * η)) ∣ P.map (Int.castRingHom ℂ) := by
  rw [X_sub_C_pow_dvd_iff]
  intro k hk
  refine eq_zero_of_forall_isIntegral_pow_mul hp.one_lt fun j => ?_
  let M := p ^ e * j + k
  obtain ⟨P', hP'⟩ := Ideal.Quotient.mk_surjective (proj (orderOf z * M + n) f)
  have hsame : (taylor (z * η) (P.map (Int.castRingHom ℂ))).coeff k =
      (taylor (z * η) (P'.map (Int.castRingHom ℂ))).coeff k := by
    have hd : qPochhammer X n ∣ P' - P := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← hP,
        ← factor_proj f (Nat.le_add_left n (orderOf z * M)), ← hP', Ideal.Quotient.factor_mk]
    have := map_dvd (mapRingHom (Int.castRingHom ℂ)) hd
    rw [map_qPochhammer, map_sub, coe_mapRingHom, map_X] at this
    have := (X_sub_C_pow_dvd_iff _ _ _).1 ((pow_dvd_qPochhammer (ξ := z * η) n).trans this) k hk
    rw [map_sub, coeff_sub, sub_eq_zero] at this
    exact this.symm
  have hdM : (X - C z) ^ M ∣ P'.map (Int.castRingHom ℂ) :=
    (pow_dvd_pow _ ((Nat.le_div_iff_mul_le hz.orderOf_pos).2 (by rw [mul_comm]; omega))).trans
      (h _ P' hP'.symm)
  let S := integralClosure ℤ ℂ
  have hzi : IsIntegral ℤ z :=
      IsIntegral.of_pow hz.orderOf_pos ((pow_orderOf_eq_one z).symm ▸ isIntegral_one)
  have hηi : IsIntegral ℤ η := IsIntegral.of_pow (pow_pos hp.pos e) (hη ▸ isIntegral_one)
  let zS : S := ⟨z, hzi⟩
  let ηS : S := ⟨η, hηi⟩
  have hdS : (X - C zS) ^ M ∣ P'.map (Int.castRingHom S) := by
    refine (map_dvd_map (algebraMap S ℂ) Subtype.coe_injective ((monic_X_sub_C zS).pow M)).1 ?_
    have e : (algebraMap S ℂ).comp (Int.castRingHom S) = Int.castRingHom ℂ := RingHom.ext_int _ _
    simpa [Polynomial.map_map, e, zS] using hdM
  obtain ⟨c, hc⟩ := coeff_taylor_dvd zS (zS * ηS) M k hdS
  obtain ⟨w, hw, hwe⟩ := exists_mem_adjoin_sub_one_pow_eq hp hη
  refine ⟨(c : ℂ) * z ^ (M - k) * w ^ j, ?_, ?_⟩
  · exact (c.2.mul (hzi.pow _)).mul
      ((IsIntegral.of_mem_of_fg _ hηi.fg_adjoin_singleton _ hw).pow _)
  · have hc' := congrArg (algebraMap S ℂ) hc
    rw [← coeff_map, map_taylor] at hc'
    simp only [Polynomial.map_map, map_mul, map_pow, map_sub,
      RingHom.ext_int ((algebraMap S ℂ).comp (Int.castRingHom S)) (Int.castRingHom ℂ)] at hc'
    rw [hsame, ← mul_assoc, mul_comm ((p : ℂ) ^ j), mul_assoc, ← mul_pow, ← hwe, ← pow_mul,
      show p ^ e * j = M - k by omega]
    rw [show algebraMap S ℂ zS = z from rfl, show algebraMap S ℂ ηS = η from rfl] at hc'
    rw [hc', show z * η - z = z * (η - 1) by ring, mul_pow]
    simp only [show algebraMap S ℂ c = (c : ℂ) from rfl]
    ring

/-- If the expansion at `1` vanishes, every expansion at a root of unity does. -/
lemma pow_dvd_of_taylorOne_eq_zero (f : HabiroRing ℤ) (hf : taylorOne f = 0) :
    ∀ (m : ℕ) (ξ : ℂ), IsOfFinOrder ξ → orderOf ξ = m → ∀ n P,
      proj n f = Ideal.Quotient.mk _ P →
      (X - C ξ) ^ (n / orderOf ξ) ∣ P.map (Int.castRingHom ℂ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ξ hξ hm
    rcases eq_or_ne m 1 with rfl | hm1
    · obtain rfl := orderOf_eq_one_iff.1 hm
      intro n P hP
      rw [X_sub_C_pow_dvd_iff]
      intro k hk
      rw [orderOf_one, Nat.div_one] at hk
      rw [← map_one (Int.castRingHom ℂ), ← map_taylor, coeff_map, ← coeff_taylorOne f hk hP, hf]
      simp
    · have hm0 : m ≠ 0 := hm ▸ hξ.orderOf_pos.ne'
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let m' := ordCompl[p] m
      let e := m.factorization p
      have hco : Nat.gcd (p ^ e) m' = 1 := (Nat.coprime_ordCompl hp hm0).pow_left e
      have hmul : p ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hξ0 : ξ ≠ 0 := fun h => by
        have h1 := pow_orderOf_eq_one ξ
        rw [hm, h, zero_pow hm0] at h1
        exact zero_ne_one h1
      have hξm : ξ ^ ((p ^ e : ℕ) * (m' : ℕ) : ℤ) = 1 := by
        rw [← Nat.cast_mul, zpow_natCast, hmul, ← hm, pow_orderOf_eq_one]
      let z := ξ ^ (((p ^ e : ℕ) : ℤ) * Nat.gcdA (p ^ e) m')
      let η := ξ ^ ((m' : ℤ) * Nat.gcdB (p ^ e) m')
      have heq : ξ = z * η := by
        rw [← zpow_add₀ hξ0, ← Nat.gcd_eq_gcd_ab, hco, Nat.cast_one, zpow_one]
      have hzm : z ^ m' = 1 := by
        rw [← zpow_natCast, ← zpow_mul, show ((p ^ e : ℕ) : ℤ) * Nat.gcdA (p ^ e) m' * m' =
          ((p ^ e : ℕ) * (m' : ℕ) : ℤ) * Nat.gcdA (p ^ e) m' by ring, zpow_mul, hξm, one_zpow]
      have hηp : η ^ p ^ e = 1 := by
        rw [← zpow_natCast, ← zpow_mul, show (m' : ℤ) * Nat.gcdB (p ^ e) m' * (p ^ e : ℕ) =
          ((p ^ e : ℕ) * (m' : ℕ) : ℤ) * Nat.gcdB (p ^ e) m' by ring, zpow_mul, hξm, one_zpow]
      have hm'0 : 0 < m' := Nat.ordCompl_pos p hm0
      have hz : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨m', hm'0, hzm⟩
      have hlt : orderOf z < m := by
        refine (orderOf_le_of_pow_eq_one hm'0 hzm).trans_lt ?_
        refine Nat.div_lt_self (Nat.pos_of_ne_zero hm0) ?_
        exact Nat.one_lt_pow (hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)).ne' hp.one_lt
      intro n P hP
      have := pow_dvd_of_pow_dvd f hp hηp hz (ih _ hlt z hz rfl) n P hP
      rwa [← heq] at this

/-- Habiro's Theorem 5.2 at `ζ = 1`: the expansion at `q = 1` determines an element of the Habiro
ring. -/
theorem taylorOne_injective : Function.Injective (taylorOne : HabiroRing ℤ → PowerSeries ℤ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => HabiroRing.ext fun n => ?_
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (proj n f)
  rw [← hP, map_zero, Ideal.Quotient.eq_zero_iff_dvd]
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  let Q : ℤ[X] := ∏ i ∈ range n, (X ^ (i + 1) - 1)
  have hQ : qPochhammer X n = (-1) ^ n * Q := by
    rw [qPochhammer, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun i _ =>
    monic_X_pow_sub_C (1 : ℤ) i.succ_ne_zero |> fun h => by simpa using h
  rw [hQ, IsUnit.mul_left_dvd ((isUnit_one.neg).pow n),
    ← map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hQm]
  have hq : (qPochhammer (X : ℤ[X]) n).map (Int.castRingHom ℂ) = qPochhammer X n := by
    rw [← coe_mapRingHom, map_qPochhammer, coe_mapRingHom, map_X]
  have hne : qPochhammer (X : ℂ[X]) n ≠ 0 := prod_ne_zero_iff.2 fun i _ h => by
    simpa using congrArg (Polynomial.eval 0) h
  have hdvd : qPochhammer (X : ℂ[X]) n ∣ P.map (Int.castRingHom ℂ) := by
    have hPne : P.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).2 hP0
    rw [IsAlgClosed.dvd_iff_roots_le_roots hne hPne, Multiset.le_iff_count]
    intro ξ
    refine (rootMultiplicity_qPochhammer_le ξ n).trans ?_
    rw [count_roots, le_rootMultiplicity_iff hPne]
    rcases Nat.eq_zero_or_pos (orderOf ξ) with h0 | h0
    · simp [h0]
    · exact pow_dvd_of_taylorOne_eq_zero f hf _ ξ (orderOf_pos_iff.1 h0) rfl n P hP.symm
  rw [← hq, hQ, Polynomial.map_mul] at hdvd
  exact (dvd_mul_left _ _).trans hdvd

/-- Habiro's Theorem 6.3, for the set of all roots of unity: an element of the Habiro ring is
determined by its values. -/
theorem eq_of_eval_eq {f g : HabiroRing ℤ}
    (h : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), eval ζ hζ f = eval ζ hζ g) : f = g := by
  refine taylorOne_injective (eq_of_hasPAdicValueAt fun p hp _ ζ hζ => ?_)
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, hζ.pow_eq_one⟩
  exact ⟨eval ζ hfin f, hasPAdicValueAt_taylorOne f hp (e := 1) (by simpa using hζ.pow_eq_one) hfin,
    h ζ hfin ▸ hasPAdicValueAt_taylorOne g hp (e := 1) (by simpa using hζ.pow_eq_one) hfin⟩

end Canon.HabiroRing
