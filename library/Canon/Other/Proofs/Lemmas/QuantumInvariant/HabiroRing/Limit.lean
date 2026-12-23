import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.SeriesValue
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Limits in the Habiro ring

A sequence of elements with differences divisible by `(q; q)ₙ` of growing index has a limit, also
for the symbols in a positive power of `q`, and the limit is recognised by its value at a series.

## Main statements

* `Canon.HabiroRing.exists_forall_dvd_of_proj_eq_zero`
* `Canon.HabiroRing.exists_forall_eventually_dvd_sub`
* `Canon.HabiroRing.forall_eventually_dvd_sub_of_seriesValue`
-/

open Polynomial Finset Filter

namespace Canon

variable {R : Type*} [CommRing R]

/-- A finite product of factors `1 - q ^ m` divides `(q; q)ₙ` for large `n`. -/
lemma exists_forall_prod_dvd_qPochhammer {ι : Type*} (q : R) (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) :
    ∃ n, ∀ N, n ≤ N → ∏ i ∈ s, (1 - q ^ m i) ∣ qPochhammer q N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun N _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨n, hn⟩ := ih fun j hj ↦ hm j (Finset.mem_insert_of_mem hj)
    refine ⟨m i * (n + 1), fun N hN ↦ ?_⟩
    have hmi : n + 1 ≤ m i * (n + 1) :=
      Nat.le_mul_of_pos_left _ (hm i (Finset.mem_insert_self i s))
    rw [Finset.prod_insert hi, qPochhammer,
      ← Finset.prod_range_mul_prod_Ico _ (show n ≤ N by omega), mul_comm]
    refine mul_dvd_mul (hn n le_rfl) ?_
    have h1 : (1 - q ^ m i) ∣ (1 - q ^ (m i * (n + 1))) := by
      rw [pow_mul]
      exact one_sub_dvd_one_sub_pow _ _
    refine h1.trans ?_
    convert Finset.dvd_prod_of_mem (fun j ↦ 1 - q ^ (j + 1))
      (show m i * (n + 1) - 1 ∈ Finset.Ico n N from Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      using 3
    omega

/-- `(q; q)ₙ` divides the symbol of the same index in a power of `q`. -/
lemma qPochhammer_dvd_qPochhammer_pow (q : R) (d n : ℕ) :
    qPochhammer q n ∣ qPochhammer (q ^ d) n :=
  prod_dvd_prod_of_dvd _ _ fun i _ ↦ by
    rw [← pow_mul, mul_comm d, pow_mul]
    exact one_sub_dvd_one_sub_pow _ _

namespace HabiroRing

/-- An element that vanishes modulo `(q; q)ₙ` for large `n` is a multiple of `(q ^ d; q ^ d)ₘ`. -/
theorem exists_forall_dvd_of_proj_eq_zero {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ n, ∀ x : HabiroRing R, proj n x = 0 → qPochhammer (q R ^ d) M ∣ x := by
  classical
  choose n hn using fun i ↦ exists_forall_prod_dvd_qPochhammer (X : R[X])
    ((range M).disjSum (range i)) (Sum.elim (fun j ↦ d * (j + 1)) fun j ↦ j + 1) (by
      rintro (j | j) -
      exacts [Nat.mul_pos hd j.succ_pos, j.succ_pos])
  set K : ℕ → ℕ := fun i ↦ i + ∑ j ∈ range (i + 1), n j with hK
  have hdvd : ∀ i, qPochhammer ((X : R[X]) ^ d) M * qPochhammer X i ∣ qPochhammer X (K i) :=
    fun i ↦ by
      have := hn i (K i) (le_trans (single_le_sum (f := n) (fun _ _ ↦ zero_le)
        (self_mem_range_succ i)) (Nat.le_add_left _ _))
      simpa [qPochhammer, prod_disjSum, pow_mul] using this
  refine ⟨K 0, fun x hx ↦ ?_⟩
  choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (proj (K i) x)
  let P : ℕ → R[X] := fun i ↦ if i = 0 then 0 else p i
  have hP : ∀ i, Ideal.Quotient.mk _ (P i) = proj (K i) x := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | h
    · rw [show P 0 = 0 from rfl, map_zero, hx]
    · simp [P, h, hp]
  have hmono : ∀ i, K i ≤ K (i + 1) := fun i ↦ by
    simp only [hK, sum_range_succ _ (i + 1)]
    omega
  have hd' : ∀ i, qPochhammer ((X : R[X]) ^ d) M * qPochhammer X i ∣ P (i + 1) - P i := fun i ↦ by
    refine (hdvd i).trans ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hP i, ← factor_proj x (hmono i),
      ← hP (i + 1), Ideal.Quotient.factor_mk]
  choose c hc using hd'
  refine ⟨series fun i ↦ ofPolynomial (c i), HabiroRing.ext fun m ↦ ?_⟩
  rw [map_mul, map_qPochhammer, map_pow, q, proj_ofPolynomial, proj_series, ← map_pow,
    ← map_qPochhammer, mul_sum]
  simp only [proj_ofPolynomial, ← map_mul, ← map_sum]
  have hsum : ∑ i ∈ range m, qPochhammer ((X : R[X]) ^ d) M * (c i * qPochhammer X i) = P m := by
    rw [sum_congr rfl fun i _ ↦ show _ = P (i + 1) - P i by rw [hc i]; ring, sum_range_sub,
      show P 0 = 0 from rfl, sub_zero]
  rw [hsum, ← factor_proj x (show m ≤ K m from Nat.le_add_right _ _), ← hP m,
    Ideal.Quotient.factor_mk]

/-- A sequence whose differences are divisible by `(q; q)ₙ` of growing index has a limit. -/
theorem exists_forall_eventually_dvd_sub {d : ℕ} (hd : 0 < d) {a : ℕ → HabiroRing R}
    (ha : ∀ N, ∀ᶠ n in atTop, qPochhammer (q R) N ∣ a (n + 1) - a n) :
    ∃ L, ∀ M, ∀ᶠ n in atTop, qPochhammer (q R ^ d) M ∣ L - a n := by
  choose n hn using fun N ↦ eventually_atTop.1 (ha N)
  have hconst : ∀ N, ∀ m, n N ≤ m → proj N (a m) = proj N (a (n N)) := fun N m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      obtain ⟨c, hc⟩ := hn N m hm
      have : proj N (qPochhammer (q R) N) = 0 := by
        rw [q, ← map_qPochhammer, proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem]
        exact qPochhammer_mem_qPochhammerIdeal le_rfl
      rw [← ih, ← sub_eq_zero, ← map_sub, hc, map_mul, this, zero_mul]
  refine ⟨⟨fun N ↦ proj N (a (n N)), fun M N h ↦ ?_⟩, fun M ↦ ?_⟩
  · simp only
    rw [← hconst M (max (n M) (n N)) (le_max_left _ _),
      ← hconst N (max (n M) (n N)) (le_max_right _ _)]
    exact factor_proj _ h
  · obtain ⟨m, hm⟩ := exists_forall_dvd_of_proj_eq_zero (R := R) hd M
    refine eventually_atTop.2 ⟨n m, fun i hi ↦ hm _ ?_⟩
    exact (map_sub (proj m) _ _).trans (sub_eq_zero.2 (hconst m i hi).symm)

/-- An element that the values at a series take for the limit is the limit. -/
theorem forall_eventually_dvd_sub_of_seriesValue {e : PowerSeries ℂ}
    (he : PowerSeries.constantCoeff e = 1) (hne : e ≠ 1) {d : ℕ} (hd : 0 < d)
    {a : ℕ → HabiroRing ℤ}
    (ha : ∀ N, ∀ᶠ n in atTop, qPochhammer (q ℤ) N ∣ a (n + 1) - a n) {z : HabiroRing ℤ}
    (hz : ∀ M, ∀ᶠ n in atTop,
      (PowerSeries.X : PowerSeries ℂ) ^ M ∣ seriesValue he z - seriesValue he (a n)) :
    ∀ M, ∀ᶠ n in atTop, qPochhammer (q ℤ ^ d) M ∣ z - a n := by
  obtain ⟨L, hL⟩ := exists_forall_eventually_dvd_sub hd ha
  suffices z = L from this ▸ hL
  refine seriesValue_injective he hne (PowerSeries.ext fun k ↦ ?_)
  obtain ⟨n, hn, hn'⟩ := ((hL (k + 1)).and (hz (k + 1))).exists
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ qPochhammer (e ^ d) (k + 1) := by
    rw [qPochhammer, ← card_range (k + 1), ← prod_const, card_range]
    exact prod_dvd_prod_of_dvd _ _ fun i _ ↦ PowerSeries.X_dvd_iff.2 (by simp [he])
  obtain ⟨c, hc⟩ := hn
  have hL' : (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ seriesValue he L - seriesValue he (a n) := by
    rw [← map_sub, hc, map_mul, map_qPochhammer, map_pow, seriesValue_q]
    exact hX.mul_right _
  have h := PowerSeries.X_pow_dvd_iff.1 (dvd_sub hn' hL') k k.lt_succ_self
  rwa [sub_sub_sub_cancel_right, map_sub, sub_eq_zero] at h

end HabiroRing

end Canon
