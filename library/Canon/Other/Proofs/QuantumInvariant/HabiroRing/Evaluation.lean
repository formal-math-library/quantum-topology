import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Evaluation and expansion of elements of the Habiro ring

The evaluations of the Habiro ring at elements of finite order and its expansion at `q = 1`, a
power series whose variable plays the role of `q - 1`.
-/

open Polynomial Finset

namespace Canon

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_zero_of_orderOf_le {A : Type*} [CommRing A] {q : A} (hq : IsOfFinOrder q)
    {n : ℕ} (h : orderOf q ≤ n) : qPochhammer q n = 0 := by
  refine prod_eq_zero (i := orderOf q - 1) (mem_range.2 ?_) ?_
  · have := hq.orderOf_pos
    omega
  · rw [Nat.sub_add_cancel hq.orderOf_pos, pow_orderOf_eq_one, sub_self]

namespace HabiroRing

section Eval

variable {A : Type*} [CommRing A] [Algebra R A]

lemma aeval_eq_zero_of_mem {x : A} (hx : IsOfFinOrder x) {p : R[X]}
    (hp : p ∈ qPochhammerIdeal R (orderOf x)) : aeval x p = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
  rw [map_mul, map_qPochhammer, aeval_X, qPochhammer_eq_zero_of_orderOf_le hx le_rfl, zero_mul]

/-- Evaluation of the Habiro ring at an element `x` of finite order, in particular at a complex
root of unity: reduce modulo `(q; q)ₙ` for `n` the order of `x`, then put `q = x`.


-/
noncomputable def eval (x : A) (hx : IsOfFinOrder x) : HabiroRing R →+* A :=
  (Ideal.Quotient.lift (qPochhammerIdeal R (orderOf x)) (aeval (R := R) x).toRingHom
    fun _ hp => aeval_eq_zero_of_mem hx hp).comp (proj (orderOf x))

end Eval

section Taylor

lemma coeff_taylor_eq_of_mk_eq {k n : ℕ} (hk : k < n) {p p' : R[X]}
    (h : Ideal.Quotient.mk (qPochhammerIdeal R n) p = Ideal.Quotient.mk _ p') :
    (taylor 1 p).coeff k = (taylor 1 p').coeff k := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  have hdvd : X ^ n ∣ taylor 1 p - taylor 1 p' := by
    rw [← map_sub, hc, taylor_mul]
    exact (X_pow_dvd_taylor_qPochhammer n).mul_right _
  simpa [sub_eq_zero] using Polynomial.X_pow_dvd_iff.1 hdvd k hk

/-- The coefficient of `(q - 1) ^ k` in a representative modulo `(q; q)ₖ₊₁`, which does not
depend on the representative. -/
noncomputable def taylorCoeff (k : ℕ) (f : R[X] ⧸ qPochhammerIdeal R (k + 1)) : R :=
  Quotient.liftOn' f (fun p => (taylor 1 p).coeff k) fun _ _ h =>
    coeff_taylor_eq_of_mk_eq k.lt_succ_self (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.2
      ((Submodule.quotientRel_def _).1 h))

lemma taylorCoeff_proj (f : HabiroRing R) {k n : ℕ} (hk : k < n) {p : R[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    taylorCoeff k (proj (k + 1) f) = (taylor 1 p).coeff k := by
  rw [← factor_proj f (Nat.succ_le_of_lt hk), hp, Ideal.Quotient.factor_mk]
  rfl

/-- The expansion of an element of the Habiro ring at `q = 1`, a power series in `q - 1`: the
coefficient of degree `k` is that of any representative modulo `(q; q)ₙ` with `k < n`.



-/
noncomputable def taylorOne : HabiroRing R →+* PowerSeries R where
  toFun f := PowerSeries.mk fun k => taylorCoeff k (proj (k + 1) f)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, taylorCoeff_proj 1 k.lt_succ_self (p := 1) (by simp)]
    simp [PowerSeries.coeff_one, coeff_one]
  map_zero' := by
    ext k
    rw [PowerSeries.coeff_mk, taylorCoeff_proj 0 k.lt_succ_self (p := 0) (by simp)]
    simp
  map_add' f g := by
    ext k
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) f)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) g)
    simp only [map_add, PowerSeries.coeff_mk]
    rw [← map_add, taylorCoeff_proj (f + g) k.lt_succ_self (p := a + b) (by simp [ha, hb]),
      taylorCoeff_proj f k.lt_succ_self ha.symm, taylorCoeff_proj g k.lt_succ_self hb.symm]
    simp
  map_mul' f g := by
    ext k
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) f)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) g)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      taylorCoeff_proj (f * g) k.lt_succ_self (p := a * b) (by simp [ha, hb]), taylor_mul,
      coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      taylorCoeff_proj f (show ij.1 < k + 1 by omega) ha.symm,
      taylorCoeff_proj g (show ij.2 < k + 1 by omega) hb.symm]

end Taylor

end HabiroRing

end Canon
