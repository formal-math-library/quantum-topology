/-
Cauchy's theorem for semisimple Hopf algebras over the complex numbers: the primes of the dimension
are the primes of the exponent.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Statements
import Canon.Lemmas.Hopf.ExponentPrimes
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.Lemmas.Hopf.SweedlerPowerTrace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Cauchy's theorem for semisimple Hopf algebras

The exponent of a bialgebra is the order of the identity in the convolution algebra of its
endomorphisms. For a semisimple complex Hopf algebra the antipode is an involution, so that this
order is finite, its primes divide the dimension, and every prime of the dimension divides it.
-/

open Coalgebra WithConv

namespace Hopf

/-- **Cauchy's theorem for semisimple Hopf algebras.** Some Sweedler power of a semisimple complex
Hopf algebra is trivial, and the primes that divide the dimension are those that divide the
exponent.

Route: Larson–Radford (semisimple in characteristic zero implies involutory) is
`Hopf.isInvolutory_of_isSemisimpleRing`. That a prime dividing the dimension divides the exponent is
`Hopf.prime_dvd_of_convPow_id_eq_one`, with the three steps of the published proof. The cyclic
rotation of the invariants of a tensor power of the regular representation has its trace by the
first formula for the indicators (`Hopf.trace_antipode_comp_convPow_eq`). The dimension of these
invariants is a power of that of the algebra (`Hopf.invariantPowEquiv`). The published lemma on the
trace of an endomorphism of prime order is used for prime powers and trace one
(`LinearMap.not_dvd_finrank_of_pow_prime_pow_eq_one_of_trace_eq_one`). Departures: the number of
factors is a power of the prime that is one modulo the exponent, so that the trace is one without
the published corollary on the Sweedler powers of the integral. Of the Etingof–Gelaki theorem that
the exponent divides the cube of the dimension only a part is used, that the exponent is finite with
primes dividing the dimension; it is `Hopf.exists_convPow_id_eq_one_and_forall_prime_dvd`, by
determinants of the R-matrix of the Drinfeld double. -/
theorem prime_dvd_finrank_iff_dvd_exponent_proved
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      ∀ p : ℕ, p.Prime → (p ∣ Module.finrank ℂ H ↔ p ∣ exponent ℂ H) := by
  have hS := isInvolutory_of_isSemisimpleRing ℂ H
  obtain ⟨e, he, hpow, hsupp⟩ := exists_convPow_id_eq_one_and_forall_prime_dvd ℂ H hS
  refine ⟨⟨e, he, (convPow_id_eq_one_iff e).1 hpow⟩, fun p hp => ?_⟩
  have hexp : exponent ℂ H = orderOf (toConv (LinearMap.id : H →ₗ[ℂ] H)) := by
    simp only [exponent, sweedlerPower]
    exact sInf_convPow_id_eq_orderOf
  have hfin : IsOfFinOrder (toConv (LinearMap.id : H →ₗ[ℂ] H)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨e, he, hpow⟩
  rw [hexp]
  exact ⟨prime_dvd_of_convPow_id_eq_one hS hfin.orderOf_pos (pow_orderOf_eq_one _) hp,
    fun h => hsupp p hp (h.trans (orderOf_dvd_of_pow_eq_one hpow))⟩

end Hopf
