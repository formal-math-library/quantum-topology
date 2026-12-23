import Canon.RingTheory.WittVector.DeRhamWitt.Relative.CyclotomicRegime
import Mathlib.NumberTheory.Basic

universe u

namespace DeRhamWittCyclotomicRegimeSanity

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- In the cyclotomic regime `μ = [ε] - 1` is a non-zero-divisor of `A_inf(O)` (BMS §11.1.2).
It fails off the regime at `ε = 1` (`DeRhamWittRelativeSanity.not_isSMulRegular_mu_one`). -/
theorem isSMulRegular_mu {ε : PreTilt O p} (h : Ainf.CyclotomicRegime ε) :
    IsSMulRegular (Ainf O p) (Ainf.mu ε) :=
  h.muRegular

/-- The regime excludes `ε = 1`: at `ε = 1`, `μ = 0` and `W_r^n(D)` is forced to be `0`. -/
theorem ne_one {ε : PreTilt O p} (h : Ainf.CyclotomicRegime ε) : ε ≠ 1 := by
  rintro rfl
  obtain ⟨ζ, -, hpow, hsum, hcoeff⟩ := h.roots
  have h2 : (p : O) ∣ ζ 2 - 1 := by
    have h' : (1 : ModP O p) = Ideal.Quotient.mk _ (ζ 2) := (map_one _).symm.trans (hcoeff 2)
    rw [eq_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h'
    exact h'
  have h1 : ((p : O) ^ 2) ∣ ζ 1 - 1 := by
    have := dvd_sub_pow_of_dvd_sub h2 1
    rw [pow_one, one_pow, hpow 1] at this
    exact this
  have hi : ∀ i ∈ Finset.range p, ((p : O) ^ 2) ∣ ζ 1 ^ i - 1 := fun i _ => by
    have := sub_dvd_pow_sub_pow (ζ 1) 1 i
    rw [one_pow] at this
    exact h1.trans this
  have hs : ∑ i ∈ Finset.range p, (ζ 1 ^ i - 1) = -(p : O) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub]
  obtain ⟨c, hc⟩ := Finset.dvd_sum hi
  rw [hs] at hc
  have hu : (p : O) * (1 + p * c) = (p : O) * 0 := by
    rw [mul_zero, mul_add, mul_one, ← mul_assoc, ← sq, ← hc, add_neg_cancel]
  have h0 : 1 + (p : O) * c = 0 := h.torsionFree hu
  exact (Fact.out : ¬IsUnit (p : O))
    (IsUnit.of_mul_eq_one (-c) (by rw [mul_neg, ← add_eq_zero_iff_neg_eq'.mp h0]))

end DeRhamWittCyclotomicRegimeSanity

