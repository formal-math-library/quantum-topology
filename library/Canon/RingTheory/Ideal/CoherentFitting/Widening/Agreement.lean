import Canon.RingTheory.Ideal.CoherentFitting
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- An ideal of a local ring whose radical is the maximal ideal is primary in the printed sense:
it is not the whole ring, and every zero divisor of the quotient ring is nilpotent. -/
theorem primary_printed_of_radical_eq_maximalIdeal {I : Ideal R}
    (h : I.radical = maximalIdeal R) :
    I ≠ ⊤ ∧ ∀ a : R ⧸ I, (∃ b : R ⧸ I, b ≠ 0 ∧ a * b = 0) → IsNilpotent a := by
  have hP := Ideal.isPrimary_iff.1
    (Ideal.isPrimary_of_isMaximal_radical (h ▸ maximalIdeal.isMaximal R))
  refine ⟨hP.1, ?_⟩
  rintro a ⟨b, hb, hab⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm] at hab
  rcases hP.2 hab with hs | ⟨k, hk⟩
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.2 hs) hb
  · exact ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk⟩

/-- A system of parameters generates a primary ideal (Mathlib's `Ideal.IsPrimary`): its radical
is the maximal ideal. -/
theorem IsSystemOfParameters.isPrimary {n : ℕ} {x : Fin n → R} (hx : IsSystemOfParameters x) :
    (Ideal.span (Set.range x)).IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical (hx.2 ▸ maximalIdeal.isMaximal R)

/-- A system of parameters generates a primary ideal in the printed sense: the ideal is not the
whole ring, and every zero divisor of the quotient by it is nilpotent. -/
theorem IsSystemOfParameters.primary_printed {n : ℕ} {x : Fin n → R}
    (hx : IsSystemOfParameters x) :
    Ideal.span (Set.range x) ≠ ⊤ ∧ ∀ a : R ⧸ Ideal.span (Set.range x),
      (∃ b : R ⧸ Ideal.span (Set.range x), b ≠ 0 ∧ a * b = 0) → IsNilpotent a :=
  primary_printed_of_radical_eq_maximalIdeal hx.2

end IsLocalRing
