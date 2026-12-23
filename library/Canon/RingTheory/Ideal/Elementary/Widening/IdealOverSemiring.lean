import Canon.RingTheory.Ideal.Elementary
import Mathlib.RingTheory.Ideal.Span

namespace IdealElementaryWidening

/-- The ideal `(2)` of the semiring `ℕ` contains `4` and not `1`; and `ℕ` is not a ring: no
natural number `b` has `1 + b = 0`. -/
theorem ideal_nat_span_two :
    (4 : ℕ) ∈ Ideal.span ({2} : Set ℕ) ∧ (1 : ℕ) ∉ Ideal.span ({2} : Set ℕ) ∧
      ¬ ∃ b : ℕ, 1 + b = 0 := by
  refine ⟨Ideal.mem_span_singleton.mpr ⟨2, rfl⟩, fun h => ?_, fun ⟨b, hb⟩ => by omega⟩
  have h2 := Nat.le_of_dvd one_pos (Ideal.mem_span_singleton.mp h)
  omega

/-- Over a commutative ring, as in the source, an ideal is an additive subgroup: it is closed
under negation. -/
theorem ideal_neg_mem (R : Type*) [CommRing R] (I : Ideal R) {a : R} (ha : a ∈ I) : -a ∈ I :=
  I.neg_mem ha

end IdealElementaryWidening
