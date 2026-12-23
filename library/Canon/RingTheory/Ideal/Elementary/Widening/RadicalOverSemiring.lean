import Canon.RingTheory.Ideal.Elementary
import Mathlib.RingTheory.Ideal.Operations

namespace IdealElementaryWidening

/-- In the commutative semiring `ℕ`, `2` lies in the radical of `(4)` (as `2 ^ 2 = 4`) but not in
`(4)`; and `ℕ` is not a ring: no natural number `b` has `1 + b = 0`. -/
theorem radical_nat_span_four :
    (2 : ℕ) ∈ (Ideal.span ({4} : Set ℕ)).radical ∧ (2 : ℕ) ∉ Ideal.span ({4} : Set ℕ) ∧
      ¬ ∃ b : ℕ, 1 + b = 0 := by
  refine ⟨Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr (by norm_num)⟩,
    fun h => ?_, fun ⟨b, hb⟩ => by omega⟩
  have h4 := Nat.le_of_dvd two_pos (Ideal.mem_span_singleton.mp h)
  omega

/-- Over a commutative ring, as in the source, the radical is the set of `a` with `a ^ n ∈ I`
for some `n`: in `ℤ`, `-2` lies in the radical of `(4)`. -/
theorem radical_int_span_four : (-2 : ℤ) ∈ (Ideal.span ({4} : Set ℤ)).radical :=
  Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr (by norm_num)⟩

end IdealElementaryWidening
