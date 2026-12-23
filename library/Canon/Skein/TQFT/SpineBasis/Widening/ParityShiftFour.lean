import Canon.Skein.TQFT.SpineBasis

namespace WideningParityShift

open QuantumSl2

/-- `ε = 1` at `r = 4`. -/
theorem parityShift_four : parityShift 4 = 1 := by decide

/-- The source's assumption fails at `r = 4`: `4` is neither odd nor twice an odd number. -/
theorem not_odd_or_twice_odd_four : ¬ (Odd 4 ∨ ∃ m : ℕ, Odd m ∧ 4 = 2 * m) := by
  rintro (h | ⟨m, hm, h4⟩)
  · exact (by decide : ¬ Odd 4) h
  · obtain rfl : m = 2 := by omega
    exact (by decide : ¬ Odd 2) hm

/-- The printed cases come back: `ε = 0` at the odd `r = 3`, `ε = 1` at the twice odd `r = 6`. -/
theorem parityShift_three_six : parityShift 3 = 0 ∧ parityShift 6 = 1 := by decide

end WideningParityShift
