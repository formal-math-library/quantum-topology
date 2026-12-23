import Canon.Other.Proofs.Skein.Stated.Tangle

/-!
# The times of the ends of an arc of a tangle

The ends of an arc are at times zero and one, so they lie in the unit interval.
-/

noncomputable section

open Set

namespace Canon.Skein

lemma endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

end Canon.Skein

end
