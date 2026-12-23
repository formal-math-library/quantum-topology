import Canon.Topology.Knot.ColoredJones.Partition
import Mathlib.RingTheory.Algebraic.Basic

noncomputable section

open Polynomial QuantumSl2

namespace HabiroPDoublePrimeWidening

/-- The unit `2` of `ℚ`.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n-2. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The definition evaluated at `k = ℚ`, `v = 2`: `P_1'' = (32/945)(V₁ - 5/2)`.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n-2. -/
theorem habiroPDoublePrime_two_one :
    habiroPDoublePrime two 1 = C (32 / 945 : ℚ) * (X - C (5 / 2 : ℚ)) := by
  have h3 : balancedFallingProd two ((2 * 1 + 1 : ℕ) : ℤ) (2 * 1) = 945 / 32 := by
    simp [balancedFallingProd, balancedNum, Finset.prod_range_succ, two]
    norm_num
  have hP : habiroP two 1 = X - C (5 / 2 : ℚ) := by
    simp [habiroP, two]
    rw [← C_add]
    norm_num
  rw [habiroPDoublePrime, h3, hP]
  norm_num

/-- The source's standing assumption fails at this instance: `v = 2` is not transcendental
over `ℚ`, so `k = ℚ` is not `ℚ(v)` with `v` the variable.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n-2. -/
theorem not_transcendental_two : ¬ Transcendental ℚ ((two : ℚˣ) : ℚ) :=
  fun h => h (isAlgebraic_algebraMap (2 : ℚ))

end HabiroPDoublePrimeWidening

end
