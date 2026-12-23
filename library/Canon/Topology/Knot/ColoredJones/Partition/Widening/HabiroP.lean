import Canon.Topology.Knot.ColoredJones.Partition
import Mathlib.Data.ZMod.Basic

noncomputable section

open Polynomial QuantumSl2

namespace HabiroPWidening

/-- The unit `2` of `ℤ/5`, with inverse `3`.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n. -/
def two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The definition evaluated at `A = ℤ/5`, `v = 2`: `P_1 = V₁ - (2 + 3) = V₁`.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n. -/
theorem habiroP_two_one : habiroP two 1 = X := by
  rw [habiroP, Finset.prod_range_one]
  have h : ((two : ZMod 5) ^ (2 * 0 + 1) + ((two⁻¹ : (ZMod 5)ˣ) : ZMod 5) ^ (2 * 0 + 1)) = 0 := by
    decide
  rw [h, C_0, sub_zero]

/-- The source's standing assumption fails at this instance: `v = 2` is not a variable, for it
has finite order, `v⁴ = 1`.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n. -/
theorem two_pow_four : two ^ 4 = 1 := by
  ext
  decide

/-- The source's standing assumption fails at this instance: `ℤ/5`, unlike `ℤ[v, v⁻¹]`, has not
characteristic zero.
See more: habiro-unified-wrt, §6.1, unnumbered (formula preceding Lemma 6.1).
Catalogue: qt-def-the-elements-p-n. -/
theorem not_charZero : ¬ CharZero (ZMod 5) := by
  intro h
  have h5 : ((5 : ℕ) : ZMod 5) = ((0 : ℕ) : ZMod 5) := by decide
  exact absurd (Nat.cast_injective h5) (by norm_num)

end HabiroPWidening

end
