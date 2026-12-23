import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Finset

namespace QuantumGroup.SixJSymbolWideningUnit

/-- The unit `2` of `ℂ`, a value of the parameter `q` that is no root of unity.

See more: detcherry-kalfagianni-yang-tv-volume, §A, unnumbered, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
def unitTwo : ℂˣ := Units.mk0 2 two_ne_zero

/-- No positive power of `q = 2` is `1`: `2` is no root of unity in `ℂ`.

See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem unitTwo_pow_ne_one (n : ℕ) (hn : n ≠ 0) : ((unitTwo : ℂˣ) : ℂ) ^ n ≠ 1 := by
  intro h
  have h' : ((2 ^ n : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    simpa [unitTwo] using h
  have h'' : 2 ^ n = 1 := by exact_mod_cast h'
  exact absurd h'' (Nat.one_lt_two_pow hn).ne'

/-- The declaration holds at the excluded instance: at the unit `q = 2` the bare `6j`-symbol of
the admissible tuple `(1, 1, 0, 1, 1, 0)` is `-[2] = -(2 + 1/2) = -5/2`. The range of `z` is
`{1}` (`T = (1, 1, 1, 1)`, `Q = (2, 1, 1)`), and the single term is `(-1)^1 [2]! / 1`. The value
is neither `0` nor `1`, the value at `q = e^{2πi/3}` computed below.
See more: detcherry-kalfagianni-yang-tv-volume, §A, unnumbered, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem sixJSymbol_unitTwo_one_one_zero : sixJSymbol unitTwo 1 1 0 1 1 0 = -(5 / 2 : ℂ) := by
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    unitTwo, Units.val_zpow_eq_zpow_val]
  norm_num

/-- The source's assumption on `q` fails at `q = 2`, in the form of §2.2: for no `r ⩾ 3` is `2` a
`2r`-th root of unity whose square is a primitive `r`-th root of unity.
See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem not_sourceRoot_unitTwo :
    ¬ ∃ r : ℕ, 3 ≤ r ∧ ((unitTwo : ℂˣ) : ℂ) ^ (2 * r) = 1 ∧ IsTuraevViroRoot r unitTwo := by
  rintro ⟨r, hr, h2r, -⟩
  exact unitTwo_pow_ne_one (2 * r) (by omega) h2r

/-- The source's assumption on `q` fails at `q = 2`, in the form of §A (`q = A²` for a primitive
`2r`-th root of unity `A` with `r ⩾ 3`): for
no `r ⩾ 3` and no primitive `2r`-th root of unity `A` is `2 = A²`.
See more: detcherry-kalfagianni-yang-tv-volume, §A, unnumbered, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem not_sq_primitiveRoot_unitTwo :
    ¬ ∃ (r : ℕ) (A : ℂ), 3 ≤ r ∧ IsPrimitiveRoot A (2 * r) ∧ ((unitTwo : ℂˣ) : ℂ) = A ^ 2 := by
  rintro ⟨r, A, hr, hA, hq⟩
  apply unitTwo_pow_ne_one r (by omega)
  rw [hq, ← pow_mul, hA.pow_eq_one]

/-- Two facts side by side: the symbol is evaluated at `q = 2`, and
`q = 2` fails the source's assumption on `q` for every level `r ⩾ 3`.
See more: detcherry-kalfagianni-yang-tv-volume, §A, unnumbered, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem widening_unitTwo :
    sixJSymbol unitTwo 1 1 0 1 1 0 = -(5 / 2 : ℂ) ∧
      ¬ ∃ r : ℕ, 3 ≤ r ∧ ((unitTwo : ℂˣ) : ℂ) ^ (2 * r) = 1 ∧ IsTuraevViroRoot r unitTwo :=
  ⟨sixJSymbol_unitTwo_one_one_zero, not_sourceRoot_unitTwo⟩

/-- At `q = e^{2πi/3}`, `q + q⁻¹ = -1`.
See more: detcherry-kalfagianni-yang-tv-volume, §A, Lemma A.2, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem turaevViroRoot_three_add_inv_eq :
    ((turaevViroRoot 3 : ℂˣ) : ℂ) + ((turaevViroRoot 3 : ℂˣ) : ℂ)⁻¹ = -1 := by
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hsum := hp.geom_sum_eq_zero (by norm_num)
  have hq : ((turaevViroRoot 3 : ℂˣ) : ℂ) ≠ 0 := hp.ne_zero (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add] at hsum
  field_simp
  linear_combination hsum

/-- The root `q = e^{2πi/3}` meets the source's assumption at level `r = 3`: `q⁶ = 1` and `q²` is
a primitive cube root of unity.
See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem sourceRoot_turaevViroRoot_three :
    ((turaevViroRoot 3 : ℂˣ) : ℂ) ^ (2 * 3) = 1 ∧ IsTuraevViroRoot 3 (turaevViroRoot 3) := by
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  refine ⟨by rw [pow_mul', hp.pow_eq_one, one_pow], ?_⟩
  have hu : IsPrimitiveRoot (turaevViroRoot 3) 3 := IsPrimitiveRoot.coe_units_iff.1 hp
  exact hu.pow_of_coprime 2 (by norm_num)

/-- The printed case recovered: at the source's root `q = e^{2πi/3}` (level `3`), the bare symbol
`{1 1 0; 1 1 0}` is `-[2] = -(q + q⁻¹) = 1`, the value of Lemma A.2.
See more: detcherry-kalfagianni-yang-tv-volume, §A, Lemma A.2, pdf p. 22.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem sixJSymbol_turaevViroRoot_three_one_one_zero :
    sixJSymbol (turaevViroRoot 3) 1 1 0 1 1 0 = 1 := by
  have h := turaevViroRoot_three_add_inv_eq
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    Units.val_zpow_eq_zpow_val]
  linear_combination -h

/-- A second, degenerate witness of the width, in the colours: at the source's root
`q = e^{2πi/3}` of level `3` the colour `2` lies outside `I_3 = {0, 1}`, yet the declaration is
evaluated at `(2, 2, 0, 2, 2, 0)`: the single term `z = 2` carries `[3]! = [2][3]` with
`[3] = q² + 1 + q⁻² = 0`, so the value is `0`. It is degenerate (the general reason is not proved here): at every level, on a tuple whose
faces meet the triangle inequalities, a colour outside `I_r` forces a face half-sum `T ⩾ r − 1`,
hence a factor `[r] = 0` in the numerator.
See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem widening_colour_turaevViroRoot_three :
    sixJSymbol (turaevViroRoot 3) 2 2 0 2 2 0 = 0 ∧ ¬ 2 ≤ 3 - 2 := by
  refine ⟨?_, by norm_num⟩
  have hp : IsPrimitiveRoot ((turaevViroRoot 3 : ℂˣ) : ℂ) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hq : ((turaevViroRoot 3 : ℂˣ) : ℂ) ≠ 0 := hp.ne_zero (by norm_num)
  have h3 : balancedInt (turaevViroRoot 3) 3 = 0 := by
    simp [balancedInt, sum_range_succ, Units.val_zpow_eq_zpow_val]
    field_simp
    have hsum := hp.geom_sum_eq_zero (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add] at hsum
    linear_combination hsum + ((turaevViroRoot 3 : ℂˣ) : ℂ) * hp.pow_eq_one
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, prod_range_succ, h3]

end QuantumGroup.SixJSymbolWideningUnit
