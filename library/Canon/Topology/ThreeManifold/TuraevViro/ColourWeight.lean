import Mathlib.Analysis.Complex.Basic

/-!
# The weight of a colour

For a complex number `q` and a colour `i`, the weight `|i| = (-1)^i [i + 1]`, where
`[n] = (q^n - q^(-n)) / (q - q⁻¹)` is the quantum integer. At level `r ≥ 3` the colours are
`0, …, r - 2` and `q^2` has order `r`.
-/

namespace TuraevViro

/-- The weight `|i| = (-1)^i [i + 1]` of a colour `i` at a complex number `q`, where
`[n] = (q^n - q^(-n)) / (q - q⁻¹)` is the quantum integer. The source takes an integer `r ≥ 3`,
a colour `i ≤ r - 2` and `q` of finite order with `q^2` of order exactly `r`, so that
`q ≠ q⁻¹`.
See more: standard textbooks
See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the formula is used for every natural number `i` and every complex `q`; when `q = q⁻¹` (`q = 0` or `q^2 = 1`), which is outside the source's domain since there `q^2` has order `r ≥ 3`, the division by zero gives the value `0`. -/
noncomputable def colourWeight (q : ℂ) (i : ℕ) : ℂ :=
  (-1) ^ i * ((q ^ (i + 1) - q⁻¹ ^ (i + 1)) / (q - q⁻¹))

end TuraevViro
