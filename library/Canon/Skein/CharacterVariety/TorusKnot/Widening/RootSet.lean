import Canon.Skein.CharacterVariety.TorusKnot

namespace TorusKnot.WideningRootSet

open Polynomial.Chebyshev
open Polynomial (X)

/-- The third Chebyshev polynomial of the first kind in the normalisation
`C_n(x + x⁻¹) = x^n + x^{-n}`,
`C_3 = X(X² - 2) - X`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-root-set-t-n-p-q. -/
theorem C_three_eq : C ℂ 3 = X * (X ^ 2 - 2) - X := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, C_add_two, show (1 : ℤ) + 1 = 2 by norm_num, C_two, C_one]

/-- At the non-coprime pair `p = q = 3` (and `n = 0`), `1` is a root `≠ ±2` of
`P_3(t) = T_3(t) - 2(-1)^3`: `1 ∈ T_{0,3,3}`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-root-set-t-n-p-q. -/
theorem one_mem_rootSet_zero_three_three : (1 : ℂ) ∈ rootSet 0 3 3 := by
  have hk : (((3 : ℤ) - (4 * 0 + 2) * 3).natAbs : ℤ) = 3 := by decide
  simp only [rootSet, Set.mem_ofPred_eq]
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [hk, C_three_eq]
  norm_num

/-- The source's assumption of coprime `p, q` fails at this
instance: `3` and `3` are not coprime.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-root-set-t-n-p-q. -/
theorem not_isCoprime_three_three : ¬ IsCoprime (3 : ℤ) 3 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  decide

end TorusKnot.WideningRootSet
