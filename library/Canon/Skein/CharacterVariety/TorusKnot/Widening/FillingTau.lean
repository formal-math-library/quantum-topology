import Canon.Skein.CharacterVariety.TorusKnot

namespace TorusKnot.WideningFillingTau

/-- At the non-coprime pair `p = q = 3` (and `n = 0`), `τ_{0,3,3} = ⌊|3 - 6| / 2⌋ = 1`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-quantity-n-p-q. -/
theorem fillingTau_zero_three_three : fillingTau 0 3 3 = 1 := by decide

/-- The source's standing assumption fails at this instance: `3` and `3` are not coprime.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-quantity-n-p-q. -/
theorem not_isCoprime_three_three : ¬ IsCoprime (3 : ℤ) 3 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  decide

/-- Off the source's regime the value still agrees with the printed formula
`|p/2 - (2n+1)q| - δ_{2∤p}/2`: at `(0, 3, 3)` both sides are `1`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-quantity-n-p-q. -/
theorem fillingTau_zero_three_three_eq_formula :
    (fillingTau 0 3 3 : ℚ) = |(3 : ℚ) / 2 - (2 * 0 + 1) * 3| - 1 / 2 := by
  rw [fillingTau_zero_three_three]
  norm_num [abs_of_neg]

/-- The printed case back: at the coprime pair `p = q = 1` (`n = 1`), `τ_{1,1,1} = 2`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered, pdf p. 35.
Catalogue: qt-def-the-quantity-n-p-q. -/
theorem fillingTau_one_one_one_of_coprime :
    IsCoprime (1 : ℤ) 1 ∧ fillingTau 1 1 1 = 2 :=
  ⟨isCoprime_one_left, by decide⟩

end TorusKnot.WideningFillingTau
