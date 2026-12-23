/-
The chain objects of Khovanov's complex of a tangle diagram as direct sums over the resolutions.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex

/-!
# The chain objects of the complex of a tangle diagram

In every homological degree Khovanov's complex `F(D)` of an oriented tangle diagram `D` is a direct
sum of graded bimodules, one for each resolution with the right number of `1`-resolutions.

## Main definitions

* `Published3.chainDecomposition D o i`: the chain object in degree `i` as this direct sum.
-/

namespace Published3

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovArc

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)

/-- **The chain objects of `F(D)` as direct sums over the resolutions.** For an oriented tangle
diagram `D`, with `x` crossings of the first and `y` crossings of the second sign, the graded
bimodule in degree `i` of the complex `F(D)` is the direct sum, over the sets `L` of `i + x`
crossings, of the bimodules `F(D(L)){2 x - y - |L|}`, where `D(L)` is the resolution of `D` with the
`1`-resolution exactly at the crossings in `L`.

See more: khovanov-functor-valued-tangles p.33
See more: khovanov-functor-valued-tangles p.34
Convention: the shift `[x]` lowers degrees by `x`; the direct sum is the biproduct of graded bimodules. -/
noncomputable def chainDecomposition (i : ℤ) :
    (tangleComplex D o).X i ≅
      ⨁ fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} =>
        (resolutionBimodule D (resolutionAt D L.1)).shift
          (2 * (D.xCount o : ℤ) - D.yCount o - L.1.card) :=
  Iso.refl _

end Published3
