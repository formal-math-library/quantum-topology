import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Data

/-!
# The saddle of the double twist sum of `7₄`

With `K` the root of `K ^ 3 + K ^ 2 - K - 2 = 0` in the third quadrant, the exponentials of the
saddle `(n, k, j)` are `(K ^ 2 + K - 1) / K`, `K`, `K`; all three logarithms are moved by `1`.

## Main results

* `VolumeConjecture.Expansion.SevenFour.exists_isRoot`
* `VolumeConjecture.Expansion.SevenFour.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SevenFour

/-- The root `K` and its ball. -/
def rootData : RootData where
  rel := [2, 1, -1]
  prec := 300
  centre :=
    (-2246412139014781421671052278068249900151986549106033333330435907587855652798277109888923736,
      -1355559750200141816839385074872404086260958021544739146194208892213297668410735230753816917)
  radius := 2 ^ 230

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := rootData
  expFrac := ![([-1, 1, 1], [0, 1]), ([0, 1], [1]), ([0, 1], [1])]
  shift := ![1, 1, 1]
  clear := 1

/-- The ball holds a root. -/
theorem exists_isRoot : ∃ u, rootData.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)


/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SevenFour
