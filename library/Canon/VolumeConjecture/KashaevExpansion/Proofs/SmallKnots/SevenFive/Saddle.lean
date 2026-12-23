import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Data

/-!
# The saddle of the reduced sum of `7₅`

With `u` the root of `u⁸ + u⁷ - 12 u⁶ + 25 u⁵ - 31 u⁴ + 25 u³ - 14 u² + 5 u - 1 = 0` near
`0.186 + 0.689 i`, the exponentials of the saddle `(a, b, d)` are `u`, `u² / Q` and
`u² / (u² - Q)`, `Q = (1 - u)³ + u`; the logarithm of the second is moved by `1`.

## Main results

* `VolumeConjecture.Expansion.SevenFive.exists_isRoot_saddle`
* `VolumeConjecture.Expansion.SevenFive.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SevenFive

/-- The root `u` and its ball. -/
def saddleRoot : RootData where
  rel := [1, -5, 14, -25, 31, -25, 12, -1]
  prec := 300
  centre :=
    (378807329344163193314768334921952318828474963870443275077101082787551205423029968505845507,
      1403751228215052596262259022262011376552373282680216185438559723001456908365001564795923713)
  radius := 2 ^ 268

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := saddleRoot
  expFrac :=
    ![([0, 1], [1]), ([0, 0, 1], [1, -2, 3, -1]), ([0, 0, 1], [-1, 2, -2, 1])]
  shift := ![0, 1, 0]
  clear := 1

/-- The ball holds a root. -/
theorem exists_isRoot_saddle : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SevenFive
