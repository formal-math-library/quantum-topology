import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Data

/-!
# The saddle of the reduced sum of `7₆`

With `u` the root of `u⁹ - 5 u⁸ + 9 u⁷ - 14 u⁶ + 17 u⁵ - 17 u⁴ + 13 u³ - 8 u² + 4 u - 1 = 0` near
`-0.089 + 0.843 i` and `P = 1 - u + u²`, the exponentials of the saddle `(a, b, d)` are
`u³ P² / (u P³ - (1 - u) P)`, `P / u²` and `u`.

## Main results

* `VolumeConjecture.Expansion.SevenSix.exists_isRoot_saddle`
* `VolumeConjecture.Expansion.SevenSix.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SevenSix

/-- The root `u` and its ball. -/
def saddleRoot : RootData where
  rel := [1, -4, 8, -13, 17, -17, 14, -9, 5]
  prec := 300
  centre :=
    (-181879702398918310414118568057819298251449251327122558549206998038615411294651630600963110,
      1716783978509552666064261903945661415729862262313780217495062250730584201715546369349153019)
  radius := 2 ^ 272

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := saddleRoot
  expFrac :=
    ![([0, 0, 0, 1, -2, 3, -2, 1], [-1, 3, -5, 7, -7, 6, -3, 1]), ([1, -1, 1], [0, 0, 1]),
      ([0, 1], [1])]
  shift := ![0, 0, 0]
  clear := 2

/-- The ball holds a root. -/
theorem exists_isRoot_saddle : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)


/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SevenSix
