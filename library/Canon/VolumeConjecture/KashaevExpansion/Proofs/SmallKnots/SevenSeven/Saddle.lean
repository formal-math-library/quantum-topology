import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Data

/-!
# The saddle of the reduced sum of `7₇`

With `u` the root of `u⁴ - 2 u³ + 3 u² - 3 u + 2 = 0` near `0.043 - 1.227 i` the exponentials of
the saddle `(a, b, d, e)` are `1 / u`, `1 - u + u²`, `1 - u + u²` and `1 / u`.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.exists_isRoot_saddle`
* `VolumeConjecture.Expansion.SevenSeven.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SevenSeven

/-- The root `u` and its ball. -/
def saddleRoot : RootData where
  rel := [-2, 3, -3, 2]
  prec := 300
  centre :=
    (88235090127153044703755124373091297669170393101359286080633813975462508477666252254082078,
      -2499821294704358257371679134258698086203568732666349589909567256347489448086551547856047393)
  radius := 2 ^ 272

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 4 where
  root := saddleRoot
  expFrac := ![([1], [0, 1]), ([1, -1, 1], [1]), ([1, -1, 1], [1]), ([1], [0, 1])]
  shift := ![0, 0, 0, 0]
  clear := 2

/-- The ball holds a root. -/
theorem exists_isRoot_saddle : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)


/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SevenSeven
