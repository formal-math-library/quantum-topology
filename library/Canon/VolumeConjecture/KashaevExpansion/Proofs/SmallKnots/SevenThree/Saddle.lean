import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Gluing

/-!
# The saddle of the reduced sum of `7₃`

With `u` the root of the gluing data and `v = 1 - u`, the exponentials of the saddle
`(a, b, c, d)` are `v / (v - 1)`, `v`, `w` and `(w - v) / w`, where
`w = v - v ^ 2 - v ^ 3 / u ^ 3`; the logarithm of `v` is moved by `1`.

## Main results

* `VolumeConjecture.Expansion.SevenThree.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SevenThree

/-- The exponentials of the saddle in the field of the gluing data and the integers of their
logarithms. -/
def saddleData : SaddleData 4 where
  root := rootData
  expFrac :=
    ![([1, -1], [0, -1]), ([1, -1], [1]), ([-1, 3, -3, 1, 1, -1], [0, 0, 0, 1]),
      ([-1, 2, -1, -1, 1], [-1, 2, -1, 0, 1])]
  shift := ![0, 1, 0, 0]
  clear := 2

/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SevenThree
