import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Data

/-!
# The saddle of the reduced sum of `6₂`

With `u` the root of `u⁵ - 2 u³ + u² + 2 u - 1 = 0` in the fourth quadrant, the conjugate of the
root of the gluing equations, the exponentials of the saddle `(x, y, z)` are `u⁴ - 2 u² + 2`,
`-u` and `1 - u`.

## Main results

* `VolumeConjecture.Expansion.SixTwo.saddleData_check`
-/

namespace VolumeConjecture.Expansion.SixTwo

/-- The root `u` of the saddle and its ball. -/
def saddleRoot : RootData where
  rel := [1, -2, -1, 2, 0]
  prec := 300
  centre :=
    (1965563279875386111351627404231503615678128029089316404450099244997443580491598907106367559,
      -1266825103083698469771070126888767316037776067271166565738951169128433478588066179983190299)
  radius := 2 ^ 248

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := saddleRoot
  expFrac := ![([2, 0, -2, 0, 1], [1]), ([0, -1], [1]), ([1, -1], [1])]
  shift := ![0, 0, 0]
  clear := 1

/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

end VolumeConjecture.Expansion.SixTwo
