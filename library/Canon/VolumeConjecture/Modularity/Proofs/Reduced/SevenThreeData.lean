/-
The sum of the knot 7₃ in three indices.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Saddle

/-!
# The sum of `7₃` in three indices

In the indices `(a, b, c, d)` of the sum of `7₃` the sum over `c + d = m` is a q-binomial one, so
the sum is one over `0 ≤ a ≤ b < N` and `0 ≤ m ≤ b` of
`(q)_b ³ / ((q)_a (q)_m (q)_{b-m})` times a power of `q`, with the saddle `(a, b, c + d)`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenThree.reducedData`: the data in `(a, b, m)`.
* `VolumeConjecture.ModularityAux.SevenThree.reducedSaddle`: its saddle.
-/

noncomputable section

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenThree

/-- The data of the sum in the indices `(a, b, m)`. -/
def reducedData : DilogData 3 where
  numTerms := 5
  term :=
    ![⟨3, ![0, 1, 0], 0, 0⟩, ⟨-1, ![1, 0, 0], 0, 0⟩, ⟨-1, ![0, 0, 1], 0, 0⟩,
      ⟨-1, ![0, 1, -1], 0, 0⟩, ⟨0, ![-1, 1, 0], 0, 0⟩]
  quad := ![![1/2, -1, 0], ![0, -1, 1], ![0, 0, 0]]
  linN := ![1/2, 1, -1]
  lin := ![-1/2, -1, 1]

/-- The saddle of the data: the exponential at `m` is the product of those at `c` and `d`. -/
def reducedSaddle : SaddleData 3 where
  root := Expansion.SevenThree.rootData
  expFrac :=
    ![([1, -1], [0, -1]), ([1, -1], [1]), ([-1, 3, -3, 0, 2, -1], [0, 0, 0, 1])]
  shift := ![0, 1, 0]
  clear := 2

/-- The saddle passes the test for the potential of the data. -/
theorem reducedSaddle_check : reducedSaddle.check reducedData = true := by decide +kernel

end VolumeConjecture.ModularityAux.SevenThree

end
