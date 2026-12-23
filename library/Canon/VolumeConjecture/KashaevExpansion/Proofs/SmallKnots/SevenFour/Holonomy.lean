/-
Certified holonomy of the closed word of the knot 7₄.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Complement

/-!
# The certified holonomy of the knot `7₄`

For the closure diagram of the word of `7₄`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenFour.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenFour

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 6 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(1, 1), (3, 2), (4, 3), (1, 3), (1, 0), (4, 3)], [(4, 2), (4, 3)], [(1, 1), (1, 0), (4, 3)],
        [(4, 2), (4, 3)]],
    ![[(4, 2), (4, 3)], [(1, 1), (1, 0), (4, 3)], [(3, 1), (4, 3), (4, 0)],
        [(1, 1), (1, 0), (4, 3)]],
    ![[(3, 1), (4, 3), (4, 0)], [(4, 0)], [(4, 3)], [(4, 0)]],
    ![[(4, 0)], [(1, 1), (1, 0), (4, 3)], [(1, 1), (3, 2), (4, 3), (1, 3), (1, 0), (4, 3)],
        [(1, 1), (1, 0), (4, 3)]],
    ![[(1, 1), (1, 0), (4, 3)], [(4, 3)], [(1, 0)], [(4, 3)]],
    ![[(4, 3)], [(1, 0)], [(1, 0), (4, 3), (3, 2)], [(1, 0)]],
    ![[(1, 0), (4, 3), (3, 2)], [(4, 0), (1, 0), (3, 1)], [(4, 0)], [(4, 0), (1, 0), (3, 1)]],
    ![[(4, 0), (1, 0), (3, 1)], [(1, 0)], [(4, 2), (4, 3)], [(1, 0)]],
    ![[(1, 0)], [(4, 0)], [(4, 0), (1, 0), (3, 1)], [(4, 0)]]] x.1 x.2
  pairWord := (![
    ![[], [], [((2, 2), true), ((2, 1), false)], []],
    ![[((4, 2), true)], [((2, 2), false)], [], [((2, 1), true), ((2, 2), false)]],
    ![[((2, 1), true), ((2, 2), false)], [], [((2, 2), true), ((2, 1), false)], []],
    ![[], [((2, 1), false)], [((4, 2), false)], [((4, 2), false)]],
    ![[((2, 1), true)], [], [((0, 1), true), ((2, 2), false)], [((2, 2), true)]],
    ![[], [((2, 2), true), ((0, 1), false)], [((4, 2), true)], []]] :
    Fin 6 → Fin 4 → List ((Fin 9 × Fin 4) × Bool))
  start := ((0 : Fin 9), false)
  period := 18
  frame := ⟨1, [1, -3, 2], [1], [0, -1, 1], []⟩
  shiftDen := 1
  shift := [-5, -4, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenFour
