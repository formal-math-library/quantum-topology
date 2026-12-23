/-
Certified holonomy of the closed word of the knot 7₆.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Complement

/-!
# The certified holonomy of the knot `7₆`

For the closure diagram of the word of `7₆`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenSix.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenSix

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 8 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(3, 0)], [(4, 2)], [(5, 0)], [(4, 2)]],
    ![[(4, 2)], [(5, 0)], [(2, 1)], [(5, 0)]],
    ![[(2, 1), (7, 0)], [(2, 1)], [(3, 0)], [(2, 1)]],
    ![[(5, 0)], [(3, 0)], [(7, 0), (4, 2)], [(3, 0)]],
    ![[(2, 1)], [(2, 1), (1, 1)], [(2, 1), (7, 0)], [(2, 1), (1, 1)]],
    ![[(2, 1), (1, 1)], [(7, 0), (4, 2)], [(4, 2)], [(7, 0), (4, 2)]],
    ![[(7, 0), (4, 2)], [(2, 1), (7, 0)], [(2, 1), (1, 1)], [(2, 1), (7, 0)]]] x.1 x.2
  pairWord := (![
    ![[], [], [((0, 0), false)], []],
    ![[((1, 2), false)], [((1, 2), false), ((4, 1), true)], [((0, 1), true), ((3, 2), false)], []],
    ![[((0, 2), false)], [((1, 2), true)], [((1, 2), true)], []],
    ![[((0, 0), true)], [], [], []],
    ![[], [], [((0, 1), true)], []],
    ![[((0, 2), true)], [((1, 2), false), ((4, 1), true), ((0, 2), true)],
        [((0, 0), true), ((1, 2), false), ((4, 1), true), ((0, 2), true)], []],
    ![[((0, 0), false), ((0, 1), false), ((4, 1), false), ((1, 2), true)],
        [((0, 2), false), ((4, 1), false), ((1, 2), true)], [], [((4, 1), false), ((1, 2), true)]],
    ![[((0, 0), true), ((1, 2), false)], [((1, 2), false)], [], [((0, 1), false)]]] :
    Fin 8 → Fin 4 → List ((Fin 7 × Fin 4) × Bool))
  start := ((0 : Fin 7), false)
  period := 14
  frame := ⟨1, [-16, 84, -164, 143, -14, -45, 39, 8, -16], [],
        [-16, 84, -164, 143, -14, -45, 39, 8, -16], [1]⟩
  shiftDen := 1
  shift := [1, 28, -100, 128, -28, -24, 40, 0, -16]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenSix
