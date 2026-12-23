/-
Certified holonomy of the closed word of the knot 7₇.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Complement

/-!
# The certified holonomy of the knot `7₇`

For the closure diagram of the word of `7₇`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenSeven

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 8 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(1, 0)], [(5, 1), (1, 1), (1, 2)], [(2, 1), (1, 2), (1, 0)], [(5, 1), (1, 1), (1, 2)]],
    ![[(5, 1), (1, 1), (1, 2)], [(1, 2)], [(1, 1)], [(1, 2)]],
    ![[(1, 2)], [(2, 1), (1, 2), (1, 0)], [(5, 1), (1, 1), (1, 2)], [(2, 1), (1, 2), (1, 0)]],
    ![[(2, 1), (1, 2), (1, 0)], [(1, 1)], [(3, 1)], [(1, 1)]],
    ![[(1, 0), (7, 0)], [(3, 1)], [(1, 0)], [(3, 1)]],
    ![[(1, 1)], [(1, 0)], [(1, 0), (7, 0)], [(1, 0)]],
    ![[(3, 1)], [(1, 0), (7, 0)], [(1, 2)], [(1, 0), (7, 0)]]] x.1 x.2
  pairWord := (![
    ![[], [], [], []],
    ![[((0, 0), true)], [((1, 2), true)], [((1, 1), true)], []],
    ![[((1, 1), true), ((0, 2), false), ((1, 2), false)], [((1, 2), false)], [],
        [((1, 2), false)]],
    ![[], [((3, 2), true)], [((0, 0), true)], [((0, 0), true), ((1, 2), false)]],
    ![[((0, 0), false)], [], [((3, 2), false)], []],
    ![[], [((1, 1), false)], [], []],
    ![[((1, 1), false)], [((1, 2), true)], [((1, 2), true), ((0, 2), true), ((1, 1), false)], []],
    ![[((1, 2), true), ((0, 0), false)], [], [((0, 0), false)], [((1, 1), true)]]] :
    Fin 8 → Fin 4 → List ((Fin 7 × Fin 4) × Bool))
  start := ((0 : Fin 7), false)
  period := 14
  frame := ⟨1, [0, -2, 0, -2], [2], [2, -2, 2, -2], []⟩
  shiftDen := 1
  shift := [1, 0, -4, 4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenSeven
