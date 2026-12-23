/-
Certified holonomy of the closed word of the knot 7₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Complement

/-!
# The certified holonomy of the knot `7₃`

For the closure diagram of the word of `7₃`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenThree.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenThree

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 5 (BraidWord.closureDiagram braidWord) where
  arcWord x := ![
    ![[(2, 1), (1, 1), (1, 0)], [(3, 1), (3, 1), (1, 0)], [(1, 1)], [(3, 1), (3, 1), (1, 0)]],
    ![[(3, 1), (3, 1), (1, 0)], [(1, 1)], [(3, 3)], [(1, 1)]],
    ![[(1, 1)], [(3, 3)], [(3, 1), (1, 0), (1, 2)], [(3, 3)]],
    ![[(3, 3)], [(3, 1), (1, 0), (1, 2)], [(2, 2), (1, 2), (4, 2), (1, 0)],
        [(3, 1), (1, 0), (1, 2)]],
    ![[(3, 1), (1, 0), (1, 2)], [(2, 2), (1, 2), (4, 2), (1, 0)], [(0, 3), (1, 1)],
        [(2, 2), (1, 2), (4, 2), (1, 0)]],
    ![[(0, 3), (1, 1)], [(3, 1), (3, 3), (3, 3), (4, 1)], [(3, 1), (3, 1), (1, 0)],
        [(3, 1), (3, 3), (3, 3), (4, 1)]],
    ![[(3, 1), (3, 3), (3, 3), (4, 1)], [(2, 2), (1, 2), (4, 2), (1, 0)], [(2, 1), (1, 1), (1, 0)],
        [(2, 2), (1, 2), (4, 2), (1, 0)]],
    ![[(2, 2), (1, 2), (4, 2), (1, 0)], [(3, 1), (3, 1), (1, 0)], [(3, 1), (3, 3), (3, 3), (4, 1)],
        [(3, 1), (3, 1), (1, 0)]]] x.1 x.2
  pairWord := (![
    ![[], [], [], [((4, 2), true), ((0, 2), false)]],
    ![[((0, 2), true), ((0, 2), true), ((0, 1), true)], [((0, 2), true)], [((1, 2), false)], []],
    ![[], [((0, 2), false), ((1, 2), false), ((0, 2), false)],
        [((0, 2), false), ((4, 2), true), ((0, 2), false), ((1, 2), true)],
        [((4, 2), true), ((0, 2), false), ((1, 2), true)]],
    ![[], [((0, 2), false)], [], [((1, 2), true)]],
    ![[((0, 2), true), ((4, 2), false)], [((0, 2), true), ((4, 2), false), ((0, 2), true),
        ((4, 2), false)], [((0, 2), true), ((0, 1), false), ((4, 2), false)], []]] :
    Fin 5 → Fin 4 → List ((Fin 8 × Fin 4) × Bool))
  start := ((0 : Fin 8), false)
  period := 16
  frame := ⟨1, [-1, 4, 3, 1, 2, 1], [3], [2, 4, 3, 1, 2, 1], []⟩
  shiftDen := 1
  shift := [4, -4, -8, 4, -4, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenThree
