/-
Certified holonomy of the closed word of the knot 7₅.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Complement

/-!
# The certified holonomy of the knot `7₅`

For the closure diagram of the word of `7₅`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenFive.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenFive

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 7 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)], [(3, 1), (4, 3), (1, 0), (3, 1), (6, 3), (1, 2)],
        [(3, 1), (3, 1), (4, 3), (1, 2)], [(3, 1), (4, 3), (1, 0), (3, 1), (6, 3), (1, 2)]],
    ![[(3, 1), (4, 3), (1, 0), (3, 1), (6, 3), (1, 2)], [(3, 1), (3, 1), (4, 3), (1, 2)],
        [(3, 1), (4, 3), (1, 0), (3, 1), (6, 1), (1, 2)], [(3, 1), (3, 1), (4, 3), (1, 2)]],
    ![[(3, 1), (4, 3), (5, 2), (1, 2)], [(3, 1), (3, 1), (4, 3), (1, 2)], [(1, 2)],
        [(3, 1), (3, 1), (4, 3), (1, 2)]],
    ![[(3, 1), (3, 1), (4, 3), (1, 2)], [(1, 2)], [(3, 1), (4, 3)], [(1, 2)]],
    ![[(1, 2)], [(3, 1), (4, 3)], [(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)], [(3, 1), (4, 3)]],
    ![[(3, 1), (4, 3)], [(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)], [(2, 3), (6, 3), (1, 2)],
        [(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)]],
    ![[(2, 3), (6, 3), (1, 2)], [(3, 1), (4, 3), (1, 0), (3, 1), (6, 1), (1, 2)],
        [(3, 1), (4, 3), (1, 0), (3, 1), (6, 3), (1, 2)],
        [(3, 1), (4, 3), (1, 0), (3, 1), (6, 1), (1, 2)]],
    ![[(3, 1), (4, 3), (1, 0), (3, 1), (6, 1), (1, 2)], [(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)],
        [(3, 1), (4, 3), (5, 2), (1, 2)], [(3, 1), (4, 3), (1, 2), (6, 3), (1, 2)]]] x.1 x.2
  pairWord := (![
    ![[], [], [], []],
    ![[((2, 2), true), ((2, 0), false), ((0, 1), true), ((3, 2), true)], [], [((2, 2), true)],
        [((2, 2), true), ((2, 0), false), ((3, 2), true)]],
    ![[], [], [((2, 2), true), ((5, 2), true), ((3, 2), true)], [((5, 2), true), ((3, 2), true)]],
    ![[], [((2, 2), false)], [((2, 2), false)], []],
    ![[], [], [((2, 2), true)], [((2, 2), true), ((3, 2), true)]],
    ![[], [((0, 2), false), ((2, 2), false), ((0, 1), false), ((3, 2), true)],
        [((3, 2), false), ((0, 2), false), ((3, 2), true)], []],
    ![[((3, 2), false), ((5, 2), false), ((2, 2), false)], [((3, 2), false), ((5, 2), false)], [],
        [((3, 2), false), ((2, 2), false)]]] :
    Fin 7 → Fin 4 → List ((Fin 8 × Fin 4) × Bool))
  start := ((0 : Fin 8), false)
  period := 16
  frame := ⟨1, [0, 5, 1, -8, 6, 1, -3, 2], [1], [-1, 2, 2, -5, 3, 1, -2, 1], []⟩
  shiftDen := 1
  shift := [-12, 0, 12, -32, 16, 8, -12, 8]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenFive
