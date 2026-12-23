/-
Certified holonomy of the closed word of the knot 6₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Complement

/-!
# The certified holonomy of the knot `6₂`

For the closure diagram of the word of `6₂`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SixTwo.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SixTwo

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 5 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(1, 0), (0, 3), (1, 0), (0, 3), (2, 1)], [(1, 0), (3, 3), (1, 0), (0, 3), (4, 0)],
        [(1, 2), (3, 3), (1, 0), (0, 3), (2, 1), (1, 0), (0, 3), (2, 1), (4, 0), (1, 2), (3, 3),
        (4, 0), (0, 3), (2, 1)], [(1, 0), (3, 3), (1, 0), (0, 3), (4, 0)]],
    ![[(1, 0), (3, 3), (1, 0), (0, 3), (4, 0)], [(1, 0), (0, 3), (2, 1), (4, 0)], [(1, 0)],
        [(1, 0), (0, 3), (2, 1), (4, 0)]],
    ![[(1, 0), (0, 3), (2, 1), (4, 0)], [(1, 0)], [(0, 3), (2, 1)], [(1, 0)]],
    ![[(1, 0)], [(0, 3), (2, 1)], [(1, 0), (0, 3), (1, 0), (0, 3), (2, 1)], [(0, 3), (2, 1)]],
    ![[(0, 3), (2, 1)], [(1, 2), (3, 3), (1, 0), (0, 3), (2, 1), (1, 0), (0, 3), (2, 1), (4, 0),
        (1, 2), (3, 3), (4, 0), (0, 3), (2, 1)], [(1, 0), (3, 3), (1, 0), (0, 3), (4, 0)],
        [(1, 2), (3, 3), (1, 0), (0, 3), (2, 1), (1, 0), (0, 3), (2, 1), (4, 0), (1, 2), (3, 3),
        (4, 0), (0, 3), (2, 1)]],
    ![[(1, 2), (3, 3), (1, 0), (0, 3), (2, 1), (1, 0), (0, 3), (2, 1), (4, 0), (1, 2), (3, 3),
        (4, 0), (0, 3), (2, 1)], [(1, 0), (0, 3), (1, 0), (0, 3), (2, 1)],
        [(1, 0), (0, 3), (2, 1), (4, 0)], [(1, 0), (0, 3), (1, 0), (0, 3), (2, 1)]]] x.1 x.2
  pairWord := (![
    ![[], [], [], [((1, 2), false), ((2, 2), false)]],
    ![[((1, 2), true)], [((1, 1), false), ((0, 1), false), ((0, 1), false), ((2, 2), false),
        ((1, 2), true)], [((1, 1), false), ((0, 1), false), ((2, 2), false)], []],
    ![[((1, 2), false), ((2, 2), true), ((1, 1), true), ((1, 2), true), ((1, 2), true)],
        [((2, 2), true), ((1, 1), true), ((1, 2), true)], [],
        [((2, 2), true), ((1, 1), true), ((1, 2), true)]],
    ![[((2, 2), true), ((1, 1), true), ((1, 2), true), ((1, 2), true)], [], [],
        [((2, 2), true), ((1, 2), true)]],
    ![[((1, 2), false)], [((1, 1), false), ((0, 1), false), ((0, 1), false), ((2, 2), false)], [],
        [((1, 1), false), ((0, 1), false), ((2, 2), false)]]] :
    Fin 5 → Fin 4 → List ((Fin 6 × Fin 4) × Bool))
  start := ((0 : Fin 6), false)
  period := 12
  frame := ⟨1, [-1, 0, 3, 0, -2], [1], [3, 0, -6, -6, -2], []⟩
  shiftDen := 1
  shift := [0, 4, 0, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SixTwo
