/-
Certified holonomy of the closed word of the knot 7₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Complement

/-!
# The certified holonomy of the knot `7₂`

For the closure diagram of the word of `7₂`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SevenTwo

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 4 (BraidWord.closureDiagram word) where
  arcWord x := ![
    ![[(3, 2), (0, 1), (2, 3), (1, 2)], [(2, 1), (3, 2)], [(1, 2)], [(2, 1), (3, 2)]],
    ![[(2, 1), (3, 2)], [(1, 2)], [(2, 1), (3, 2), (0, 1)], [(1, 2)]],
    ![[(1, 2)], [(2, 1), (3, 2), (0, 1)], [(0, 0), (1, 2)], [(2, 1), (3, 2), (0, 1)]],
    ![[(2, 1), (2, 1), (3, 2), (3, 2), (2, 1), (2, 3), (1, 2), (1, 2)], [(2, 1), (3, 2), (0, 1)],
        [(2, 1), (3, 2)], [(2, 1), (3, 2), (0, 1)]],
    ![[(0, 0), (1, 2)], [(2, 1), (3, 2)], [(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)],
        [(2, 1), (3, 2)]],
    ![[(2, 1), (3, 2), (0, 1)], [(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)],
        [(2, 1), (3, 2), (2, 1), (2, 3), (2, 1), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (3, 2),
        (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (1, 2)],
        [(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)]],
    ![[(2, 1), (3, 2), (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (1, 2),
        (2, 3), (1, 2)], [(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)],
        [(3, 2), (0, 1), (2, 3), (1, 2)], [(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)]],
    ![[(2, 1), (3, 2), (2, 1), (2, 3), (2, 1), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (3, 2),
        (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (1, 2)], [(3, 2), (0, 1), (2, 3), (1, 2)],
        [(2, 1), (3, 2), (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (1, 2),
        (2, 3), (1, 2)], [(3, 2), (0, 1), (2, 3), (1, 2)]],
    ![[(2, 1), (3, 2), (0, 0), (1, 2), (2, 3), (1, 2)],
        [(2, 1), (3, 2), (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (1, 2),
        (2, 3), (1, 2)], [(2, 1), (2, 1), (3, 2), (3, 2), (2, 1), (2, 3), (1, 2), (1, 2)],
        [(2, 1), (3, 2), (2, 1), (2, 3), (1, 2), (3, 2), (1, 2), (2, 3), (2, 1), (3, 2), (1, 2),
        (2, 3), (1, 2)]]] x.1 x.2
  pairWord := (![
    ![[((2, 2), true), ((0, 2), false)], [((0, 2), true), ((2, 2), false)], [], []],
    ![[], [], [((0, 2), true)], [((2, 2), true), ((0, 2), false), ((2, 2), true),
        ((0, 2), false)]],
    ![[], [((0, 2), false)], [((0, 2), true), ((2, 2), false), ((0, 2), false)],
        [((0, 1), false), ((0, 2), false)]],
    ![[((0, 2), true), ((2, 2), false), ((0, 2), true), ((2, 2), false)],
        [((0, 2), true), ((2, 2), true), ((0, 2), false)], [((0, 2), true), ((0, 1), true)],
        []]] :
    Fin 4 → Fin 4 → List ((Fin 9 × Fin 4) × Bool))
  start := ((0 : Fin 9), false)
  period := 18
  frame := ⟨1, [12, -84, -105, -111, -24], [33], [-30, -21, -51, -36, -6], []⟩
  shiftDen := 11
  shift := [-29, -28, -68, -48, -8]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SevenTwo
