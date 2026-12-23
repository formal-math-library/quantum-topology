/-
Certified holonomy of the closed word of the knot 6₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Complement

/-!
# The certified holonomy of the knot `6₃`

For the closure diagram of the word of `6₃`, the edge-ends as words in the pairings of the
gluing data and the pairings as words in the edge-ends.  The parallel at the first visit translates
below the real axis, so the data carry the orientation of the positive structure.

## Main results

* `VolumeConjecture.Expansion.SixThree.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SixThree

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 6 (BraidWord.closureDiagram braidWord) where
  arcWord x := ![
    ![[(1, 0), (2, 2), (3, 2)], [(2, 2), (5, 0)], [(1, 0)], [(2, 2), (5, 0)]],
    ![[(2, 2), (5, 0)], [(1, 0)], [(1, 0), (2, 2), (5, 0), (3, 2)], [(1, 0)]],
    ![[(1, 0)], [(1, 0), (3, 0), (3, 2)], [(1, 0), (1, 0), (5, 0), (3, 2)],
        [(1, 0), (3, 0), (3, 2)]],
    ![[(1, 0), (3, 0), (3, 2)], [(1, 0), (1, 0), (5, 0), (3, 2)], [(1, 0), (2, 2), (3, 2)],
        [(1, 0), (1, 0), (5, 0), (3, 2)]],
    ![[(1, 0), (1, 0), (5, 0), (3, 2)], [(1, 0), (2, 2), (5, 0), (3, 2)], [(2, 2), (5, 0)],
        [(1, 0), (2, 2), (5, 0), (3, 2)]],
    ![[(1, 0), (2, 2), (5, 0), (3, 2)], [(1, 0), (2, 2), (3, 2)], [(1, 0), (3, 0), (3, 2)],
        [(1, 0), (2, 2), (3, 2)]]] x.1 x.2
  pairWord := (![
    ![[], [], [], []],
    ![[((0, 2), true)], [((0, 2), false), ((2, 1), false), ((0, 2), true)], [],
        [((0, 2), false), ((2, 2), false), ((0, 2), true), ((0, 2), true)]],
    ![[((0, 2), false), ((0, 2), false), ((2, 2), false), ((0, 2), true), ((0, 2), true)], [],
        [((0, 2), false), ((0, 0), true), ((0, 2), true)],
        [((0, 2), false), ((0, 0), true), ((0, 2), true)]],
    ![[((0, 2), false), ((2, 1), true), ((0, 2), true)], [], [((0, 2), false)], []],
    ![[((0, 2), true)], [], [((0, 2), false), ((0, 0), false), ((0, 2), true)],
        [((0, 2), false), ((0, 2), false), ((2, 2), true), ((0, 2), true), ((0, 2), true)]],
    ![[((0, 2), false), ((0, 2), false), ((2, 2), true), ((0, 2), true)],
        [((0, 2), false), ((0, 0), false), ((0, 2), true)], [((0, 2), false)], []]] :
    Fin 6 → Fin 4 → List ((Fin 6 × Fin 4) × Bool))
  start := ((0 : Fin 6), false)
  period := 12
  frame := ⟨1, [], [3], [-2, -5, 13, -13, 8, -2], []⟩
  shiftDen := 1
  shift := [2, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SixThree
