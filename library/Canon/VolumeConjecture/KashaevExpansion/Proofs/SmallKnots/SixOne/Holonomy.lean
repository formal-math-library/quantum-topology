/-
Certified holonomy of the mirrored closed word of the knot 6₁.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Complement

/-!
# The certified holonomy of the knot `6₁`

For the closure diagram of the mirrored word of `6₁`, the edge-ends as words in the pairings of
the gluing data and the pairings as words in the edge-ends.  The parallel at the first visit
translates below the real axis, so the data carry the orientation of the positive structure: its
group is the group of the pairings moved by a Möbius transformation.

## Main results

* `VolumeConjecture.Expansion.SixOne.holonomyData_isValid`
-/

namespace VolumeConjecture.Expansion.SixOne

open Canon

/-- The representation of the diagram in the pairings, with its cusp frame. -/
def holonomyData : HolonomyData 4 (BraidWord.closureDiagram mirrorWord) where
  arcWord x := ![
    ![[(0, 2), (0, 2), (2, 2), (3, 2)], [(0, 2)], [(0, 2), (2, 2)], [(0, 2)]],
    ![[(0, 2), (0, 2), (2, 2), (2, 2), (0, 2), (1, 3), (3, 2), (3, 2)], [(0, 2)],
      [(0, 2), (2, 3), (0, 2), (1, 3), (3, 2)], [(0, 2)]],
    ![[(0, 2)], [(0, 2), (2, 2), (3, 0), (0, 2), (1, 0)], [(0, 2), (0, 2), (2, 2), (3, 2)],
      [(0, 2), (2, 2), (3, 0), (0, 2), (1, 0)]],
    ![[(0, 2), (2, 2), (3, 0), (0, 2), (1, 0)], [(0, 2), (2, 3), (0, 2), (1, 3), (3, 2)],
      [(0, 2), (2, 2), (0, 2), (1, 3), (3, 2)], [(0, 2), (2, 3), (0, 2), (1, 3), (3, 2)]],
    ![[(0, 2), (2, 3), (0, 2), (1, 3), (3, 2)], [(0, 2), (0, 2), (2, 2), (3, 2)],
      [(0, 2), (2, 2), (3, 0), (0, 2), (1, 0)], [(0, 2), (0, 2), (2, 2), (3, 2)]],
    ![[(0, 2), (2, 2), (0, 2), (1, 3), (3, 2)], [(0, 2), (2, 2)], [(0, 2)], [(0, 2), (2, 2)]],
    ![[(0, 2), (2, 2)], [(0, 2), (0, 2), (2, 2), (3, 2)],
      [(0, 2), (0, 2), (2, 2), (2, 2), (0, 2), (1, 3), (3, 2), (3, 2)],
      [(0, 2), (0, 2), (2, 2), (3, 2)]]] x.1 x.2
  pairWord := (![
    ![[], [], [((0, 1), true)], []],
    ![[((0, 1), true), ((0, 2), false), ((1, 2), false), ((0, 1), true)], [],
      [((0, 1), true), ((0, 2), false), ((1, 2), false), ((0, 1), true)],
      [((0, 2), false), ((0, 1), true)]],
    ![[((0, 1), true), ((0, 2), false), ((1, 2), false), ((0, 0), true), ((0, 2), true)], [],
      [((0, 1), false), ((0, 2), true)],
      [((0, 1), false), ((0, 1), false), ((0, 0), true), ((0, 2), true)]],
    ![[((0, 0), false), ((1, 0), false), ((0, 1), false), ((0, 0), true), ((0, 2), true)], [],
      [((0, 1), false)],
      [((0, 1), false), ((0, 1), false), ((0, 0), true), ((0, 2), true)]]] :
    Fin 4 → Fin 4 → List ((Fin 7 × Fin 4) × Bool))
  start := ((0 : Fin 7), false)
  period := 14
  frame := ⟨1, [-2, 3, 2, 3], [1], [0, 3, 2, 2], []⟩
  shiftDen := 1
  shift := [-3, 0, -4]

/-- The data pass the tests. -/
theorem holonomyData_isValid : holonomyData.isValid gluingData = true := by
  decide +kernel

end VolumeConjecture.Expansion.SixOne
