/-
Tests of cutting the circle that carries a chord diagram.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Closure
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Published2.CutCircle

/-!
# Tests of cutting the circle

* `cutChords_closure`, `cutChords_one`, `cutChords_mul`: cutting the closure of a diagram on a line
  gives the diagram back; the connected sum goes to the product of diagrams on a line.
* `circleJoin_cutChords`: as Jacobi diagrams, the diagrams on the line close to the diagram on the
  circle.
-/

namespace Published2.CutCircleSanity

open CutCircle Jacobi StrandChord

noncomputable section

variable {k : Type*} [CommRing k]

/-- Cutting the closure of a diagram on a line gives the diagram back. -/
theorem cutChords_closure (x : ChordAlgebra k (Fin 1)) :
    cutChords k (ChordAlgebra.closure k [0] x) = x :=
  (LinearEquiv.ofBijective _ (ChordAlgebra.closure_single_bijective k)).symm_apply_apply x

/-- Closing the line after cutting the circle gives the diagram on the circle back. -/
theorem closure_cutChords (y : ChordDiagram.Space k 1) :
    ChordAlgebra.closure k [0] (cutChords k y) = y :=
  (LinearEquiv.ofBijective _ (ChordAlgebra.closure_single_bijective k)).apply_symm_apply y

/-- The circle without chords is cut into the line without chords. -/
theorem cutChords_one : cutChords k 1 = 1 := by
  rw [← ChordAlgebra.closure_single_one k, cutChords_closure]

/-- The connected sum of diagrams on a circle is cut into the product of diagrams on a line. -/
theorem cutChords_mul (x y : ChordDiagram.Space k 1) :
    cutChords k (x * y) = cutChords k x * cutChords k y := by
  rw [← closure_cutChords x, ← closure_cutChords y, ← ChordAlgebra.closure_single_mul,
    cutChords_closure, cutChords_closure, cutChords_closure]

/-- As Jacobi diagrams, the diagrams on the line close to the diagram on the circle. -/
theorem circleJoin_cutChords (y : ChordDiagram.Space k 1) :
    StrandResolution.circleJoin k (List.nodup_singleton (0 : Fin 1))
        (fun x => List.mem_singleton.2 (Subsingleton.elim x 0))
        (StrandResolution.downEquiv k (Fin 1) (cutChords k y)) =
      ofChordSpace k y := by
  rw [← StrandResolution.ofChordSpace_closure, closure_cutChords]

end

end Published2.CutCircleSanity
