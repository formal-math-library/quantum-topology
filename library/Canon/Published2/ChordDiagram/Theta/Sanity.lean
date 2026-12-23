import Canon.Published2.ChordDiagram.Theta
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Order

/-!
# Tests for the chord diagram with one chord
-/

namespace Published2.SingleChord.Sanity

open ChordDiagram

/-- `Θ` is the only chord diagram of order one on a circle. -/
theorem order_eq_one_iff (D : OnCircles 1) : D.order = 1 ↔ D = SingleChord.theta := by
  have key : OnCircles.ofOrder 1 1 = {SingleChord.theta} := by decide
  rw [← OnCircles.mem_ofOrder, key, Finset.mem_singleton]

/-- Its chord is isolated. -/
theorem hasIsolatedChord_theta : SingleChord.theta.HasIsolatedChord := by
  decide

/-- It vanishes among unframed chord diagrams. -/
theorem reducedSpace_of_theta (R : Type*) [CommRing R] :
    ReducedSpace.of R SingleChord.theta = 0 :=
  ReducedSpace.of_eq_zero_of_hasIsolatedChord R hasIsolatedChord_theta

/-- `Θ` is the diagram of the exponential `exp(αΘ)`. -/
theorem theta_eq : SingleChord.theta = ChordDiagram.theta :=
  rfl

end Published2.SingleChord.Sanity
