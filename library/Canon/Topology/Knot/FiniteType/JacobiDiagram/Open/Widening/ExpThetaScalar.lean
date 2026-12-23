import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Mathlib.RingTheory.Algebraic.Basic

namespace ChordDiagramAlgebra.OpenWidening.Scalar

/-- The character of `A` over `ℚ` sending every chord diagram to `1` (it respects
concatenation, the unit, 4T and rotation).

See more: cdm-vassiliev-book, p. 124, Exercise (11).
Catalogue: qt-con-exp-in-the-completed-hopf-algebra-of-chord-diagrams. -/
noncomputable def countOne : ChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨LinearChordDiagram.liftMul ℚ (fun _ : LinearChordDiagram => (1 : ℚ))
    rfl (fun _ _ => (one_mul _).symm), fun {x y} h => by
      refine h.map_eq _ ?_ ?_ <;> intros <;> simp only [LinearChordDiagram.liftMul_of]⟩

/-- The print's assumption fails at this instance: `α = 2` is algebraic over `ℚ`, so it is not
a formal parameter (not transcendental over `ℚ`).
See more: cdm-vassiliev-book, p. 124, Exercise (11).
Catalogue: qt-con-exp-in-the-completed-hopf-algebra-of-chord-diagrams. -/
theorem two_not_transcendental : ¬ Transcendental ℚ (2 : ℚ) :=
  fun h => h (isAlgebraic_algebraMap (2 : ℚ))

end ChordDiagramAlgebra.OpenWidening.Scalar
