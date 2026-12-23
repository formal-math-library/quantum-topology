/-
Taut curve diagrams.
-/
import Canon.Skein.Diagram.Curve

/-!
# Taut curve diagrams

A curve diagram on a marked surface is taut when it has as few crossings as a diagram of its
homotopy class can have and none of its components is null-homotopic.

* `CurveDiagram.IsTautDiagram D` : the curve diagram `D` is taut.
-/

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The curve diagram `D` on a marked surface is taut when two conditions hold. First, no curve
diagram on the surface that is homotopic to `D` has strictly fewer crossings than `D`: the
diagram `D` has the least number of crossings in its homotopy class. Second, `D` has no trivial
component: none of its components is null-homotopic.

See more: thurston-positive-basis-skein p.2 -/
def IsTautDiagram : Prop :=
  (¬ ∃ D' : CurveDiagram I S P, D.Homotopic D' ∧ D'.cross.ncard < D.cross.ncard) ∧
    ¬ ∃ c, D.IsTrivialComponent c

end CurveDiagram
