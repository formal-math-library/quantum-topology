import Canon.Skein.Diagram.Curve

/-!
# The set of crossings of a curve diagram

A curve diagram on a marked surface has only simple transverse crossings, and finitely many of
them.  `CurveDiagram.crossFinset D` is the finite set of these crossings, the set written
`Cross(D)`.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} [Fact (Module.finrank ℝ E = 2)]

/-- `Cross(D)`: the set of the crossings of a curve diagram `D` on the marked surface `S` with
marked points `P`, as a finite set of points of `S`.  A crossing is a point through which the
diagram passes twice: the image of two distinct parameters `(c, s) ≠ (c', t)`, each a curve of the
diagram with a point of its parameter interval that is not an end of an arc.  These are the points
of `D.cross`; a curve diagram has finitely many of them, which is why the set is given as a
`Finset`.

See more: thurston-positive-basis-skein p.3 -/
noncomputable def crossFinset (D : CurveDiagram I S P) : Finset S :=
  (show {x : S | ∃ a b : (Fin D.nA ⊕ Fin D.nL) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧
      b.2 ∈ openDom b.1 ∧ D.path a.1 a.2 = x ∧ D.path b.1 b.2 = x}.Finite from
    D.doublePoints_finite).toFinset

end CurveDiagram
