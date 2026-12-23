import Canon.Knot.DoubleTwist.Sanity
import Canon.Published3.Diagram.TwistKnotDiagram

/-!
# Tests for the twist knot diagrams

* Counts: the diagram of `J(2, l)` has `|l| + 2` crossings and one component.
* Small cases: the two trefoils, the figure-eight knot, and the diagrams that are alternating.
* Signs: the crossings of the band and of the clasp, in whichever direction the knot is run.
* Even numbers of half twists give the diagrams of the twist knots with full twists.
-/

namespace Published3.TwistKnotDiagramSanity

open scoped Manifold

open Diagram Diagram.Example Knot.DoubleTwistSanity

/-! ### Counts -/

/-- The diagram of `J(2, l)` has `|l| + 2` crossings. -/
theorem numCrossings_twistKnotDiagram (l : ℤ) :
    (twistKnotDiagram l).numCrossings = l.natAbs + 2 :=
  (numCrossings_doubleTwistDiagram 2 l).trans (Nat.add_comm _ _)

/-- The diagram of `J(2, l)` is a knot diagram: it has one component. -/
theorem numComponents_twistKnotDiagram (l : ℤ) : (twistKnotDiagram l).numComponentsB = 1 :=
  (numComponents_doubleTwistDiagram_eq_one_iff 2 l).2 (.inl even_two)

/-! ### Small cases -/

set_option maxRecDepth 100000 in
/-- The diagram of `J(2, -2)` is the standard diagram of the figure-eight knot. -/
theorem twistKnotDiagram_neg_two : (twistKnotDiagram (-2)).Iso Example.figureEight := by decide

/-- The diagram of `J(2, -1)` is the standard diagram of the right-handed trefoil, and not that of
the left-handed one. -/
theorem twistKnotDiagram_neg_one :
    (twistKnotDiagram (-1)).Iso trefoilRight ∧ ¬ (twistKnotDiagram (-1)).Iso trefoilLeft := by
  decide

set_option maxRecDepth 100000 in
/-- The diagrams of `J(2, -1)`, …, `J(2, -4)`, whose band is twisted against the clasp, are
alternating; those of `J(2, 1)`, …, `J(2, 4)` are not. -/
theorem isAlternating_twistKnotDiagram :
    (∀ l ∈ [-1, -2, -3, -4], (twistKnotDiagram l).IsAlternating) ∧
      ∀ l ∈ [1, 2, 3, 4], ¬ (twistKnotDiagram l).IsAlternating := by
  decide

/-- The knots with the diagram of `J(2, l)` are the double twist knots `J(2, l)`; in particular the
figure-eight knot has the diagram of `J(2, -2)`. -/
theorem isDiagramOfSphere_twistKnotDiagram :
    (∀ (l : ℤ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      Knot.IsDoubleTwist 2 l K ↔ ∃ o, (twistKnotDiagram l).IsDiagramOfSphere o K) ∧
      ∃ o, (twistKnotDiagram (-2)).IsDiagramOfSphere o Knot.figureEight.toSphere :=
  ⟨fun _ _ => Iff.rfl, isDoubleTwist_two_neg_two_figureEight⟩

/-- For an even number of half twists the diagram is the one of the twist knot with `p` full
twists. -/
theorem twistKnotDiagram_two_mul (p : ℤ) : twistKnotDiagram (2 * p) = Knot.twistKnotDiagram p := rfl

/-! ### Signs -/

/-- The directions of the darts of the diagram of `J(2, l)` for one of the two directions of the
knot.  The strands of the band run against each other; those of the clasp run side by side when the
number of half twists is odd, and against each other when it is even. -/
def out (l : ℤ) (d : (twistKnotDiagram l).Dart) : Bool :=
  if d.1.val < l.natAbs then decide (d.2 = 1 ∨ d.2 = 2) != decide (d.1.val % 2 = 1)
  else if l.natAbs % 2 = 1 then decide (d.2 = 1 ∨ d.2 = 2)
  else if d.1.val = l.natAbs then decide (d.2 = 0 ∨ d.2 = 1) else decide (d.2 = 2 ∨ d.2 = 3)

set_option maxRecDepth 100000 in
/-- For `l` between `-4` and `4`, in whichever direction the knot `J(2, l)` is run, the crossings of
the band are negative if `l > 0` and positive if `l < 0`; the two crossings of the clasp are
negative if `l` is even and positive if `l` is odd. -/
theorem sign_twistKnotDiagram :
    ∀ l ∈ [-4, -3, -2, -1, 0, 1, 2, 3, 4], ∀ (o : (twistKnotDiagram l).Orientation) c,
      (twistKnotDiagram l).sign o c =
        if c.val < l.natAbs then -l.sign else if l.natAbs % 2 = 0 then -1 else 1 := by
  have key : ∀ l ∈ [-4, -3, -2, -1, 0, 1, 2, 3, 4],
      (∀ d, out l ((twistKnotDiagram l).edge d) = !out l d) ∧
      (∀ d, out l ((twistKnotDiagram l).opp d) = !out l d) ∧
      ∀ c : (twistKnotDiagram l).Crossing,
        (if ((out l (c, 0) == out l (c, 1)) != (twistKnotDiagram l).oddOver c) = true
          then (1 : ℤ) else -1) =
        if c.val < l.natAbs then -l.sign else if l.natAbs % 2 = 0 then -1 else 1 := by
    decide +kernel
  intro l hl o c
  obtain ⟨h1, h2, h3⟩ := key l hl
  rw [PD.sign_eq_of_numComponents_eq_one _ (numComponents_twistKnotDiagram l) o
    ⟨out l, h1, h2, o.loopDir⟩ c]
  exact h3 c

end Published3.TwistKnotDiagramSanity
