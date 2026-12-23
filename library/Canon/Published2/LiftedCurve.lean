/-
Lifts of closed curves to coverings, unrolled to the line.
-/
import Canon.Topology.Covering.Deck
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lifts of closed curves

A closed curve in the base of a covering need not lift to a closed curve.  Unrolled to the real line
it always lifts, and in a universal covering some deck transformation moves the lift along itself by
one period.  For an essential curve on a closed surface of genus at least two the lift is a line
which joins two points at infinity, the axis of the deck transformation up to bounded distance.

## Main definition

* `Published2.LiftedCurve p γ`: a lift of the closed curve `γ` with its deck transformation.
-/

namespace Published2

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A **lift of the closed curve** `γ` to the total space of the covering `p : E → X`: a map `line`
of the real line to `E` which lies over the curve, `p (line t) = γ (exp (2πit))`, together with a
deck transformation `deck` which translates it by one period, `line (t + 1) = deck (line t)`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Kabiraj, Goldman bracket and length equivalent filling curves, arXiv:1511.06563, Section 2;
Dowdall, Dilatation versus self-intersection number for point-pushing pseudo-Anosov homeomorphisms,
arXiv:1004.3936
Convention: the curve is run once counterclockwise per unit of the parameter; `γ` is any closed curve, usually a simple one, and `p` any map, usually a universal covering, where every lift has a deck transformation. -/
structure LiftedCurve (p : E → X) (γ : C(Circle, X)) where
  /-- The lift, parametrised by the real line. -/
  line : C(ℝ, E)
  /-- The deck transformation. -/
  deck : deckTransformations p
  /-- The lift lies over the curve. -/
  proj_line (t : ℝ) : p (line t) = γ (Circle.exp (2 * Real.pi * t))
  /-- The deck transformation moves the lift by one period. -/
  line_add_one (t : ℝ) : line (t + 1) = (deck : E ≃ₜ E) (line t)

end Published2
