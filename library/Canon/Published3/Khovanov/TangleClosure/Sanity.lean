/-
Tests for closing up tangle diagrams.
-/
import Canon.Lemmas.Links3.Khovanov.ClosedCircles
import Canon.Published3.Khovanov.TangleClosure

/-!
# Tests for closing up tangle diagrams

The link diagram `W(c) D a` has the crossings of `D`, and the circles of its resolutions are those
of the resolutions of `D` closed up by the two matchings.  Two strands that cross twice are closed
up to the Hopf link and to diagrams of other links.
-/

namespace Published3

namespace TangleClosureSanity

open TangleB KhovanovArc

variable {m n : ℕ}

/-- Property. A tangle diagram without end points is recovered from its link diagram. -/
theorem linkTangle_linkDiagram (D : PD 0 0) : linkTangle (linkDiagram D) = D :=
  PD.ofLinkCode_toLinkCode D

/-- The resolution of the closed diagram that has the smoothing `s` at the crossings of `D`. -/
def closeUpState (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) (s : D.State) :
    (closeUp D a c).State :=
  Fin.append (fun k : Fin 0 => k.elim0) (Fin.append s fun k : Fin 0 => k.elim0)

/-- Property. The circles of a resolution of `W(c) D a` are those of the resolution of `D` closed up
by the two matchings. -/
theorem nonempty_circle_closeUp (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n)
    (c : Matching m) :
    Nonempty (Circle D s a c ≃ (closeUp D a c).Circle (closeUpState D a c s)) :=
  ClosedCircles.nonempty_circle_equiv D s a c

/-- Property. Closing up adds no crossings. -/
theorem numCrossings_closeUp (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) :
    (closeUp D a c).numCrossings = D.numCrossings :=
  Nat.zero_add _

/-- Four strands of which the two in the middle cross once. -/
def middleCrossing : PD (2 * 2) (2 * 2) where
  numCrossings := 1
  edge
    | Sum.inl (0, 0) => Sum.inr (Sum.inl 2)
    | Sum.inl (0, 1) => Sum.inr (Sum.inr 2)
    | Sum.inl (0, 2) => Sum.inr (Sum.inr 1)
    | Sum.inl (0, 3) => Sum.inr (Sum.inl 1)
    | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inr 0)
    | Sum.inr (Sum.inl 1) => Sum.inl (0, 3)
    | Sum.inr (Sum.inl 2) => Sum.inl (0, 0)
    | Sum.inr (Sum.inl 3) => Sum.inr (Sum.inr 3)
    | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inl 0)
    | Sum.inr (Sum.inr 1) => Sum.inl (0, 2)
    | Sum.inr (Sum.inr 2) => Sum.inl (0, 1)
    | Sum.inr (Sum.inr 3) => Sum.inr (Sum.inl 3)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0
  planar := by decide +kernel

/-- The matching of four points that joins neighbours. -/
def neighbours : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![1, 0, 3, 2] j), by decide⟩

/-- The matching of four points with nested arcs. -/
def nested : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![3, 2, 1, 0] j), by decide⟩

/-- Example. Let the two strands in the middle cross twice.  Closed up by arcs between neighbours
this is the diagram of the Hopf link with two crossings: it has two components, and no circle
without crossings. -/
theorem closeUp_hopf :
    (closeUp (middleCrossing.stack middleCrossing) neighbours neighbours).numComponentsB = 2 ∧
      (closeUp (middleCrossing.stack middleCrossing) neighbours neighbours).loops = 0 := by
  decide +kernel

/-- Value. With nested arcs above and below, the outer strands give a circle without crossings
beside a knot diagram; with nested arcs on one side only the diagram is one of a knot. -/
theorem closeUp_nested :
    (closeUp (middleCrossing.stack middleCrossing) nested nested).numComponentsB = 2 ∧
      (closeUp (middleCrossing.stack middleCrossing) nested nested).loops = 1 ∧
      (closeUp (middleCrossing.stack middleCrossing) neighbours nested).numComponentsB = 1 := by
  decide +kernel

end TangleClosureSanity

end Published3
