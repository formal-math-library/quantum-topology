/-
The deck transformations that translate the lifts of the curves of one free homotopy class.
-/
import Canon.Goldman.LoopBracket
import Canon.Topology.Covering.Deck

/-!
# Deck transformations of a free homotopy class

Unrolled to the line, a closed curve in the base of a covering lifts to a path without end, and
where the covering is the universal one a deck transformation moves this path along itself by one
period.  Other lifts, and other curves of the same free homotopy class, give the conjugates of
that deck transformation.

## Main definitions

* `Published2.Covering.deckClass p c`: the deck transformations found in this way.
-/

noncomputable section

namespace Published2.Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The set of deck transformations `D` of `p : E → X` that belong to the free homotopy class `c`
of closed curves in `X`: some curve `γ` of the class has a lift `δ : ℝ → E`, that is
`p (δ t) = γ (exp (2πit))`, which `D` translates by one period, `δ (t + 1) = D (δ t)`.

For a universal covering the deck group is the fundamental group of the base, and this set is the
conjugacy class that belongs to `c`.

See more: standard notion (deck transformations of the universal covering that belong to a free homotopy class of closed curves)
Convention: the curve is run once counterclockwise; `p` may be any map, the notion is meant for a covering map. -/
def deckClass (p : E → X) (c : Goldman.FreeLoopClass X) : Set (deckTransformations p) :=
  {D | ∃ (γ : C(Circle, X)) (δ : C(ℝ, E)), Goldman.FreeLoopClass.mk γ = c ∧
    (∀ t : ℝ, p (δ t) = γ (Circle.exp (2 * Real.pi * t))) ∧
      ∀ t : ℝ, δ (t + 1) = (D : E ≃ₜ E) (δ t)}

end Published2.Covering

end
