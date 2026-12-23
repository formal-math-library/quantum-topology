/-
The relative twisting number of two lines across an annular covering.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Relative twisting numbers

Let `c` be a simple closed curve on a closed surface of genus at least two, and let `T` be the deck
transformation of the universal covering that translates a lift of `c` by one period.  Dividing the
universal covering by `T` gives the annular covering, in which `c` is the core of an annulus.  Two
other curves `x`, `y` which cross `c` have lifts `α`, `β` which cross the lift of `c`, and these
project to arcs from one end of the annulus to the other.  How often `y` turns around `c` in
comparison with `x` is the algebraic intersection number of the two arcs.

It is counted in the universal covering: the crossings of the arcs come from the translates of `β`
by the powers of `T` that pass from one side of `α` to the other.

## Main definitions

* `Published2.AnnularTwist.forwardSide T α`: the side of the line `α` to which `T` moves it.
* `Published2.AnnularTwist.relativeTwist T α β`: the relative twisting number of `β` against `α`.
-/

open Filter Set

namespace Published2.AnnularTwist

variable {E : Type*} [TopologicalSpace E]

/-- The **forward side** of the line `α` for the homeomorphism `T`: the points which a path joins to
the point `T (α 0)` without meeting the line.  If `α` separates the plane and `T` moves it off
itself, this is the side of `α` which contains its translate.

See more: standard textbooks
Convention: `α` is any map of the real line to any space, usually an embedded line in the plane which is disjoint from its translate. -/
def forwardSide (T : E ≃ₜ E) (α : C(ℝ, E)) : Set E :=
  {z | JoinedIn (range α)ᶜ (T (α 0)) z}

/-- The **relative twisting number** of the line `β` against the line `α` with respect to `T`: the
number of translates `T ^ k ∘ β` which cross `α` forwards, coming from the other side of `α` and
ending on its forward side, less the number of those which cross it backwards.

This is the algebraic intersection number `α · β` of the arcs to which the two lines project in the
annular covering `E / ⟨T⟩`.  For curves `x`, `y`, `c` on a closed surface `T` is the deck
transformation of a lift of `c`, and `α`, `β` are lifts of `x`, `y` which cross that lift from one
side, chosen once and for all.  If one of the two is replaced by another such lift, then the number
changes by at most one.

See more: Masur and Minsky, Geometry of the complex of curves II: Hierarchical structure, Section 2.4
Convention: the number is positive when `β`, run from its start to its end, turns further in the direction of `T` than `α`; it does not depend on the direction of `α`.  Infinitely many crossings in one direction count as none; this does not happen for lifts of curves on a closed surface of genus at least two. -/
noncomputable def relativeTwist (T : E ≃ₜ E) (α β : C(ℝ, E)) : ℤ :=
  {k : ℤ | (∀ᶠ t in atBot, (T ^ k) (β t) ∉ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∈ forwardSide T α}.ncard -
    {k : ℤ | (∀ᶠ t in atBot, (T ^ k) (β t) ∈ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∉ forwardSide T α}.ncard

end Published2.AnnularTwist
