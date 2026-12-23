/-
Even simple diagrams on surfaces.
-/
import Canon.Surface.Multicurve
import Canon.Surface.Intersection

/-!
# Even diagrams

A simple diagram on a surface is even if it meets every simple closed curve an even number of
times, the number of common points being counted after the two have been moved by isotopies so
as to meet as little as possible.  As in `Canon.Surface.Multicurve` the notion is stated for
subsets of an arbitrary topological space.

## Main definitions

* `Surface.IsEvenDiagram α`: `α` is a multicurve whose geometric intersection number with every
  simple closed curve is even.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `α` of `X` is an *even diagram* if it is a multicurve (a simple diagram) and its
geometric intersection number `i(α, β)` with every simple closed curve `β` of `X` is an even
natural number, that is, `i(α, β) = 0` modulo `2`.

See more: fkl-unicity p.13
Convention: the intersection number takes values in `ℕ∞`; an infinite value does not count as even. -/
def IsEvenDiagram (α : Set X) : Prop :=
  IsMulticurve α ∧
    ∀ β : Set X, IsSimpleClosedCurve β → ∃ n : ℕ, Even n ∧ geometricIntersection α β = n

end Surface
