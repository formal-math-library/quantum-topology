/-
Peripheral simple diagrams of punctured surfaces.
-/
import Canon.Surface.Curve
import Canon.Surface.Peripheral

/-!
# Peripheral simple diagrams

Let `F` be a punctured surface: a closed surface with a finite set of points, the punctures,
removed.  A loop of `F` is trivial when it bounds a disc of `F`, and peripheral when it cuts
off from the closed surface a disc with exactly one puncture in it.  A simple diagram of `F` is
a finite union of pairwise disjoint loops none of which is trivial; it is peripheral when all
its loops are.  The empty diagram is peripheral.

As in `Canon.Surface.Multicurve` and `Canon.Surface.Peripheral` the punctured surface is a bare
topological space `X`: neither the closed surface nor the punctures are part of the data.

## Main definitions

* `Surface.IsPeripheralSimpleDiagram α`: the subset `α` of `X` is a peripheral simple diagram.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `α` of a space `X` (in the source: a closed surface without finitely many of its
points) is a *peripheral simple diagram* if it is the union of finitely many pairwise disjoint
peripheral loops of `X`, none of which bounds a disc in `X`.  The number of loops may be zero:
the empty set is a peripheral simple diagram.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7
Convention: the punctured surface is a bare space and loops are topological circles, as in `Surface.IsPeripheralLoop`. A loop that is peripheral and also bounds a disc of the punctured surface is left out: the plane, a sphere with one puncture, has the empty diagram only. -/
def IsPeripheralSimpleDiagram (α : Set X) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Set X),
    (∀ i, IsPeripheralLoop (c i) ∧ ¬ BoundsDisk (c i)) ∧
    Pairwise (Function.onFun Disjoint c) ∧ α = ⋃ i, c i

end Surface
