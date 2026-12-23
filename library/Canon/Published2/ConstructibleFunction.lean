import Mathlib.Topology.Constructible

/-!
# Constructible functions

A constructible function on an algebraic variety takes finitely many values, each of them on a
constructible set. Such functions are integrated by weighting each value with an invariant of the
set where it is taken, such as the Euler characteristic or the class in the Grothendieck ring of
varieties.

## Main definitions

* `Published2.IsConstructibleFunction f`: the function `f` is constructible.
-/

namespace Published2

variable {X A : Type*} [TopologicalSpace X]

/-- A function `f` on a topological space `X`, with values in any set, is *constructible* if it
takes finitely many values, and the set of points where it takes a given value is constructible.

See more: ors-hilbert-scheme-plane p.7 ; standard (Yokura, Characteristic classes of proalgebraic
varieties and motivic measures, arXiv:math/0606352, Section 2 (after MacPherson, 1974))
Convention: the standard setting is a complex algebraic variety with its Zariski topology, here any topological space, with Mathlib's constructible sets. -/
def IsConstructibleFunction (f : X → A) : Prop :=
  (Set.range f).Finite ∧ ∀ a, Topology.IsConstructible (f ⁻¹' {a})

end Published2
