import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Topology.CWComplex.Classical.Basic

/-!
# CW approximations

* `Published3.IsCWApproximation f`: the map `f : Z → X` is a CW approximation of the space `X`.
-/

universe u v

namespace Published3

variable {Z : Type u} {X : Type v} [TopologicalSpace Z] [TopologicalSpace X]

/-- The continuous map `f : Z → X` is a **CW approximation** of `X`: it is a weak homotopy
equivalence, and `Z` is a CW complex.

See more: standard textbooks -/
def IsCWApproximation (f : C(Z, X)) : Prop :=
  Nonempty (Topology.CWSpace Z) ∧ f.IsWeakHomotopyEquiv

end Published3
