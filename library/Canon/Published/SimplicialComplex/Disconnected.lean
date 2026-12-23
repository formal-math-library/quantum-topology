/-
Disconnected simplicial complexes.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Disconnected simplicial complexes

A simplicial complex is disconnected if it falls into two non-empty parts with no simplex in common.
For a finite complex this says that its polyhedron is a disconnected space. Complexes are Mathlib's
`PreAbstractSimplicialComplex V`, whose simplices are given by their sets of vertices.

* `Published.SimplicialComplex.IsDisconnected K`: the complex `K` is disconnected.
-/

namespace Published.SimplicialComplex

variable {V : Type*}

/-- The simplicial complex `K` is *disconnected*: it is the union of two non-empty subcomplexes
`L` and `M` that have no simplex in common.

See more: standard textbooks
Convention: the empty set is not counted as a simplex; the complex without simplices is not disconnected. -/
def IsDisconnected (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ L M : PreAbstractSimplicialComplex V, L ≠ ⊥ ∧ M ≠ ⊥ ∧ L ⊓ M = ⊥ ∧ L ⊔ M = K

end Published.SimplicialComplex
