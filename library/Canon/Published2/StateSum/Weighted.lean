import Canon.StateSum.Model

/-!
# The weighted sum over labellings

The simplicial invariant of a state sum model depends on the labels of the edges. A state sum adds
up these invariants over a class of labellings, each with the product of the weights of its labels.

## Main definitions

* `Published2.StateSum.weightedSum M d K P L`: the state sum over the labellings in `L`.
-/

universe u v w

namespace Published2.StateSum

open _root_.StateSum

/-- The state sum of a state sum model `M` on an oriented simplicial manifold: the sum of the
simplicial invariants over the labellings `ℓ` of the edges in the class `L`, each multiplied by the
weights `d` of the labels of all edges.

See more: barrett-westbury-pl-invariants p.4
See more: barrett-westbury-pl-invariants p.19
Convention: `L` contains all labellings unless another class is given; factors that depend on the manifold alone, such as a power for its vertices, are left out; a sum with infinitely many non-zero terms is zero. -/
noncomputable def weightedSum {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
    (M : Model.{u, v, w} k I) (d : I → k) (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : Set (K.OrdEdge → I) := Set.univ) : k :=
  ∑ᶠ ℓ ∈ L, simplicialInvariant M K P ℓ * ∏ᶠ e, d (ℓ e)

end Published2.StateSum
