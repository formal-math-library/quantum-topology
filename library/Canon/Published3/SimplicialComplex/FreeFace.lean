/-
Free faces of simplicial complexes.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Free faces

A free face of a simplex is a proper face of this simplex and of no other simplex of the complex.
An elementary collapse removes a simplex together with a free face of it.  In a triangulation of a
manifold the free faces are the simplices of codimension one that lie in the boundary.

## Main definition

* `Published3.IsFreeFace K τ σ`: the simplex `τ` of the complex `K` is a free face of `σ`.
-/

namespace Published3

/-- The simplex `τ` of the complex `K` is a **free face** of the simplex `σ`: among the simplices of
`K` it is a proper face of `σ` alone.  Then `σ` has one vertex more than `τ`, and it is principal,
that is, a proper face of no simplex of `K`.

See more: cmmn-complexity-non-orientable p.3
Convention: a complex is Mathlib's `PreAbstractSimplicialComplex V`, so a simplex is given by the set of its vertices. -/
def IsFreeFace {V : Type*} (K : PreAbstractSimplicialComplex V) (τ σ : Finset V) : Prop :=
  τ ∈ K.faces ∧ {ρ ∈ K.faces | τ ⊂ ρ} = {σ}

end Published3
