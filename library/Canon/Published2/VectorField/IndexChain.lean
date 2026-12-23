/-
The chain of the zeros of a vector field, and 1-chains that it bounds.
-/
import Canon.Published2.VectorField.Index
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The index chain of a vector field

A vector field with finitely many zeros has an index at each of them.  The zeros with these weights
form a singular 0-chain.  A 1-chain with this boundary joins the zeros with each other; vector
fields with such 1-chains represent the Euler structures of a manifold.

## Main definitions

* `Published2.VectorField.IsIndexChain I V z`: the singular 0-chain `z` is the sum of the zeros of
  the vector field `V`, with their indices as weights.
* `Published2.VectorField.IsEulerChain I A V c`: the vector field `V` has no zeros on `A`, and the
  1-chain `c` outside `A` has the zeros of `V` as its boundary.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

namespace Published2.VectorField

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The singular 0-chain `z` is the **index chain** of the vector field `V` on the manifold `M`: the
field is continuous and has finitely many zeros, all of them in the interior of `M`, and `z` is the
sum of these points, each with the index of `V` there as its weight.

See more: Burghelea, Haller, Euler structures, the variety of representations and the Milnor-Turaev torsion (2006) -/
def IsIndexChain (V : ∀ x : M, TangentSpace I x) (z : singularChain M 0) : Prop :=
  Continuous (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧ (∀ p, V p = 0 → I.IsInteriorPoint p) ∧
    ∃ h : {p | V p = 0}.Finite, z = ∑ p ∈ h.toFinset, Finsupp.single
      ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)).symm (.const _ p)) (index I V p)

/-- The singular 1-chain `c` on the manifold `M` is an **Euler chain** of the vector field `V`,
outside the subset `A` of `M`: the field has no zeros on `A`, the chain lies outside `A`, and its
boundary is the index chain of `V`.  The pair of `V` and `c` represents an Euler structure on `M`.

See more: Burghelea, Haller, Euler structures, the variety of representations and the Milnor-Turaev torsion (2006)
Convention: the boundary of a path is its end minus its start; the reference has a closed manifold and no set `A`, which is the case `A = ∅`. -/
def IsEulerChain (A : Set M) (V : ∀ x : M, TangentSpace I x) (c : singularChain M 1) : Prop :=
  (∀ p ∈ A, V p ≠ 0) ∧ c ∈ singularChainsIn M Aᶜ 1 ∧ IsIndexChain I V (singularChainBoundary M 1 c)

end Published2.VectorField
