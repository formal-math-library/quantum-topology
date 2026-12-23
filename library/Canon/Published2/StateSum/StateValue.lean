import Canon.StateSum.Model
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The value of a state in a state sum

In a state sum model every labelled triangle has a space of states. When all triangles of a labelled
complex have been given a state and a dual state, every tetrahedron has a value: its partition
function is applied to the states of the two incoming faces and the result is tested with the dual
states of the two outgoing ones. The product of these values is the value of the whole.

## Main definitions

* `Published2.StateSum.tetrahedronValue M P ℓ v φ σ`: the value of the tetrahedron `σ`.
* `Published2.StateSum.totalValue M P ℓ v φ`: the product over all tetrahedra.
-/

open scoped TensorProduct

universe u v w

namespace Published2.StateSum

open _root_.StateSum PreAbstractSimplicialComplex

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] (M : Model.{u, v, w} k I) (P : Set (Fin 4 → V))
  (ℓ : K.OrdEdge → I) (s : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
  (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))

open Classical in
/-- The value of the labelled tetrahedron `σ` for the states `s` and the dual states `φ` of the
triangles. A positively oriented tetrahedron takes the states of its faces `∂₁σ`, `∂₃σ` to the state
space of `∂₀σ` and `∂₂σ`, where the dual states are applied; a negatively oriented one goes the
other way.

See more: barrett-westbury-pl-invariants p.3
Convention: `P` is the set of the positively oriented orderings of tetrahedra. -/
noncomputable def tetrahedronValue (σ : K.OrdTetrahedron) : k :=
  if σ.toFun ∈ P then
    TensorProduct.dualDistrib k _ _ (φ σ.face0 ⊗ₜ[k] φ σ.face2)
      (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (s σ.face1 ⊗ₜ[k] s σ.face3))
  else
    TensorProduct.dualDistrib k _ _ (φ σ.face1 ⊗ₜ[k] φ σ.face3)
      (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (s σ.face0 ⊗ₜ[k] s σ.face2))

/-- The value of a labelled complex for the states `s` and the dual states `φ` of its triangles: the
product of the values of its tetrahedra, which is the value of the tensor product of their partition
functions.

See more: barrett-westbury-pl-invariants p.4 -/
noncomputable def totalValue : k :=
  ∏ᶠ σ : K.OrdTetrahedron, tetrahedronValue M P ℓ s φ σ

end Published2.StateSum
