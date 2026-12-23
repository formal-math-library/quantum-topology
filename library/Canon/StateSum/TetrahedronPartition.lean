/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The partition function of a labelled tetrahedron

In the state sum models of Barrett and Westbury the edges of a simplicial complex carry labels
from a set `I`, and every labelled triangle has a state space.  The state spaces are given by a
family `H`: the space `H a b c` belongs to the standard triangle `(012)` whose edges `(12)`,
`(02)`, `(01)` carry the labels `a`, `b`, `c`.  A labelled tetrahedron has a partition function,
a linear map between the state spaces of its four faces, one for each of its two orientations.

## Main definitions

* `StateSum.TetrahedronPartition.negFaces k H e₀₁ e₀₂ e₀₃ e₁₂ e₂₃`: the tensor product of the
  state spaces of the faces `(023)` and `(012)` of the labelled tetrahedron `(0123)`.
* `StateSum.TetrahedronPartition.posFaces k H e₀₁ e₀₃ e₁₂ e₁₃ e₂₃`: the tensor product of the
  state spaces of its faces `(123)` and `(013)`.
* `StateSum.TetrahedronPartition k H`: a partition function for every labelled tetrahedron of
  either orientation.
-/

open scoped TensorProduct

universe u v w

namespace StateSum

variable (k : Type u) [Field k] {I : Type v} (H : I → I → I → Type w)
  [∀ a b c, AddCommGroup (H a b c)] [∀ a b c, Module k (H a b c)]

namespace TetrahedronPartition

/-- The state space `H(e₂₃, e₀₃, e₀₂) ⊗ H(e₁₂, e₀₂, e₀₁)` of the faces `(023)` and `(012)` of the
tetrahedron `(0123)` whose edge with the vertices `i < j` carries the label `eᵢⱼ`.  These are the
two faces whose coefficient in the boundary of `+(0123)` is `-1`. -/
def negFaces (e01 e02 e03 e12 e23 : I) : Type w :=
  H e23 e03 e02 ⊗[k] H e12 e02 e01

/-- The state space `H(e₂₃, e₁₃, e₁₂) ⊗ H(e₁₃, e₀₃, e₀₁)` of the faces `(123)` and `(013)` of the
tetrahedron `(0123)` whose edge with the vertices `i < j` carries the label `eᵢⱼ`.  These are the
two faces whose coefficient in the boundary of `+(0123)` is `+1`. -/
def posFaces (e01 e03 e12 e13 e23 : I) : Type w :=
  H e23 e13 e12 ⊗[k] H e13 e03 e01

instance instAddCommGroupNegFaces (e01 e02 e03 e12 e23 : I) :
    AddCommGroup (negFaces k H e01 e02 e03 e12 e23) := by
  delta negFaces
  exact TensorProduct.addCommGroup

instance instModuleNegFaces (e01 e02 e03 e12 e23 : I) :
    Module k (negFaces k H e01 e02 e03 e12 e23) := by
  delta negFaces
  exact TensorProduct.instModule

instance instAddCommGroupPosFaces (e01 e03 e12 e13 e23 : I) :
    AddCommGroup (posFaces k H e01 e03 e12 e13 e23) := by
  delta posFaces
  exact TensorProduct.addCommGroup

instance instModulePosFaces (e01 e03 e12 e13 e23 : I) :
    Module k (posFaces k H e01 e03 e12 e13 e23) := by
  delta posFaces
  exact TensorProduct.instModule

end TetrahedronPartition

/-- The partition functions of the labelled tetrahedra, for a set `I` of labels and the state
spaces `H a b c` of the labelled triangles, which are vector spaces over the field `k`.  Let the
edge with the vertices `i < j` of the tetrahedron `(0123)` carry the label `eᵢⱼ`.  The partition
function `pos` of the tetrahedron `+(0123)` with these labels is a linear map
`H(e₂₃, e₀₃, e₀₂) ⊗ H(e₁₂, e₀₂, e₀₁) → H(e₂₃, e₁₃, e₁₂) ⊗ H(e₁₃, e₀₃, e₀₁)`,
from the state spaces of the faces `(023)` and `(012)` to those of the faces `(123)` and `(013)`,
and the partition function `neg` of the oppositely oriented tetrahedron `-(0123)` with the same
labels is a linear map in the other direction.  Each face contributes the one factor that is its
state space; the faces of the source of `pos` are those with the coefficient `-1` in the boundary
of `+(0123)`, the faces of its target those with the coefficient `+1`.  With the set of labels and
the state spaces of the triangles these maps are the data of a state sum model.

See more: barrett-westbury-pl-invariants p.3
Convention: the labels are the six arguments `e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃` in this order, one partition function for each choice of them; no condition relates `pos` and `neg`, and the state spaces need not be finite-dimensional. -/
structure TetrahedronPartition where
  /-- The partition function of the labelled tetrahedron `+(0123)`. -/
  pos : ∀ e01 e02 e03 e12 e13 e23 : I,
    TetrahedronPartition.negFaces k H e01 e02 e03 e12 e23 →ₗ[k]
      TetrahedronPartition.posFaces k H e01 e03 e12 e13 e23
  /-- The partition function of the labelled tetrahedron `-(0123)`. -/
  neg : ∀ e01 e02 e03 e12 e13 e23 : I,
    TetrahedronPartition.posFaces k H e01 e03 e12 e13 e23 →ₗ[k]
      TetrahedronPartition.negFaces k H e01 e02 e03 e12 e23

end StateSum
