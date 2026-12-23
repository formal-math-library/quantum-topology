/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.TensorNetwork.Trace

/-!
# The simplicial invariant as a trace

Barrett and Westbury define the simplicial invariant `Z(M)` of a state sum model on a labelled
closed oriented simplicial manifold `M` as a trace.  The state spaces of all triangles of `M`
are tensored to one space `V(M)`.  Every tetrahedron has a partition function, whose two input
factors belong to its faces of sign `-` and whose two output factors to its faces of sign `+`;
as every triangle is once an input and once an output, the partition functions of all
tetrahedra together give an endomorphism of `V(M)`, and `Z(M)` is its trace.

This file makes the definition in this form.  The endomorphism is given by its matrix
coefficients between pure tensors, which are the products over the tetrahedra of the matrix
coefficients of the partition functions.

## Main definitions

* `StateSum.Model.triangleSpace`: the space `V(M)`.
* `StateSum.Model.partitionEnd`: the endomorphism of `V(M)` made of the partition functions of
  all tetrahedra.
* `StateSum.Model.traceInvariant`: the simplicial invariant `Z(M)`, the trace of
  `StateSum.Model.partitionEnd`.
-/

open scoped TensorProduct

universe u v w

namespace StateSum

open PreAbstractSimplicialComplex TensorNetwork

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- The space `V(M)` of a labelled complex: the tensor product, over the ordered triangles of
the complex, of the state spaces of the triangles with their labels. -/
abbrev Model.triangleSpace (M : Model.{u, v, w} k I) (K : PreAbstractSimplicialComplex V)
    (ℓ : K.OrdEdge → I) : Type _ :=
  ⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)

open Classical in
/-- The endomorphism of `V(M)` made of the partition functions of all tetrahedra of a labelled
oriented singular manifold: the linear map whose matrix coefficient between a pure tensor of
vectors `x t` and a pure tensor of linear forms `φ t`, one for each triangle `t`, is the product
over all ordered tetrahedra `σ` of the matrix coefficient of the partition function of `σ`.  For
a positively ordered `σ` this is the value of `φ (∂₀σ) ⊗ φ (∂₂σ)` at the image of
`x (∂₁σ) ⊗ x (∂₃σ)` under `pos`; for a negatively ordered one, the value of
`φ (∂₁σ) ⊗ φ (∂₃σ)` at the image of `x (∂₀σ) ⊗ x (∂₂σ)` under `neg`. -/
noncomputable def Model.partitionEnd (M : Model.{u, v, w} k I) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) : Module.End k (M.triangleSpace K ℓ) :=
  haveI : Finite K.OrdTriangle := finite_ordTriangle hK.1
  haveI : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  letI : Fintype K.OrdTriangle := Fintype.ofFinite _
  letI : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  formEnd (prodWeight (k := k)
    (X := fun t : K.OrdTriangle => M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (Y := fun t : K.OrdTriangle => Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
    (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
    (fun σ => coeffForm (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    (fun σ => coeffForm (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
      (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
    (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩)
    (existsUnique_vectorSlot hK hP) (existsUnique_covectorSlot hK hP))

open Classical in
/-- The simplicial invariant `Z(M)` of a state sum model on a labelled oriented manifold, as a
trace.  The manifold is a complex `K` with totally ordered vertices, the set `P` of its
positively ordered tetrahedra, and a label `ℓ e` on every ordered edge `e`.  The state spaces
of the ordered triangles, with their labels, are tensored to the space `V(M)`; the partition
functions of all tetrahedra, `pos` for the positively ordered and `neg` for the others, take
their two inputs from the faces of sign `-` and put their two outputs on the faces of sign `+`,
and so give an endomorphism of `V(M)`; and `Z(M)` is the trace of this endomorphism.

See more: barrett-westbury-pl-invariants p.3
See more: barrett-westbury-pl-invariants p.4
Convention: the value is `0` unless `K` is a singular manifold and `P` an orientation of it, which is all that the construction uses; the source has closed oriented manifolds. Simplices are ordered by one total order of the vertices; a tetrahedron is `A` if its ordering is in `P`, else `-A`. -/
noncomputable def Model.traceInvariant (M : Model.{u, v, w} k I)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) : k :=
  if h : K.IsSingularManifold ∧ K.IsOrientation P then
    LinearMap.trace k (M.triangleSpace K ℓ) (M.partitionEnd h.1 h.2 ℓ)
  else 0

end StateSum
