/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Algebra.BigOperators.Finprod

/-!
# State sums of Turaev–Viro type on an ordered simplicial complex

A state of a simplicial complex puts a label on every edge and, on every triangle, one of the
states that the labels of its three edges allow.  Every simplex has a weight, which depends on
the labels and states of its faces, and the state sum adds up the products of all the weights
over all states.  With quantum `6j`-symbols as weights of the tetrahedra this is the invariant of
Turaev and Viro; with `6j`-symbols of a fusion category it is the invariant of Ocneanu and of
Barrett and Westbury, in which the states of a triangle number a basis of its space of
multiplicities.

## Main definitions

* `Published.StateSum.stateSum`: the state sum of a complex with given weights.
-/

open PreAbstractSimplicialComplex

universe u v w

namespace Published.StateSum

variable (R : Type u) {I : Type v} (S : I → I → I → Type w)

/-- The values in `R` of a weight of the tetrahedron `(0123)` with ordered vertices.  The weight
depends on the labels `eᵢⱼ` of its edges `(ij)`, `i < j`, and on the states of its faces `(123)`,
`(023)`, `(013)` and `(012)`, in this order; here `S a b c` is the set of states of the triangle
`(012)` whose edges `(12)`, `(02)`, `(01)` have the labels `a`, `b`, `c`. -/
abbrev TetrahedronWeight : Type _ :=
  ∀ e01 e02 e03 e12 e13 e23 : I,
    S e23 e13 e12 → S e23 e03 e02 → S e13 e03 e01 → S e12 e02 e01 → R

variable {R S} [CommSemiring R] {V : Type*} [LT V] [DecidableEq V]

/-- The state sum of Turaev–Viro type, with given local weights, of a simplicial complex `K` whose
simplices are ordered: `∏_v ν(v) ∑_ℓ ∏_e μ(e; ℓ) ∑_s ∏_t θ(t; ℓ, s) ∏_σ W(σ; ℓ, s)`.

Here `ℓ` runs over the labellings of the edges of `K` by elements of `I`, and `s` over the choices
of a state for every triangle, the states of a triangle `(xyz)`, `x < y < z`, being the elements of
`S a b c` for the labels `a`, `b`, `c` of its edges `(yz)`, `(xz)`, `(xy)`.  The products run over
the vertices `v`, the edges `e`, the triangles `t` and the tetrahedra `σ` of `K`; the weight of a
simplex depends on the labels and states of its faces, and may differ from simplex to simplex, as
it does for the two orientations of a tetrahedron, or for vertices and edges in the boundary.

For a state sum model of Barrett and Westbury the states of a triangle are the members of a basis of
its state space, and the weights of the tetrahedra are the matrix coefficients of their partition
functions.  For the invariants of 3-manifolds these are `6j`-symbols, the weights of the edges are
quantum dimensions, and every vertex has the weight `w⁻¹`, where `w` is the sum of the squares of
the quantum dimensions.

See more: barrett-westbury-pl-invariants p.3 ; barrett-westbury-pl-invariants p.4
See more: ohtsuki-problems-invariants p.137 ; detcherry-kalfagianni-yang-tv-volume p.10
Convention: all simplices may carry weights; Ohtsuki has `ν = w⁻¹` and `θ = 1`, Detcherry, Kalfagianni and Yang have one state for an admissible triangle, none for others, and `θ = 1/|f|`. In the sources `K`, `I` and the sets of states are finite; a sum with infinitely many non-zero terms is `0`. -/
noncomputable def stateSum (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (ν : V → R) (μ : K.OrdEdge → I → R) (θ : K.OrdTriangle → ∀ a b c : I, S a b c → R)
    (W : K.OrdTetrahedron → TetrahedronWeight R S) : R :=
  (∏ᶠ v ∈ K.vertices, ν v) *
    ∑ᶠ ℓ : K.OrdEdge → I, (∏ᶠ e, μ e (ℓ e)) *
      ∑ᶠ s : ∀ t : K.OrdTriangle, S (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
        (∏ᶠ t, θ t _ _ _ (s t)) *
          ∏ᶠ σ : K.OrdTetrahedron,
            W σ (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge1) (ℓ σ.face0.edge0)
              (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3)

end Published.StateSum
