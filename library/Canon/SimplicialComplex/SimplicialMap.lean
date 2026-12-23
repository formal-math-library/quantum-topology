/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Combinatorial maps and simplicial maps of complexes

A complex in the sense of Barrett and Westbury, a finite set of vertices with a family of
subsets, the simplices, that is closed under passing to subsets, is Mathlib's
`PreAbstractSimplicialComplex V` (the empty simplex is left out, and vertex sets need not be
finite).  A simplicial complex in their sense is a complex in which every simplex carries a total
order of its vertices, the order of a face being the restriction of the order of the simplex.
Such a family of orders is the same as one relation `r` on the vertices that restricts to a
strict total order on every simplex: two vertices are compared in the simplices that contain
both, and all of these agree.

## Main definitions

* `PreAbstractSimplicialComplex.IsCombinatorial K L f`: the map `f` of the vertices is a
  combinatorial map from `K` to `L`.
* `PreAbstractSimplicialComplex.IsVertexOrder K r`: the relation `r` orders the vertices of
  every simplex of `K`, so that `K` with `r` is a simplicial complex.
* `PreAbstractSimplicialComplex.IsSimplicial K r L s f`: `f` is a simplicial map between the
  simplicial complexes `(K, r)` and `(L, s)`.
-/

namespace PreAbstractSimplicialComplex

variable {V W : Type*}

/-- A combinatorial map `f : K → L` of complexes: a map `f` of the vertices such that the image
`f(σ)` of every simplex `σ` of `K` is a simplex of `L`.  The image may have fewer vertices than
`σ`: a combinatorial map may collapse a simplex onto one of lower dimension.

See more: barrett-westbury-pl-invariants p.2
Convention: `f` is a function on the whole type `V` of which the vertices of `K` are members; only its values at the vertices of `K` matter. Complexes are Mathlib's, without the empty simplex and not supposed finite, where the source has finitely many vertices. -/
def IsCombinatorial [DecidableEq W] (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f : V → W) : Prop :=
  ∀ σ ∈ K.faces, σ.image f ∈ L.faces

/-- The relation `r` orders the simplices of the complex `K`: on the vertices of every simplex
of `K` it is a strict total order.  The order of a simplex is then the restriction of `r`, and
the order of a face of a simplex is the restriction of the order of the simplex. -/
def IsVertexOrder (K : PreAbstractSimplicialComplex V) (r : V → V → Prop) : Prop :=
  ∀ σ ∈ K.faces, (∀ v ∈ σ, ¬ r v v) ∧
    (∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, r u v → r v w → r u w) ∧
    ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → r v w ∨ r w v

/-- A simplicial map `f : K → L` of simplicial complexes, that is, of complexes in which every
simplex carries a total order of its vertices, compatibly with passing to faces: a combinatorial
map `f` of the underlying complexes that respects the orders in the weak sense, so that for
every simplex `σ` of `K` and all vertices `v < w` of `σ`, either `f v = f w` or `f v < f w` in
the order of the simplex `f(σ)` of `L`.

The orders of the simplices of `K` are given by the relation `r` and those of `L` by the
relation `s`, each the restriction of the relation to the vertices of the simplex.

See more: barrett-westbury-pl-invariants p.2
Convention: the orders of all simplices of a complex are given by one relation on the vertices, which is a strict total order on each simplex (`IsVertexOrder`); `f` is not simplicial unless `r` and `s` are of this kind. Complexes are Mathlib's, without the empty simplex and not supposed finite. -/
def IsSimplicial [DecidableEq W] (K : PreAbstractSimplicialComplex V) (r : V → V → Prop)
    (L : PreAbstractSimplicialComplex W) (s : W → W → Prop) (f : V → W) : Prop :=
  K.IsVertexOrder r ∧ L.IsVertexOrder s ∧ K.IsCombinatorial L f ∧
    ∀ σ ∈ K.faces, ∀ v ∈ σ, ∀ w ∈ σ, r v w → f v = f w ∨ s (f v) (f w)

end PreAbstractSimplicialComplex
