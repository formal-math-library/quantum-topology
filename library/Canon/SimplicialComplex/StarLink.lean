/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The star and the link of a simplex

For a simplex `s` of a complex `K` (Mathlib's `PreAbstractSimplicialComplex V`, whose faces are
nonempty finite sets of vertices) this file defines

* `PreAbstractSimplicialComplex.simplexStar`: the star of `s`, the subcomplex made of the
  simplices of `K` that contain `s` and of all their faces;
* `PreAbstractSimplicialComplex.simplexLink`: the link of `s`, the subcomplex made of the
  simplices of the star of `s` that have no vertex in common with `s`.

Both take `s` as a face of `K`, as the definitions of Barrett and Westbury do.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- The star of a simplex `s` of a complex `K`: the subcomplex of `K` whose faces are the
nonempty sets of vertices contained in some face `u` of `K` with `s ⊆ u`.  These are the
simplices of `K` that contain `s` (among them `s` itself) together with all their faces.

Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex V`: a set of nonempty finite sets of points of `V`, its simplices, closed under nonempty subsets. A simplex is given by its set of vertices, its faces are its nonempty subsets, and a subcomplex is a complex whose simplices lie in `K`.

See more: barrett-westbury-pl-invariants p.16
See more: barrett-westbury-pl-invariants p.16 -/
def simplexStar (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ ∃ u ∈ K.faces, (s : Finset V) ⊆ u ∧ t ⊆ u}
  isRelLowerSet_faces := by
    rintro t ⟨ht, u, hu, hsu, htu⟩
    exact ⟨ht, fun v hvt hv => ⟨hv, u, hu, hsu, hvt.trans htu⟩⟩

/-- The link of a simplex `s` of a complex `K`: the subcomplex whose faces are the faces `t` of
the star of `s` that are disjoint from `s`, that is, have no vertex in common with `s`.

Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex V`: a set of nonempty finite sets of points of `V`, its simplices, closed under nonempty subsets. The union of a family of simplices closed under faces is given as the subcomplex of these simplices; disjoint means no common vertex.

See more: barrett-westbury-pl-invariants p.16
See more: barrett-westbury-pl-invariants p.16 -/
def simplexLink [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    PreAbstractSimplicialComplex V where
  faces := {t | t ∈ (K.simplexStar s).faces ∧ Disjoint t (s : Finset V)}
  isRelLowerSet_faces := by
    rintro t ⟨ht, hts⟩
    exact ⟨((K.simplexStar s).isRelLowerSet_faces ht).1, fun v hvt hv =>
      ⟨((K.simplexStar s).isRelLowerSet_faces ht).2 hvt hv, hts.mono_left hvt⟩⟩

end PreAbstractSimplicialComplex
