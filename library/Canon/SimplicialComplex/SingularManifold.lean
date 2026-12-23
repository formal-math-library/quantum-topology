/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Links, singular 3-manifolds and orientations of simplicial complexes

A complex in the sense of Barrett and Westbury (a finite set of vertices with a family of
subsets closed under passing to subsets) is Mathlib's `PreAbstractSimplicialComplex V` with
finitely many faces.  This file adds, in that namespace,

* `PreAbstractSimplicialComplex.link`: the link of a simplex;
* `PreAbstractSimplicialComplex.IsSingularManifold`: singular 3-manifolds, the complexes on which
  the Barrett–Westbury state sum is defined;
* `PreAbstractSimplicialComplex.IsOrientation`: orientations of such a complex, given by the set
  of positively ordered tetrahedra.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- The vertices of a complex: the points `v` for which `{v}` is a face. -/
def vertices (K : PreAbstractSimplicialComplex V) : Set V :=
  {v | {v} ∈ K.faces}

/-- The link of a finite set `s` in a complex `K`: its faces are the faces `t` of `K` that do not
meet `s` and whose union with `s` is a face of `K`.  For a simplex `s` of `K` these are the
simplices of the star of `s` that are disjoint from `s`.

Convention: the source takes a simplex `s` of `K`; here `s` is any finite set: the link of a non-empty set that is no face of `K` has no faces, and the link of the empty set is `K`.

See more: barrett-westbury-pl-invariants p.16 -/
def link [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ Disjoint t s ∧ t ∪ s ∈ K.faces}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, fun u hut hu => ⟨hu, ht.2.1.mono_left hut, ?_⟩⟩
    exact (K.isRelLowerSet_faces ht.2.2).2 (Finset.union_subset_union_left hut)
      (hu.mono Finset.subset_union_left)

/-- A complex is a circle if its faces are the vertices `c i` and the edges `{c i, c (i + 1)}` of
a closed polygon with `n ≥ 3` distinct corners `c i`, the index `i` running through `ZMod n`. -/
def IsCircle [DecidableEq V] (L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (n : ℕ) (c : ZMod n → V), 3 ≤ n ∧ Function.Injective c ∧
    L.faces = {t | ∃ i : ZMod n, t = {c i} ∨ t = {c i, c (i + 1)}}

/-- A complex consists of two points if its faces are two distinct vertices and nothing else. -/
def IsTwoPoints (L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ a b : V, a ≠ b ∧ L.faces = {{a}, {b}}

/-- A singular 3-manifold: a finite complex whose faces have at most four vertices (dimension at
most three), in which each edge has a circle as its link and each triangle has a link made of
two points.  Nothing is asked of the links of the vertices: a vertex may lie on no edge, and two
singular manifolds may share one vertex.

Convention: the complex is finite, as all complexes of the source are (its Definition 1.1); as in its definition nothing is asked of vertex links, which are closed surfaces, possibly empty or disconnected; the source's remarks on the Euler number and on gluing tetrahedra suppose them connected.

See more: barrett-westbury-pl-invariants p.19 -/
def IsSingularManifold [DecidableEq V] (K : PreAbstractSimplicialComplex V) : Prop :=
  K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
    (∀ s ∈ K.faces, s.card = 2 → (K.link s).IsCircle) ∧
    (∀ s ∈ K.faces, s.card = 3 → (K.link s).IsTwoPoints)

/-- An orientation of a finite complex `K` of dimension at most three, given by the set `P` of
its positively ordered tetrahedra.  A member of `P` lists the four vertices of a tetrahedron of
`K`; of the orderings of one tetrahedron exactly those in one class under even permutations
belong to `P`; and two tetrahedra that share a triangle induce opposite orientations on it: if
two orderings differ only in their first entry, exactly one of them belongs to `P`.

On a singular manifold, where each triangle lies in exactly two tetrahedra, an oriented triangle
is then induced by exactly one of them, and with ordered vertices a tetrahedron is
`+(v₀v₁v₂v₃)` or `-(v₀v₁v₂v₃)` as its increasing order is positive or not.

Convention: a complex and its simplices are Mathlib's `PreAbstractSimplicialComplex` and its faces (Definition 1.1, less the empty simplex). Barrett and Westbury orient closed and singular manifolds; on these this is their notion. It is stated for every finite complex of dimension at most 3, so also for manifolds with boundary, where only interior triangles get both signs (Balsam and Kirillov, Lemma 3.2). A vertex order only fixes the names `±(0123)`.

See more: barrett-westbury-pl-invariants p.3
See more: barrett-westbury-pl-invariants p.19
See more: kirillov-balsam-turaev-viro-extended-tqft p.12 -/
def IsOrientation [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) : Prop :=
  (∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K.faces) ∧
    (∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      ∀ π : Equiv.Perm (Fin 4), v ∘ π ∈ P ↔ (v ∈ P ↔ Equiv.Perm.sign π = 1)) ∧
    (∀ v w : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      Function.Injective w → Finset.univ.image w ∈ K.faces →
      v 0 ≠ w 0 → (∀ i : Fin 4, i ≠ 0 → v i = w i) → (v ∈ P ↔ w ∉ P)) ∧
    K.faces.Finite ∧ ∀ s ∈ K.faces, s.card ≤ 4

end PreAbstractSimplicialComplex
