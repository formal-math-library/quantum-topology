/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Logic.Relation

/-!
# Stellar subdivision and piecewise-linear invariants of oriented singular 3-manifolds

Stellar subdivision of a complex on a simplex, its effect on an orientation, and the equivalence
relation that stellar subdivisions and simplicial isomorphisms generate on finite oriented
complexes.  By Alexander's theorem (Barrett–Westbury, Theorem 4.5) two finite complexes are
piecewise-linearly homeomorphic exactly when they are joined by such a chain; with the
orientation carried along every move, the relation is orientation-preserving piecewise-linear
homeomorphism in the form in which the state-sum literature uses it.  A quantity of oriented
complexes that takes the same value on any two oriented singular 3-manifolds so related is a
piecewise-linear invariant of oriented singular 3-manifolds.
-/

universe u

namespace PreAbstractSimplicialComplex

variable {V W : Type*}

/-- Stellar subdivision of the complex `K` on the simplex `s`, with new vertex `a`: the faces
containing `s` are removed, and the cone with apex `a` over the boundary of the star of `s` is
put in their place.  The new faces are the sets `t` containing `a` for which the rest of `t`
does not contain `s` and spans, together with `s`, a face of `K`.

Convention: the source subdivides on a simplex `s` of `K` with a new vertex `a`; the same formula is used for all `s` and `a`: for a nonempty `s` that is not a face the result is `K`, for empty `s` it has no faces, and for `a` already a vertex of `K` it need not be a subdivision of `K`.

See more: barrett-westbury-pl-invariants p.17 -/
def stellarSubdivisionB [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) : PreAbstractSimplicialComplex V where
  faces := {t | t ∈ K.faces ∧ ¬ s ⊆ t} ∪
    {t | a ∈ t ∧ ¬ s ⊆ t.erase a ∧ t.erase a ∪ s ∈ K.faces}
  isRelLowerSet_faces := by
    rintro t (⟨ht, hst⟩ | ⟨hat, hst, ht⟩)
    · refine ⟨(K.isRelLowerSet_faces ht).1, fun u hut hu =>
        Set.mem_union_left _ ⟨?_, fun h => hst (h.trans hut)⟩⟩
      exact (K.isRelLowerSet_faces ht).2 hut hu
    · refine ⟨⟨a, hat⟩, fun u hut hu => ?_⟩
      have hs : s.Nonempty := by
        rcases s.eq_empty_or_nonempty with rfl | h
        · exact absurd (Finset.empty_subset _) hst
        · exact h
      by_cases hau : a ∈ u
      · refine Set.mem_union_right _
          ⟨hau, fun h => hst (h.trans (Finset.erase_subset_erase a hut)), ?_⟩
        exact (K.isRelLowerSet_faces ht).2
          (Finset.union_subset_union_left (Finset.erase_subset_erase a hut))
          (hs.mono Finset.subset_union_right)
      · have hu' : u ⊆ t.erase a := fun x hx =>
          Finset.mem_erase.2 ⟨fun h => hau (h ▸ hx), hut hx⟩
        refine Set.mem_union_left _ ⟨?_, fun h => hst (h.trans hu')⟩
        exact (K.isRelLowerSet_faces ht).2 (hu'.trans Finset.subset_union_left) hu

/-- The orientation that a set `P` of positively ordered tetrahedra induces on the stellar
subdivision on `s` with new vertex `a`: orderings of tetrahedra not containing `s` are kept, and
in an ordering of a tetrahedron containing `s` one entry that lies in `s` is replaced by `a`. -/
def stellarOrientation [DecidableEq V] (P : Set (Fin 4 → V)) (s : Finset V) (a : V) :
    Set (Fin 4 → V) :=
  {w | (w ∈ P ∧ ¬ s ⊆ Finset.univ.image w) ∨
    ∃ v ∈ P, ∃ i : Fin 4, s ⊆ Finset.univ.image v ∧ v i ∈ s ∧ w = Function.update v i a}

/-- One stellar move between oriented complexes on one vertex type: `X` is a complex with an
orientation, and `Y` is a stellar subdivision of `X` on a simplex, with a new vertex and the
induced orientation, or `Y` is `X` with its vertices renamed by a map that is injective on
them. -/
def IsStellarMoveB [DecidableEq V]
    (X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V)) : Prop :=
  X.1.IsOrientation X.2 ∧
    ((∃ s ∈ X.1.faces, ∃ a : V, a ∉ X.1.vertices ∧
        Y = (X.1.stellarSubdivisionB s a, stellarOrientation X.2 s a)) ∨
      ∃ f : V → V, Set.InjOn f X.1.vertices ∧ Y = (X.1.map f, (fun v => f ∘ v) '' X.2))

/-- Orientation-preserving piecewise-linear homeomorphism of two oriented complexes, `K` with
the orientation `P` and `L` with the orientation `Q` (sets of positively ordered tetrahedra), in
its combinatorial form: `P` is an orientation of `K`, `Q` is an orientation of `L` and, after the
vertices of both are renamed by natural numbers, the two oriented complexes are joined by a
finite chain of stellar subdivisions, inverses of stellar subdivisions and renamings of
vertices, each carrying the orientation along.  Only complexes with countably many vertices can
be renamed in this way, so no others are related. -/
def IsPLInvariant.OrientedPLHomeomorphic [DecidableEq V] [DecidableEq W]
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)) : Prop :=
  K.IsOrientation P ∧ L.IsOrientation Q ∧
    ∃ (f : V → ℕ) (g : W → ℕ), Set.InjOn f K.vertices ∧ Set.InjOn g L.vertices ∧
      Relation.EqvGen IsStellarMoveB
        (K.map f, (fun v => f ∘ v) '' P) (L.map g, (fun w => g ∘ w) '' Q)

/-- A piecewise-linear invariant of oriented singular 3-manifolds, with values in `α`: a quantity
`F` of a complex on a linearly ordered set of vertices and of a set of positively ordered
tetrahedra that takes the same value on any two oriented singular 3-manifolds related by an
orientation-preserving piecewise-linear homeomorphism, whatever their vertices and the orders
of these.  Nothing is asked of the values of `F` elsewhere. This is the same as invariance under
orientation-preserving piecewise-linear homeomorphisms of the realisations
(`FurtherNotions.OrientedPL.isPLInvariant_iff`).

Convention: piecewise-linear homeomorphism is taken in Alexander's combinatorial form, the source's Theorem 4.5 for finite complexes, as singular manifolds are: a finite chain of stellar moves and vertex renamings carrying the orientation; the linear order of the vertices is the source's simplicial structure.

See more: barrett-westbury-pl-invariants p.19 ; barrett-westbury-pl-invariants p.20 -/
def IsPLInvariant {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α) :
    Prop :=
  ∀ (V W : Type u) [LinearOrder V] [LinearOrder W] (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)),
    K.IsSingularManifold → L.IsSingularManifold → IsPLInvariant.OrientedPLHomeomorphic K P L Q →
      F V K P = F W L Q

end PreAbstractSimplicialComplex
