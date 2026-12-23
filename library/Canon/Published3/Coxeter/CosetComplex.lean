/-
The complexes of cosets of standard parabolic subgroups of Artin groups.
-/
import Canon.GroupTheory.Coxeter.Basic
import Canon.Published2.Coxeter.Development
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Coset.Basic

/-!
# Complexes of cosets

A set `T` of generators of an Artin group generates a standard parabolic subgroup `A_T`, and the
cosets of these subgroups are the cells of a complex.  The cosets of the maximal ones are the
vertices of the Artin complex.  Vertices span a simplex when their cosets have a common element, so
that two vertices are adjacent when their cosets meet.

## Main definitions

* `Published3.artinParabolicSubgroup M T`: the standard parabolic subgroup `A_T`.
* `Published3.ArtinCoset M`: the cosets of the standard parabolic subgroups, ordered by inclusion.
* `Published3.cosetGraph H`: the graph of the cosets of a family of subgroups.
* `Published3.artinComplexVertices M J C`: the vertices of the Artin complex of a coset of `A_J`.
* `Published3.artinComplexGraph M J C`: the graph of this complex.
-/

namespace Published3

section Graph

variable {G ι : Type*} [Group G]

/-- The **coset graph** of a family of subgroups `H i` of a group: the vertices are the left cosets
of the subgroups, each with its index, and two different vertices are adjacent when the cosets meet.
It is the development of the complete graph on the indices.

See more: standard textbooks
Convention: it is the graph of the coset geometry of the family, a cell complex with a simplex for each finite set of cosets with a common element; cosets are left cosets. -/
def cosetGraph (H : ι → Subgroup G) : SimpleGraph (Σ i, G ⧸ H i) :=
  Published2.Coxeter.development ⊤ H

end Graph

section Artin

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **standard parabolic subgroup** `A_T` of the Artin group of a Coxeter matrix: the subgroup
that the standard generators with index in `T` generate.  In a braid group, the Artin group of type
`A`, these are the subgroups that some of Artin's generators generate.

See more: paris-braid-groups-artin p.44 -/
def artinParabolicSubgroup (T : Set B) : Subgroup M.BraidGroup :=
  Subgroup.closure (M.braidGenerator '' T)

variable {M} in
/-- A larger set of generators generates a larger subgroup. -/
theorem artinParabolicSubgroup_mono {T T' : Set B} (h : T ⊆ T') :
    artinParabolicSubgroup M T ≤ artinParabolicSubgroup M T' :=
  Subgroup.closure_mono (Set.image_mono h)

/-- A **cell of the coset complex** of an Artin group: a set `T` of generators with a coset of the
standard parabolic subgroup `A_T`.

See more: standard textbooks
Convention: left cosets, for every set `T` of generators; the complex of Charney and Davis has those `T` that generate a finite Coxeter group. -/
structure ArtinCoset where
  /-- The set of generators. -/
  support : Set B
  /-- The coset. -/
  coset : M.BraidGroup ⧸ artinParabolicSubgroup M support

/-- The cosets are ordered by inclusion. -/
instance : PartialOrder (ArtinCoset M) where
  le C D := ∃ h : C.support ⊆ D.support,
    Subgroup.quotientMapOfLE (artinParabolicSubgroup_mono h) C.coset = D.coset
  le_refl C := ⟨subset_rfl, by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective C.coset
    rw [← hg, Subgroup.quotientMapOfLE_apply_mk]⟩
  le_trans C _ _ := fun ⟨h, hc⟩ ⟨h', hc'⟩ => ⟨h.trans h', by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective C.coset
    rw [← hc', ← hc, ← hg]
    simp only [Subgroup.quotientMapOfLE_apply_mk]⟩
  le_antisymm := by
    rintro ⟨T, c⟩ ⟨T', c'⟩ ⟨h, hc⟩ ⟨h', -⟩
    obtain rfl : T = T' := h.antisymm h'
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [Subgroup.quotientMapOfLE_apply_mk] at hc
    rw [hc]

/-- The **vertices of the Artin complex** of a coset `C` of the standard parabolic subgroup `A_J`:
the cosets of the subgroups `A_(J ∖ j)`, for `j` in `J`, that lie in `C`.

See more: standard textbooks -/
def artinComplexVertices (J : Set B) (C : M.BraidGroup ⧸ artinParabolicSubgroup M J) :
    Set (Σ j : J, M.BraidGroup ⧸ artinParabolicSubgroup M (J \ {j.1})) :=
  {v | Subgroup.quotientMapOfLE (artinParabolicSubgroup_mono Set.sdiff_subset) v.2 = C}

/-- The graph of the **Artin complex** of a coset `C` of the standard parabolic subgroup `A_J`: the
vertices are the cosets of the subgroups `A_(J ∖ j)`, for `j` in `J`, that lie in `C`, and two of
them are adjacent when they meet.  For `C = A_J` this is the graph of the Artin complex of `A_J`,
and left multiplication carries it to those of the other cosets.

See more: standard textbooks
Convention: the Artin complex of the whole Artin group is that for the set `J` of all generators; of the complex only the graph is given. -/
def artinComplexGraph (J : Set B) (C : M.BraidGroup ⧸ artinParabolicSubgroup M J) :
    SimpleGraph (artinComplexVertices M J C) :=
  (cosetGraph fun j : J => artinParabolicSubgroup M (J \ {j.1})).induce (artinComplexVertices M J C)

end Artin

end Published3
