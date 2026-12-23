/-
The join of two abstract simplicial complexes.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The join of two simplicial complexes

A complex is Mathlib's `PreAbstractSimplicialComplex V`: a set of nonempty finite sets of vertices,
the simplices, that contains the nonempty subsets of its members.  A simplex of the join is spanned
by a simplex of the first complex and one of the second, one of which may be missing.

## Main definition

* `Published3.join`: the join `K * L`.
-/

namespace Published3

variable {V : Type*}

/-- The join `K * L` of two complexes without common vertices: its simplices are those of `K`, those
of `L` and the unions of a simplex of `K` and a simplex of `L`.

Convention: the same formula is used if `K` and `L` have common vertices; the empty simplex is left out, as in Mathlib, so the join with the complex without simplices is `K` itself.

See more: standard textbooks -/
def join [DecidableEq V] (K L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := K.faces ∪ L.faces ∪ {s | ∃ t ∈ K.faces, ∃ u ∈ L.faces, s = t ∪ u}
  isRelLowerSet_faces := by
    rintro s ((hs | hs) | ⟨t, ht, u, hu, rfl⟩)
    · exact ⟨(K.isRelLowerSet_faces hs).1, fun r hr hn =>
        Or.inl (Or.inl ((K.isRelLowerSet_faces hs).2 hr hn))⟩
    · exact ⟨(L.isRelLowerSet_faces hs).1, fun r hr hn =>
        Or.inl (Or.inr ((L.isRelLowerSet_faces hs).2 hr hn))⟩
    · refine ⟨(K.isRelLowerSet_faces ht).1.mono Finset.subset_union_left, fun r hr hn => ?_⟩
      have hr' : r = r ∩ t ∪ r ∩ u := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hr]
      rcases (r ∩ t).eq_empty_or_nonempty with h1 | h1
      · rw [h1, Finset.empty_union] at hr'
        exact Or.inl (Or.inr ((L.isRelLowerSet_faces hu).2
          (Finset.inter_eq_left.1 hr'.symm) hn))
      rcases (r ∩ u).eq_empty_or_nonempty with h2 | h2
      · rw [h2, Finset.union_empty] at hr'
        exact Or.inl (Or.inl ((K.isRelLowerSet_faces ht).2
          (Finset.inter_eq_left.1 hr'.symm) hn))
      exact Or.inr ⟨_, (K.isRelLowerSet_faces ht).2 Finset.inter_subset_right h1, _,
        (L.isRelLowerSet_faces hu).2 Finset.inter_subset_right h2, hr'⟩

end Published3
