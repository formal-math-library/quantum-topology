import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Subcomplexes and their underlying spaces

The simplices of a geometric simplicial complex that lie in a given set form a subcomplex. If the
complex subdivides another one and the set is the underlying space of a subcomplex of that one, this
is the subdivision of that subcomplex which the subdivision of the whole complex induces.

## Main definitions

* `Published2.Subcomplex.simplicesIn K X`: the subcomplex of the simplices of `K` that lie in `X`.
* `Published2.Subcomplex.IsSubcomplexSpace K X`: the set `X` is the underlying space of a subcomplex
  of `K`.
-/

namespace Published2.Subcomplex

open Geometry

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The **subcomplex of `K` in `X`**: its faces are the faces of `K` whose closed simplices, the
convex hulls of their vertices, are contained in the set `X`.

See more: standard textbooks -/
def simplicesIn (K : SimplicialComplex 𝕜 E) (X : Set E) : SimplicialComplex 𝕜 E where
  faces := {s ∈ K.faces | convexHull 𝕜 (s : Set E) ⊆ X}
  isRelLowerSet_faces _ hs := ⟨SimplicialComplex.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨K.down_closed hs.1 hts ht, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- The set `X` is the **underlying space of a subcomplex** of `K`: the union of the closed
simplices of a complex all of whose faces are faces of `K`.

See more: standard textbooks -/
def IsSubcomplexSpace (K : SimplicialComplex 𝕜 E) (X : Set E) : Prop :=
  ∃ L ≤ K, L.space = X

end Published2.Subcomplex
