/-
The derived subdivision of the cell decomposition by affine functions.
-/
import Canon.Lemmas.Links2.Arrangement.Chain
import Canon.Published2.Arrangement.Cells
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# The derived subdivision of an arrangement

A cell complex is cut into simplices by choosing a point in the interior of each cell: the simplices
are spanned by the chosen points of the cells of a chain, in which each cell is a face of the next.
This is done here for the cells into which affine functions cut a real vector space.

## Main definitions

* `Published2.Arrangement.derivedSubdivision f U c hc`: the simplicial complex of the chains of
  cells in `U`.
-/

namespace Published2.Arrangement

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *derived subdivision* of a union `U` of cells of the decomposition by the functions `f i`,
for a choice `c` of a point in the interior of each of these cells.  Its simplices are spanned by
the chosen points of the chains of cells in `U`.  If `U` is a bounded union of closed cells of
finitely many functions, then the simplices cover `U`.

See more: standard textbooks -/
def derivedSubdivision (f : ι → E →ᵃ[ℝ] ℝ) (U : Set E) (c : (ι → SignType) → E)
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ IsCellChain f U c s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hn =>
    ⟨hn, fun p hp => hs.2.1 p (ht hp), hs.2.2.mono (Finset.coe_subset.2 ht)⟩⟩
  indep := fun {s} hs => affineIndependent_of_isChain (f := f) (by
    rintro p hp q hq h
    obtain ⟨x, hx, rfl⟩ := hs.2.1 p hp
    obtain ⟨y, hy, rfl⟩ := hs.2.1 q hq
    rw [← hc x hx, h, hc y hy]) hs.2.2
  inter_subset_convexHull := fun {s t} hs ht => by
    classical
    refine convexHull_inter_subset_of_isChain (f := f) (fun p hp q hq h => ?_) hs.2.2 ht.2.2
    have key : ∀ r ∈ s ∪ t, ∃ x ∈ U, c (signVector f x) = r := fun r hr =>
      (Finset.mem_union.1 hr).elim (hs.2.1 r) (ht.2.1 r)
    obtain ⟨x, hx, rfl⟩ := key p hp
    obtain ⟨y, hy, rfl⟩ := key q hq
    rw [← hc x hx, h, hc y hy]

end Published2.Arrangement
