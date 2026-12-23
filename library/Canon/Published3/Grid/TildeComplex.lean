/-
The filtered grid complex with all variables set to zero.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex
import Canon.Published3.Grid.TildeDifferential

/-!
# The tilde complex of a grid diagram

Setting all the variables `U_1, …, U_n` of the grid complex `C⁻(G)` over the field with two
elements to zero gives the filtered complex `C̃(G)`.  It is the vector space on the grid states with
the differential that counts the empty rectangles without `O`, graded by the Maslov function and
filtered by the Alexander function.

## Main definitions

* `Published3.Grid.tildeComplex G`: the filtered complex `C̃(G)`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The filtered complex `C̃(G)` of a grid diagram `G`: the grid complex over the field with two
elements with all its variables set to zero.  Its generators are the grid states, each with its
Maslov grading and, as its filtration level, its total Alexander grading, the sum of the Alexander
functions of the components.

See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.48
Convention: the filtration is the one by the total Alexander grading, which for a knot is the Alexander filtration; this grading is an integer, so that rounding it down does not change it. -/
noncomputable def tildeComplex (G : Grid.Diagram n) : GridConcordance.FilteredComplex where
  Generator := Grid.State n
  finite_generator := inferInstance
  maslov := G.maslov
  level x := ⌊∑ c, G.alexander x c⌋
  d := tildeDifferential G
  d_comp_d := LinearMap.ext (GridConcordance.tildeDifferential_tildeDifferential G)
  maslov_of_mem_support x y hy := by
    have h := GridConcordance.tildeDifferential_mem_supported G
      (d := G.maslov x) (a := G.totalAlexander x)
      (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) ⟨rfl, le_rfl⟩)
    exact ((Finsupp.mem_supported _ _).1 h hy).1
  level_le_of_mem_support x y hy := by
    have h := GridConcordance.tildeDifferential_mem_supported G
      (d := G.maslov x) (a := G.totalAlexander x)
      (Finsupp.single_mem_supported (ZMod 2) (1 : ZMod 2) ⟨rfl, le_rfl⟩)
    exact ((Finsupp.mem_supported _ _).1 h hy).2

end Published3.Grid
