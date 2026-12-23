/-
CW complexes that are simplicial complexes.
-/
import Canon.Lemmas.Links2.SimplicialCW.CharMap

/-!
# CW complexes that are simplicial complexes

Some CW complexes are simplicial complexes: their open cells are the open simplices of a
triangulation. Each closed cell is then a closed simplex. The characteristic map of the simplex is
a homeomorphism onto it, whose inverse gives barycentric coordinates on the cell.

## Main definitions

* `Published2.SimplicialCW.Triangulates K`: the cells of a CW complex are the simplices of the
  simplicial complex `K`.
* `Published2.SimplicialCW.Triangulates.singularSimplex`: the singular simplex that a cell gives.
* `Published2.SimplicialCW.Triangulates.closedCellHomeomorph`: the barycentric coordinates of a
  closed cell.
-/

universe u

open Set Topology RelCWComplex

namespace Published2.SimplicialCW

variable {X : Type u} [TopologicalSpace X] [CWSpace X] {K : DeltaComplexStructure X}

/-- A Δ-complex structure `K` on a CW complex `X` *triangulates* it if `K` is a simplicial complex
and every open `n`-cell of `X` is the interior of an `n`-simplex of `K`.

See more: standard; entries p.1324 -/
structure Triangulates (K : DeltaComplexStructure X) : Prop where
  isSimplicial : K.IsSimplicial
  exists_simplex (n : ℕ) (e : cell (univ : Set X) n) :
    ∃ α : K.simplex n, K.charMap n α '' {t | ∀ i, 0 < t i} = openCell n e

namespace Triangulates

variable (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n)

/-- The singular simplex of an `n`-cell of a triangulated CW complex: the characteristic map
`Δⁿ → X` of the simplex whose interior is the cell.

See more: standard textbooks -/
noncomputable def singularSimplex : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  K.charMap n (h.exists_simplex n e).choose

private theorem range_charMap {α : K.simplex n}
    (hα : K.charMap n α '' {t | ∀ i, 0 < t i} = openCell n e) :
    range (K.charMap n α) = closedCell n e := by
  rw [← closure_openCell_eq_closedCell, ← hα, closure_image]

/-- The homeomorphism from a closed `n`-cell of a triangulated CW complex onto the standard
`n`-simplex that sends a point to its barycentric coordinates: the inverse of the characteristic
map.

See more: standard textbooks -/
noncomputable def closedCellHomeomorph :
    (closedCell n e : Set X) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (((K.charMap n _).continuous.isClosedEmbedding
    (injective_charMap K h.isSimplicial.1 _)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_charMap e (h.exists_simplex n e).choose_spec))).symm

end Triangulates

end Published2.SimplicialCW
