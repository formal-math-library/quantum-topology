/-
Tests for the filtered grid complex with all variables set to zero.
-/
import Canon.Lemmas.GridConcordance.Mirror.TildeModel
import Canon.Published3.Grid.TildeComplex
import Canon.Published3.Grid.TildeDifferential.Sanity

/-!
# Tests for `tildeComplex`

The generators and a value of the differential for diagrams of the unknot, the filtration levels,
and the relation to the hat complex of a knot.
-/

namespace Published3.Grid

open Equiv

variable {n : ℕ}

/-- The two generators of the tilde complex of the diagram of the unknot of grid number two with the
`O`s on the diagonal: the state at the lower left corners of the `O`s has Maslov grading and level
`-1`, the other one has Maslov grading and level `0`. -/
theorem maslov_level_tildeComplex_unknot_two :
    ((tildeComplex (n := 2) ⟨1, swap 0 1, by decide⟩).maslov (1 : Perm (Fin 2)) = -1 ∧
      (tildeComplex (n := 2) ⟨1, swap 0 1, by decide⟩).level (1 : Perm (Fin 2)) = -1) ∧
    (tildeComplex (n := 2) ⟨1, swap 0 1, by decide⟩).maslov (swap 0 1 : Perm (Fin 2)) = 0 ∧
      (tildeComplex (n := 2) ⟨1, swap 0 1, by decide⟩).level (swap 0 1 : Perm (Fin 2)) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [tildeComplex] <;> decide +kernel

/-- On the diagram of the unknot with the `O`s on the diagonal and the `X` of each column `i` in the
row `i + 1`, of grid number three, the differential sends the state `i ↦ i + 1` to the sum of the
three states `(0 1)`, `(1 2)`, `(0 2)`. -/
theorem tildeComplex_d_unknot_three :
    (tildeComplex ⟨1, finRotate 3, by decide⟩).d (Finsupp.single (finRotate 3) 1) =
      Finsupp.single (swap 0 1) 1 + Finsupp.single (swap 1 2) 1 + Finsupp.single (swap 0 2) 1 :=
  tildeDifferential_unknot_three

/-- The total Alexander grading of a grid state is an integer, so the filtration level is equal to
the sum of the Alexander functions. -/
theorem cast_level_tildeComplex (G : Grid.Diagram n) (x : Grid.State n) :
    ((tildeComplex G).level x : ℚ) = ∑ c, G.alexander x c :=
  G.totalAlexander_cast x

/-- For a diagram of a knot with `m + 1` columns, the tilde complex is filtered chain homotopy
equivalent to the hat complex `C⁻(G) / U_i` tensored with the `m`-th power of the two-dimensional
space with generators in the Maslov gradings and levels `(0, 0)` and `(-1, -1)`. -/
theorem tildeComplex_equivalent {m : ℕ} {G : Grid.Diagram (m + 1)}
    (hG : ∀ i j, G.comp i = G.comp j) {i : Fin (m + 1)} {C : GridConcordance.FilteredComplex}
    (hC : GridConcordance.FilteredHomotopyEquivalent (GridConcordance.hatGrading G i)
      (GridConcordance.hatFiltration G i) (GridConcordance.hatDifferential G i)
      C.grading C.filtration C.d) :
    (tildeComplex G).Equivalent (C.tensor (GridConcordance.wPower m)) :=
  GridConcordance.tildeComplex_equivalent_tensor_wPower hG hC

end Published3.Grid
