/-
Tests for the symmetries of grid diagrams.
-/
import Canon.Published3.Grid.Symmetry
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `transpose`, `exchange` and `reflect`

The three operations on a `5 × 5` diagram of the trefoil, the decorations of the squares, the
links that the new diagrams present, and the changes of the gradings that the source states.
-/

namespace Published3.Grid

open Equiv
open scoped Manifold ContDiff

variable {n l : ℕ}

/-! ### The transpose -/

/-- In the diagram of the trefoil with the `O` of each column `i` in the row `i + 1` and its `X` in
the row `i + 3`, the `O`s of the rows `0, …, 4` lie in the columns `4, 0, 1, 2, 3`, and the `X`s in
the columns `2, 3, 4, 0, 1`: these are the rows of the decorations of the transpose. -/
theorem transpose_trefoil :
    (fun j => (transpose ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).O j) = ![4, 0, 1, 2, 3] ∧
      (fun j => (transpose ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).X j) = ![2, 3, 4, 0, 1] := by
  decide

/-- The square in column `j` and row `i` of the transpose carries an `O` exactly when the square in
column `i` and row `j` does. -/
theorem transpose_O_eq_iff (G : Grid.Diagram n) (i j : Fin n) :
    (transpose G).O j = i ↔ G.O i = j :=
  G.O.symm_apply_eq.trans eq_comm

/-- The square in column `j` and row `i` of the transpose carries an `X` exactly when the square in
column `i` and row `j` does. -/
theorem transpose_X_eq_iff (G : Grid.Diagram n) (i j : Fin n) :
    (transpose G).X j = i ↔ G.X i = j :=
  G.X.symm_apply_eq.trans eq_comm

/-- Flipping twice changes nothing. -/
theorem transpose_transpose (G : Grid.Diagram n) : transpose (transpose G) = G := rfl

/-- Exchanging the coordinates of the points of a grid state preserves the Maslov function. -/
theorem maslov_transpose (G : Grid.Diagram n) (x : Perm (Fin n)) :
    (transpose G).maslov x⁻¹ = G.maslov x :=
  Grid.Diagram.maslov_inv G (transpose G) rfl x

/-- Exchanging the coordinates of the points of a grid state preserves the Alexander functions of
the components: the component through the `O` in column `i` and row `j` of `G` corresponds to the
one through the `O` in column `j` and row `i` of the transpose. -/
theorem alexander_transpose (G : Grid.Diagram n) (x : Perm (Fin n)) (i : Fin n) :
    (transpose G).alexander x⁻¹ ((transpose G).comp (G.O i)) = G.alexander x (G.comp i) :=
  Grid.Diagram.alexander_inv G (transpose G) rfl rfl x i

/-- The transpose is a diagram of the link with the orientation of each component reversed. -/
theorem presents_transpose {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (transpose G).Presents K.reverse :=
  GridConcordance.presents_transpose h

/-! ### The exchange of the decorations -/

/-- After the exchange the `O`s of that diagram of the trefoil lie in the rows `3, 4, 0, 1, 2` of
the columns `0, …, 4`, and the `X`s in the rows `1, 2, 3, 4, 0`. -/
theorem exchange_trefoil :
    (fun i => (exchange ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).O i) = ![3, 4, 0, 1, 2] ∧
      (fun i => (exchange ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).X i) = ![1, 2, 3, 4, 0] := by
  decide

/-- Exchanging the decorations twice changes nothing. -/
theorem exchange_exchange (G : Grid.Diagram n) : exchange (exchange G) = G := rfl

/-- Exchanging the decorations gives a diagram of the link with the orientation of each component
reversed. -/
theorem presents_exchange {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (exchange G).Presents K.reverse :=
  GridConcordance.presents_swapMarks h

/-- The half turn of the picture of `G` about its diagonal, `exchange (transpose G)`, gives a
diagram of the same oriented link. -/
theorem presents_exchange_transpose {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (exchange (transpose G)).Presents K := by
  obtain ⟨m, hm⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 h
  exact hm.halfTurn.presents

/-- The change of the Alexander function of a component `c` under the exchange of the decorations:
the symmetrised function `A_c + (n_c - 1) / 2` changes its sign. -/
theorem alexander_exchange (G : Grid.Diagram n) (x : Perm (Fin n)) (i : Fin n) :
    (exchange G).alexander x ((exchange G).comp i) + ((G.numO (G.comp i) : ℚ) - 1) / 2 =
      -(G.alexander x (G.comp i) + ((G.numO (G.comp i) : ℚ) - 1) / 2) := by
  rw [Grid.Diagram.alexander_of_exchange G (exchange G) rfl rfl x i]
  ring

/-- The change of the Maslov function under the exchange of the decorations: it drops by twice the
sum of the symmetrised Alexander functions, which is `2 ∑ A_c + (n - ℓ)` for `ℓ` components. -/
theorem maslov_exchange (G : Grid.Diagram n) (x : Perm (Fin n)) :
    ((G.maslov x - (exchange G).maslov x : ℤ) : ℚ) =
      2 * ∑ c, G.alexander x c + ((n : ℚ) - Fintype.card G.Component) :=
  Grid.Diagram.maslov_sub_maslov_of_exchange G (exchange G) rfl x

/-! ### The reflection -/

/-- In the reflected diagram of the trefoil the `O`s lie in the rows `0, 4, 3, 2, 1` of the columns
`0, …, 4`, and the `X`s in the rows `2, 1, 0, 4, 3`. -/
theorem reflect_trefoil :
    (fun i => (reflect ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).O i) = ![0, 4, 3, 2, 1] ∧
      (fun i => (reflect ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩).X i) = ![2, 1, 0, 4, 3] := by
  decide

/-- Reflecting twice changes nothing. -/
theorem reflect_reflect (G : Grid.Diagram n) : reflect (reflect G) = G := by
  cases G
  simp only [reflect, Grid.Diagram.mk.injEq]
  constructor <;> ext i <;> simp

/-- The reflected diagram is a diagram of the mirror image of the link. -/
theorem presents_reflect {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (reflect G).Presents K.sphereMirror :=
  GridConcordance.presents_reflectCols h

end Published3.Grid
