/-
The standard orientation of the space `ℝ × ℝ × ℝ` in which ribbon diagrams are drawn.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The standard orientation of space

Ribbon diagrams are drawn in the space `ℝ × ℝ × ℝ`.  Its standard orientation is the one for
which the vectors `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` form a positive basis.

## Main definitions

* `RibbonGraphB.spaceOrientation`: the standard orientation of `ℝ × ℝ × ℝ`.
-/

open Module

noncomputable section

namespace RibbonGraphB

/-- The space `ℝ × ℝ × ℝ` has dimension three. -/
theorem finrank_space : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
  simp [Module.finrank_prod]

/-- The coordinates of a point of `ℝ × ℝ × ℝ`, as a linear equivalence with `Fin 3 → ℝ`. -/
def spaceCoord : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv f := by ext i; fin_cases i <;> simp

/-- The standard orientation of `ℝ × ℝ × ℝ`: the one of the ordered basis `(1, 0, 0)`,
`(0, 1, 0)`, `(0, 0, 1)`, for which three vectors form a positive basis exactly when their
determinant `RibbonGraphB.det3` is positive. -/
def spaceOrientation : Orientation ℝ (ℝ × ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ × ℝ))) :=
  ((Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)).orientation

end RibbonGraphB
