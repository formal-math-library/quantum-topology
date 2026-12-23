/-
The two regular ideal tetrahedra of the figure-eight knot complement.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The ideal tetrahedra of the figure-eight knot

The complement of the figure-eight knot is glued from two regular ideal tetrahedra.  Placed side by
side in the upper half-space model of hyperbolic 3-space, they form a fundamental region of the
group of the knot, and isometries carry the faces of the first one to the faces of the second.

## Main definitions

* `Published2.FigureEightTetrahedra.vertex`: the ideal vertices of the two tetrahedra.
* `Published2.FigureEightTetrahedra.facePairing`: the isometries that pair their faces.
-/

noncomputable section

open Complex
open scoped MatrixGroups OnePoint

namespace Published2.FigureEightTetrahedra

/-- The number `ω = 1/2 + i √3/2`, a primitive sixth root of unity. -/
def omega : ℂ := 1 / 2 + √3 / 2 * I

private theorem omega_sq : omega ^ 2 = omega - 1 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [omega]
  linear_combination (1 / 4 * I ^ 2) * h + 3 / 4 * I_sq

/-- The **ideal vertices** of the two regular ideal tetrahedra that form a fundamental region of the
figure-eight knot complement in the upper half-space: `0`, `1`, `ω`, `∞` for the first tetrahedron
and `1`, `ω`, `ω + 1`, `∞` for the second, where `ω = 1/2 + i √3/2`.

See more: purcell-hyperbolic-knot-theory p.96 -/
def vertex : Fin 2 → Fin 4 → OnePoint ℂ :=
  ![![(0 : ℂ), (1 : ℂ), omega, ∞], ![(1 : ℂ), omega, (omega + 1 : ℂ), ∞]]

/-- The **face pairings** of the two tetrahedra, matrices of determinant one whose Möbius
transformations carry the faces of the first tetrahedron to those of the second.  The face `A`
opposite to the vertex `0` is common to both tetrahedra and is paired by the identity.  The faces
`B`, `C` and `D` opposite to `1`, `ω` and `∞` are paired by `T_B = ω (1 1; 1 -ω²)`,
`T_C = (1 ω; 0 1)` and `T_D = (2 -1; 1 0)`, which generate the holonomy group of the knot
complement.

See more: purcell-hyperbolic-knot-theory p.96
Convention: the index of a face is that of the opposite vertex; the matrices stand for their classes up to sign, and the factor `i/√ω` of the source is `ω`. -/
def facePairing : Fin 4 → SL(2, ℂ) :=
  ![1, ⟨!![omega, omega; omega, -omega ^ 3], by
      rw [Matrix.det_fin_two_of]
      linear_combination (-omega ^ 2 - omega - 1) * omega_sq⟩,
    ⟨!![1, omega; 0, 1], by simp⟩, ⟨!![2, -1; 1, 0], by simp⟩]

end Published2.FigureEightTetrahedra
