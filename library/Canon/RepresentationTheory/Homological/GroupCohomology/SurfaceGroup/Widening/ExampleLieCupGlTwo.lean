import Canon.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace SurfaceGroupLieCupExample

/-- Worked example outside Goldman's hypotheses (the first argument is not a 1-cocycle): in
`𝔤𝔩₂(ℚ)` with the trivial action of `Multiplicative ℤ`, the constant map with value `E₁₂` is not
a 1-cocycle (a 1-cocycle vanishes at `1`), and `groupCohomology.lieCup` of the constant 1-cochains
`E₁₂` and `E₂₁` is the constant 2-cochain with value `⁅E₁₂, E₂₁⁆ = diag(1, -1)`.
Catalogue: qt-con-cup-product-with-lie-bracket-coefficients. -/
theorem lieCup_const_gl_two (x y : Multiplicative ℤ) :
    (letI : LieRing (Matrix (Fin 2) (Fin 2) ℚ) := LieRing.ofAssociativeRing;
    (fun _ : Multiplicative ℤ => !![(0 : ℚ), 1; 0, 0]) ∉ groupCohomology.cocycles₁
      (Rep.of (Representation.trivial ℚ (Multiplicative ℤ) (Matrix (Fin 2) (Fin 2) ℚ))) ∧
    groupCohomology.lieCup (p := 1) (q := 1)
        (Representation.trivial ℚ (Multiplicative ℤ) (Matrix (Fin 2) (Fin 2) ℚ))
        (fun _ => !![(0 : ℚ), 1; 0, 0]) (fun _ => !![(0 : ℚ), 0; 1, 0]) ![x, y] =
      !![(1 : ℚ), 0; 0, -1]) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (groupCohomology.mem_cocycles₁_iff _).1 h 1 1
    have h2 : !![(0 : ℚ), 1; 0, 0] = !![(0 : ℚ), 1; 0, 0] + !![(0 : ℚ), 1; 0, 0] := h1
    have h3 := congrFun (congrFun h2 0) 1
    norm_num at h3
  · simp only [groupCohomology.lieCup, Representation.trivial_apply,
      LieRing.of_associative_ring_bracket, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end SurfaceGroupLieCupExample
