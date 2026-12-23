import Canon.Skein.Torus.Presentation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace TorusPresentation.NoncentralBoundaryInvariants

open FourHoledSphere

/-- Four matrix units of `M₂(ℤ)` in the places `a₁, a₂, a₃, a₄`: `E₁₂, E₂₁, E₁₁, E₂₂`. They are
matrices, not skein classes; `E₁₂`, `E₂₁` do not commute (`not_commute_matrixUnits`).
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
def matrixUnits : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0], !![0, 0; 0, 1]]

/-- The invariants at `matrixUnits`: `p₁ = E₁₁`, `p₂ = E₁₂ + E₂₁`, `p₃ = 0`.
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem boundaryP_matrixUnits :
    boundaryP matrixUnits = ![!![1, 0; 0, 0], !![0, 1; 1, 0], !![0, 0; 0, 0]] := by
  funext j
  fin_cases j <;> simp [boundaryP, matrixUnits]
  all_goals simp only [← Matrix.zero_empty, Matrix.cons_zero_zero]

/-- The invariant at `matrixUnits`: `q = 1` (the product `a₁a₂a₃a₄ = E₁₁E₁₁E₂₂` is `0`).
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem boundaryQ_matrixUnits : boundaryQ matrixUnits = 1 := by
  simp [boundaryQ, matrixUnits, sq, Matrix.one_fin_two]

/-- The source's assumption fails at `matrixUnits`: `a₁ a₂ ≠ a₂ a₁` (`E₁₁ ≠ E₂₂`).
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem not_commute_matrixUnits : ¬ Commute (matrixUnits 0) (matrixUnits 1) := by
  intro h
  have h00 := congrFun (congrFun h.eq 0) 0
  simp [matrixUnits] at h00

/-- The source's assumption fails at `matrixUnits`: `a₁` is not central in `M₂(ℤ)`.
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem matrixUnits_zero_not_mem_center :
    matrixUnits 0 ∉ Set.center (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  exact not_commute_matrixUnits ((Semigroup.mem_center_iff.1 h (matrixUnits 1)).symm)

/-- At `matrixUnits` the order of the factors counts: `p₁ = a₁a₂ + a₃a₄` is not
`a₂a₁ + a₄a₃` (`E₁₁ ≠ E₂₂`), a difference that central `aᵢ` cannot show.
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem boundaryP_matrixUnits_ne_reversed :
    boundaryP matrixUnits 0 ≠
      matrixUnits 1 * matrixUnits 0 + matrixUnits 3 * matrixUnits 2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [boundaryP, matrixUnits] at h00

/-- The printed case back: when `a₁, …, a₄` commute with one another (as central elements do),
the order of the factors is immaterial: `p₁ = a₂a₁ + a₄a₃` and
`q = a₄a₃a₂a₁ + a₁² + a₂² + a₃² + a₄²`.
See more: bullock-przytycki-multiplicative, §3, unnumbered, prose, pdf p. 4.
Catalogue: qt-def-boundary-invariants-p1-p2-p3-and-q-for-the-four-holed-sphere. -/
theorem boundaryInvariants_reversed_of_commute {B : Type*} [Ring B] (a : Fin 4 → B)
    (h : ∀ i j, Commute (a i) (a j)) :
    boundaryP a 0 = a 1 * a 0 + a 3 * a 2 ∧
      boundaryQ a = a 3 * a 2 * a 1 * a 0 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp only [boundaryP, Matrix.cons_val_zero]
    rw [(h 0 1).eq, (h 2 3).eq]
  · have h3 : Commute (a 0 * a 1 * a 2) (a 3) := ((h 0 3).mul_left (h 1 3)).mul_left (h 2 3)
    have h2 : Commute (a 0 * a 1) (a 2) := (h 0 2).mul_left (h 1 2)
    simp only [boundaryQ]
    rw [h3.eq, h2.eq, (h 0 1).eq]
    simp only [mul_assoc]

end TorusPresentation.NoncentralBoundaryInvariants
