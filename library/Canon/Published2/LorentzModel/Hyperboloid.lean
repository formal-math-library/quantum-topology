import Canon.Hyperbolic.PoincareExtension
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Hyperbolic 3-space in Minkowski space

A point of the upper half-space model of hyperbolic 3-space is sent to a point of the upper sheet
of the hyperboloid `x₀² - x₁² - x₂² - x₃² = 1` of the Minkowski space `ℝ^{1,3}`. This space is also
the space of Hermitian matrices of size two, on which the complex matrices act.

## Main definitions

* `Published2.LorentzModel.hyperboloidPoint p`: the point of the hyperboloid of a point `p`.
* `Published2.LorentzModel.hermitianMatrix`: Minkowski space as a space of Hermitian matrices.
* `Published2.LorentzModel.hermitianAction g`: the map `H ↦ g H gᴴ` on Hermitian matrices.
-/

noncomputable section

open ComplexConjugate Matrix

namespace Published2.LorentzModel

/-- The passage from the upper half-space model of hyperbolic 3-space to the **hyperboloid model**:
the point `(z, t)` is sent to the vector
`((|z|² + t² + 1) / 2t, Re z / t, Im z / t, (|z|² + t² - 1) / 2t)` of Minkowski space, which lies on
the sheet `x₀ > 0` of the hyperboloid `x₀² - x₁² - x₂² - x₃² = 1`.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, 2.1.1
See more: thurston-gt3m-notes p.27
Convention: the time coordinate comes first; the point `(0, 1)` is sent to `(1, 0, 0, 0)` and the point at infinity lies on the ray of `(1, 0, 0, 1)`. -/
def hyperboloidPoint (p : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ :=
  ![(Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t), p.z.re / p.t, p.z.im / p.t,
    (Complex.normSq p.z + p.t ^ 2 - 1) / (2 * p.t)]

/-- Minkowski space as the space of **Hermitian matrices** of size two: the vector `x` is the matrix
with rows `x₀ + x₃, x₁ + i x₂` and `x₁ - i x₂, x₀ - x₃`, whose determinant is the square
`x₀² - x₁² - x₂² - x₃²` of the vector.

See more: standard textbooks
Convention: the last coordinate is on the diagonal, so `(1, 0, 0, 1)` is twice a matrix unit. -/
def hermitianMatrix : (Fin 4 → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x := ⟨!![((x 0 + x 3 : ℝ) : ℂ), ⟨x 1, x 2⟩; ⟨x 1, -x 2⟩, ((x 0 - x 3 : ℝ) : ℂ)], by
    rw [selfAdjoint.mem_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Complex.ext_iff]⟩
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff, mul_sub]
  invFun H := ![((H.1 0 0).re + (H.1 1 1).re) / 2, (H.1 0 1).re, (H.1 0 1).im,
    ((H.1 0 0).re - (H.1 1 1).re) / 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv H := by
    have e : star H.1 = H.1 := selfAdjoint.mem_iff.1 H.2
    have h : ∀ i j, conj (H.1 j i) = H.1 i j := fun i j => congrFun (congrFun e i) j
    have h00 : (H.1 0 0).im = 0 := Complex.conj_eq_iff_im.1 (h 0 0)
    have h11 : (H.1 1 1).im = 0 := Complex.conj_eq_iff_im.1 (h 1 1)
    ext i j
    fin_cases i <;> fin_cases j
    · exact Complex.ext (by simp; ring) (by simp [h00])
    · exact Complex.ext (by simp) (by simp)
    · exact Complex.ext (by simp [← h 1 0]) (by simp [← h 1 0])
    · exact Complex.ext (by simp; ring) (by simp [h11])

/-- The **action on Hermitian matrices**: a complex matrix `g` of size two acts on the real vector
space of Hermitian matrices of size two by `H ↦ g H gᴴ`. The determinant of `H` is multiplied by
`|det g|²`, so a matrix of `SL(2, ℂ)` acts as a Lorentz transformation.

See more: standard textbooks
Convention: all complex matrices act, not only those of determinant one; `g` multiplies on the left and its conjugate transpose on the right. -/
def hermitianAction (g : Matrix (Fin 2) (Fin 2) ℂ) :
    selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun H := ⟨g * H.1 * gᴴ, H.2.conjugate g⟩
  map_add' H K := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c H := Subtype.ext (by simp)

end Published2.LorentzModel

end
