/-
The hyperboloid model of hyperbolic 3-space.
-/
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The hyperboloid model of hyperbolic 3-space

Minkowski space `ℝⁿ⁺¹` carries the form `Hyperboloid.minkowskiForm`, negative on the first
coordinate, and hyperbolic space is the sheet `Hyperboloid.upperSheet n` of the hyperboloid.  For
`n = 3` this file identifies the upper half-space with the sheet, and Minkowski space with the
Hermitian matrices, whose determinant is minus the form.

## Main definitions

* `Published3.HyperboloidModel.ofHalfSpace`: the isometry from the upper half-space to the sheet.
* `Published3.HyperboloidModel.hermitian`: Minkowski space as the space of Hermitian matrices.
-/

noncomputable section

open Complex ComplexConjugate Matrix Hyperboloid

namespace Published3.HyperboloidModel

/-- The Minkowski form of `ℝ⁴` in coordinates. -/
theorem minkowskiForm_four (v w : Fin 4 → ℝ) :
    minkowskiForm v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) := by
  simp [minkowskiForm, Fin.sum_univ_three]

/-- On the upper sheet the last coordinate is less than the first. -/
theorem sub_pos_of_mem {x : Fin 4 → ℝ} (hx : x ∈ upperSheet 3) : 0 < x 0 - x 3 := by
  obtain ⟨h, h0⟩ := hx
  rw [minkowskiForm_four] at h
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3 - x 0), sq_nonneg (x 3 + x 0)]

/-- The standard **isometry from the upper half-space to the hyperboloid**: the point `(z, t)` has
the vector `((|z|² + t² + 1) / 2t, Re z / t, Im z / t, (|z|² + t² - 1) / 2t)` on the upper sheet.

See more: standard notion (isometry between the half-space and hyperboloid models of hyperbolic 3-space)
Convention: the point `(0, 1)` goes to `(1, 0, 0, 0)`, and the vertical direction of the half-space becomes the last coordinate, so that the point `∞` at infinity is the ray of `(1, 0, 0, 1)`. -/
def ofHalfSpace : Hyperbolic.UpperHalfSpace ≃ upperSheet 3 where
  toFun p := ⟨![(normSq p.z + p.t ^ 2 + 1) / (2 * p.t), p.z.re / p.t, p.z.im / p.t,
      (normSq p.z + p.t ^ 2 - 1) / (2 * p.t)], by
    have ht := p.t_pos
    refine ⟨?_, div_pos (by have := normSq_nonneg p.z; positivity) (by positivity)⟩
    rw [minkowskiForm_four]
    simp only [cons_val_zero, cons_val_one, cons_val]
    field_simp
    rw [normSq_apply]
    ring⟩
  invFun x := .mk ⟨x.1 1 / (x.1 0 - x.1 3), x.1 2 / (x.1 0 - x.1 3)⟩ (1 / (x.1 0 - x.1 3))
    (one_div_pos.2 (sub_pos_of_mem x.2))
  left_inv p := by
    have ht := p.t_pos
    have h : (normSq p.z + p.t ^ 2 + 1) / (2 * p.t) - (normSq p.z + p.t ^ 2 - 1) / (2 * p.t) =
        1 / p.t := by field_simp; ring
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · simp only [cons_val_zero, cons_val_one, cons_val, Hyperbolic.UpperHalfSpace.mk_z]
      rw [h]
      apply Complex.ext <;> simp <;> field_simp
    · simp only [cons_val_zero, cons_val, Hyperbolic.UpperHalfSpace.mk_t]
      rw [h, one_div_one_div]
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    have hd := sub_pos_of_mem hx
    have hx1 := hx.1
    rw [minkowskiForm_four] at hx1
    ext i
    fin_cases i <;> simp [normSq_apply] <;> field_simp <;> nlinarith

/-- **Minkowski space as the space of Hermitian matrices**: the vector `(x₀, x₁, x₂, x₃)` is the
matrix `(x₀ + x₃, x₁ + i x₂; x₁ - i x₂, x₀ - x₃)`, whose determinant is `x₀² - x₁² - x₂² - x₃²`.

See more: standard notion (Hermitian matrices as Minkowski space, with the determinant as quadratic form)
Convention: the coordinates are the coefficients of the identity and of the Pauli matrices, the second of them with the sign that puts `i` in the first row. -/
def hermitian : (Fin 4 → ℝ) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x := ⟨!![(x 0 + x 3 : ℂ), x 1 + x 2 * I; x 1 - x 2 * I, x 0 - x 3], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_apply, sub_eq_add_neg]⟩
  invFun M := ![(M.1 0 0 + M.1 1 1).re / 2, (M.1 0 1).re, (M.1 0 1).im, (M.1 0 0 - M.1 1 1).re / 2]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv M := by
    obtain ⟨M, hM⟩ := M
    have h : ∀ i j, conj (M j i) = M i j := fun i j => congrFun (congrFun hM i) j
    have h0 := conj_eq_iff_im.1 (h 0 0)
    have h1 := conj_eq_iff_im.1 (h 1 1)
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [h0]
      ring
    · apply Complex.ext <;> simp
    · refine Eq.trans ?_ (h 1 0)
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [h1]
      ring

end Published3.HyperboloidModel
