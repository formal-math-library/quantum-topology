import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Published3.Hyperbolic.CuspHeight

/-!
# Tests for the height at a cusp

* The heights at the cusps `∞` and `0`.
* The points above a given height are the horoballs of the library.
* The height is carried along by isometries; another frame of the cusp multiplies it by a constant.
-/

noncomputable section

namespace Published3

open scoped MatrixGroups

/-- Example: for the frame `1` of the cusp `∞` the height is the coordinate `t`. -/
theorem cuspHeight_one (p : Hyperbolic.UpperHalfSpace) : cuspHeight 1 p = p.t := by
  rw [cuspHeight, inv_one, one_smul]

/-- Example: for the frame `z ↦ -1 / z` of the cusp `0` the height is `t / (|z|² + t²)`. -/
theorem cuspHeight_inversion (g : SL(2, ℂ)) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0])
    (p : Hyperbolic.UpperHalfSpace) : cuspHeight g p = p.t / (Complex.normSq p.z + p.t ^ 2) := by
  rw [cuspHeight, Hyperbolic.UpperHalfSpace.smul_t, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Hyperbolic.UpperHalfSpace.denom, hg]

/-- Example: for the frame `z ↦ -1 / (z - 1)` of the cusp `0`, which carries `1` to `∞`, the height
is the same. -/
theorem cuspHeight_shear (g : SL(2, ℂ)) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, -1])
    (p : Hyperbolic.UpperHalfSpace) : cuspHeight g p = p.t / (Complex.normSq p.z + p.t ^ 2) := by
  rw [cuspHeight, Hyperbolic.UpperHalfSpace.smul_t, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Hyperbolic.UpperHalfSpace.denom, hg]

/-- Property: the horoball of `g` consists of the points of height greater than one. -/
theorem horoball_eq (g : SL(2, ℂ)) : Hyperbolic.horoball g = {p | 1 < cuspHeight g p} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change 1 < (g⁻¹ • g • q).t
    rwa [inv_smul_smul]
  · exact fun hp => ⟨g⁻¹ • p, hp, smul_inv_smul g p⟩

/-- Property: the height is carried along by isometries. -/
theorem cuspHeight_mul_smul (h g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    cuspHeight (h * g) (h • p) = cuspHeight g p := by
  rw [cuspHeight, mul_inv_rev, mul_smul, inv_smul_smul, cuspHeight]

/-- Property: another frame `g b` of the same cusp, with `b` upper triangular, multiplies the height
by the constant `|b₁₁|²`. -/
theorem cuspHeight_mul (g b : SL(2, ℂ)) (hb : b 1 0 = 0) (p : Hyperbolic.UpperHalfSpace) :
    cuspHeight (g * b) p = Complex.normSq (b 1 1) * cuspHeight g p := by
  have hdet : b 0 0 * b 1 1 = 1 := by
    have := b.det_coe
    rwa [Matrix.det_fin_two, hb, mul_zero, sub_zero] at this
  have h0 : Complex.normSq (b 0 0) * Complex.normSq (b 1 1) = 1 := by
    rw [← map_mul, hdet, map_one]
  have h1 : Complex.normSq (b 0 0) ≠ 0 := left_ne_zero_of_mul_eq_one h0
  rw [cuspHeight, mul_inv_rev, mul_smul, Hyperbolic.UpperHalfSpace.smul_t, cuspHeight,
    Matrix.SpecialLinearGroup.SL2_inv_expl b]
  simp [Hyperbolic.UpperHalfSpace.denom, hb]
  field_simp
  linear_combination (-(g⁻¹ • p).t) * h0

end Published3

end
