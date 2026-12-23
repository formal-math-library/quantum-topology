import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Published2.VerticalEigenvalue

/-!
# Tests of the eigenvalues of the vertical generators

* In every representation of Schiffmann and Vasserot `u_(0,k)` multiplies the Macdonald functions by
  these numbers.
* Multiplied by `q^(-k) - 1`, they are the sums over the rows by which the source defines the
  representation.
* The values on one box, and on a row and a column of two boxes.
-/

namespace Published2.VerticalEigenvalueSanity

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra

variable {K : Type*} [Field K]

/-- In the representation of Schiffmann and Vasserot the generator `u_(0,k)` multiplies the
Macdonald function of `μ` by the eigenvalue. -/
theorem apply_macdonaldFunction {q t : K}
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q t ρ) (k : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
    (he : (x : ℤ × ℤ) = (0, k)) (μ : YoungDiagram) (P : MvPolynomial ℕ K)
    (hP : IsMacdonaldFunction q t μ P) :
    ρ (nonnegativeU q t x hx) P = Published2.verticalEigenvalue q t μ k • P :=
  h.vertical k x hx he μ P hP

/-- The formula of the source for `k > 0`: a sum over the rows. -/
theorem sub_one_mul (q t : K) (μ : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    (q⁻¹ ^ k - 1) * Published2.verticalEigenvalue q t μ k =
      ∑ i ∈ Finset.range (μ.colLen 0), (q⁻¹ ^ (k * μ.rowLen i) - 1) * t ^ (k * i) :=
  (sub_one_mul_verticalEigenvalue q t μ hk).trans (by rw [positiveEigenvalue, inv_inv])

/-- The formula of the source for `-k < 0`. -/
theorem sub_one_mul_neg (q t : K) (hq : q ≠ 0) (μ : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    (q⁻¹ ^ k - 1) * Published2.verticalEigenvalue q t μ (-k) =
      q⁻¹ ^ k * ∑ i ∈ Finset.range (μ.colLen 0), (q ^ (k * μ.rowLen i) - 1) * t⁻¹ ^ (k * i) :=
  (sub_one_mul_verticalEigenvalue_neg q t hq μ hk).trans (by rw [negativeEigenvalue, inv_inv])

/-- The empty diagram has the eigenvalue zero. -/
theorem verticalEigenvalue_bot (q t : K) (k : ℤ) : Published2.verticalEigenvalue q t ⊥ k = 0 := by
  simp [Published2.verticalEigenvalue]

/-- One box has the eigenvalue `1` for `k = 1` and `-1` for `k = -1`. -/
theorem verticalEigenvalue_box (q t : K) :
    Published2.verticalEigenvalue q t (YoungDiagram.ofRowLens [1] (by decide)) 1 = 1 ∧
      Published2.verticalEigenvalue q t (YoungDiagram.ofRowLens [1] (by decide)) (-1) = -1 := by
  have h : (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 0)} := by decide
  simp [Published2.verticalEigenvalue, h]

/-- A row of two boxes has the eigenvalue `1 + q⁻¹`, and a column `1 + t`. -/
theorem verticalEigenvalue_two (q t : K) :
    Published2.verticalEigenvalue q t (YoungDiagram.ofRowLens [2] (by decide)) 1 = 1 + q⁻¹ ∧
      Published2.verticalEigenvalue q t (YoungDiagram.ofRowLens [1, 1] (by decide)) 1 = 1 + t := by
  have h : (YoungDiagram.ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by decide
  have h' : (YoungDiagram.ofRowLens [1, 1] (by decide)).cells = {(0, 0), (1, 0)} := by decide
  simp [Published2.verticalEigenvalue, h, h']

end Published2.VerticalEigenvalueSanity
