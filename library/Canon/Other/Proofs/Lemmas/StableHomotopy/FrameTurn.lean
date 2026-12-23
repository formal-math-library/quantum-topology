import Canon.Other.Proofs.StableHomotopy.MadsenTillmann

/-!
# The rotation carrying one frame to an orthogonal one

For matrices `Φ` and `Ψ` with orthonormal rows, the rows of one orthogonal to those of the other,
the rotation by one angle of the planes of corresponding rows. It does not change when both are
multiplied by one orthogonal matrix.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

variable {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq A]

/-- The rotation with cosine `c` and sine `s` of the planes of corresponding rows. -/
def frameTurn (c s : ℝ) (Φ Ψ : Matrix ι A ℝ) : Matrix A A ℝ :=
  1 + (c - 1) • (Φᵀ * Φ + Ψᵀ * Ψ) + s • (Ψᵀ * Φ - Φᵀ * Ψ)

omit [Fintype A] in
theorem frameTurn_one_zero (Φ Ψ : Matrix ι A ℝ) : frameTurn 1 0 Φ Ψ = 1 := by
  simp [frameTurn]

omit [Fintype A] in
/-- Multiplying both frames by one orthogonal matrix does not change the rotation. -/
theorem frameTurn_mul [DecidableEq ι] (c s : ℝ) {G : Matrix ι ι ℝ} (hG : Gᵀ * G = 1)
    (Φ Ψ : Matrix ι A ℝ) : frameTurn c s (G * Φ) (G * Ψ) = frameTurn c s Φ Ψ := by
  have h : ∀ X Y : Matrix ι A ℝ, (G * X)ᵀ * (G * Y) = Xᵀ * Y := fun X Y => by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, hG, Matrix.one_mul]
  simp only [frameTurn, h]

variable [DecidableEq ι] {Φ Ψ : Matrix ι A ℝ} (hΦ : Φ * Φᵀ = 1) (hΨ : Ψ * Ψᵀ = 1)
  (h : Φ * Ψᵀ = 0) {c s : ℝ}

include hΦ hΨ h

/-- The rotation of two orthogonal frames is orthogonal. -/
theorem transpose_frameTurn_mul (hcs : c ^ 2 + s ^ 2 = 1) :
    (frameTurn c s Φ Ψ)ᵀ * frameTurn c s Φ Ψ = 1 := by
  have h' : Ψ * Φᵀ = 0 := by simpa using congrArg Matrix.transpose h
  have a : ∀ (X : Matrix ι A ℝ) {Y Z : Matrix ι A ℝ} {W : Matrix ι ι ℝ}, Y * Zᵀ = W →
      ∀ V : Matrix ι A ℝ, Xᵀ * Y * (Zᵀ * V) = Xᵀ * W * V := by
    intro X Y Z W e V
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, e, ← Matrix.mul_assoc]
  simp only [frameTurn, transpose_add, transpose_sub, transpose_smul, transpose_mul,
    transpose_transpose, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, a _ hΦ,
    a _ hΨ, a _ h, a _ h', Matrix.mul_zero, Matrix.zero_mul]
  match_scalars <;> first | linear_combination hcs | ring

omit hΨ in
/-- The rotation carries the first frame into the plane of the two. -/
theorem mul_transpose_frameTurn :
    Φ * (frameTurn c s Φ Ψ)ᵀ = c • Φ + s • Ψ := by
  simp only [frameTurn, transpose_add, transpose_sub, transpose_smul, transpose_mul,
    transpose_transpose, transpose_one, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, ← Matrix.mul_assoc, hΦ, h, Matrix.one_mul, Matrix.zero_mul]
  module

end StableHomotopy

end Canon

end
