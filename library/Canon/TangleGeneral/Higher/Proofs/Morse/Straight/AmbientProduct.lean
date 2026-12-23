import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Products and covectors of the coordinates with given restrictions to a plane

A plane is the image of a matrix with a left inverse.  An inner product of the plane extends by
that of the coordinates on the kernel of the left inverse.

## Main definitions

* `TangleGeneral.Higher.extendProduct L P G g`: the extension.

## Main results

* `TangleGeneral.Higher.posDef_extendProduct`, `transpose_mul_extendProduct_mul`.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {N d : ℕ}

/-- The extension of an inner product of a plane. -/
def extendProduct (L : Matrix (Fin N) (Fin d) ℝ) (P : Matrix (Fin d) (Fin N) ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (g : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - L * P)ᵀ * G * (1 - L * P) + Pᵀ * g * P

variable {L : Matrix (Fin N) (Fin d) ℝ} {P : Matrix (Fin d) (Fin N) ℝ}
  {G : Matrix (Fin N) (Fin N) ℝ} {g : Matrix (Fin d) (Fin d) ℝ}

/-- **It restricts to the given one.** -/
theorem transpose_mul_extendProduct_mul (hPL : P * L = 1) :
    Lᵀ * extendProduct L P G g * L = g := by
  have h₁ : (1 - L * P) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hPL, Matrix.mul_one, sub_self]
  have h₂ : Lᵀ * (1 - L * P)ᵀ = 0 := by rw [← transpose_mul, h₁, transpose_zero]
  rw [extendProduct, Matrix.mul_add, Matrix.add_mul]
  simp only [← Matrix.mul_assoc, h₂, Matrix.zero_mul, zero_add]
  rw [← transpose_mul, hPL, transpose_one, Matrix.one_mul, Matrix.mul_assoc g, hPL, Matrix.mul_one]

/-- **It is an inner product.** -/
theorem posDef_extendProduct (hG : G.PosDef) (hg : g.PosDef) :
    (extendProduct L P G g).PosDef := by
  have hG' : Gᵀ = G := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hg' : gᵀ = g := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hg.isHermitian.eq
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [extendProduct, transpose_mul, hG', hg', Matrix.mul_assoc]
  have e : x ⬝ᵥ extendProduct L P G g *ᵥ x =
      ((1 - L * P) *ᵥ x) ⬝ᵥ G *ᵥ ((1 - L * P) *ᵥ x) + (P *ᵥ x) ⬝ᵥ g *ᵥ (P *ᵥ x) := by
    rw [extendProduct, add_mulVec, dotProduct_add]
    simp only [← mulVec_mulVec, dotProduct_mulVec x (_ᵀ), vecMul_transpose]
  rw [star_trivial, e]
  rcases eq_or_ne (P *ᵥ x) 0 with hP | hP
  · have hx' : (1 - L * P) *ᵥ x = x := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hP, mulVec_zero, sub_zero]
    rw [hP, hx', zero_dotProduct, add_zero]
    simpa using hG.dotProduct_mulVec_pos hx
  · refine add_pos_of_nonneg_of_pos ?_ (by simpa using hg.dotProduct_mulVec_pos hP)
    rcases eq_or_ne ((1 - L * P) *ᵥ x) 0 with h0 | h0
    · simp [h0]
    · exact le_of_lt (by simpa using hG.dotProduct_mulVec_pos h0)

end TangleGeneral.Higher
