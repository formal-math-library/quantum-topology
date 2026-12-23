import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The data of an affine plane of imaginary parts

The certificates of the effective estimates move the summation into a plane
`x ↦ x + i (v + A (x - x₀))` through a saddle that is known up to integer boxes.  With the slant
`A` in units of `2⁻¹²`, `2²⁰` times the height of such a point is an integer combination of its
grid steps plus an offset in an integer interval.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneData`: the slant and the boxes of the saddle.
* `PlaneData.height`: the imaginary parts on the plane.

## Main results

* `PlaneData.height_mem`, `PlaneData.dir_height_mem`: the integer bounds of the heights.
-/

open Finset Matrix VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- The data of a plane: the slant in units of `2⁻¹²`, and boxes of the real and imaginary parts of
the point it passes through, in units of `2⁻¹⁷` and `2⁻²⁰`. -/
structure PlaneData (n : ℕ) where
  /-- The slant. -/
  slant : Fin n → Fin n → ℤ
  /-- The box of the real parts. -/
  saddleRe : IntBox
  /-- The box of the imaginary parts. -/
  saddleIm : IntBox

namespace PlaneData

variable {n : ℕ} (P : PlaneData n)

/-- The slant as a real matrix. -/
noncomputable def slantMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l k => (P.slant l k : ℝ) / 2 ^ 12

/-- The point `x₀ + i v` lies in the boxes. -/
def Fits (x₀ v : Fin n → ℝ) : Prop :=
  P.saddleRe.Mem (2 ^ 17) x₀ ∧ P.saddleIm.Mem (2 ^ 20) v

/-- The heights on the plane through `x₀ + i v`. -/
noncomputable def height (x₀ v x : Fin n → ℝ) : Fin n → ℝ :=
  v + P.slantMatrix *ᵥ (x - x₀)

/-- The interval of the offset of one height, in units of `2⁻²⁰`. -/
def offset (l : Fin n) : ℤ × ℤ :=
  ((P.saddleIm.range l).1 + -upperForm (P.slant l) P.saddleRe / 2 ^ 9,
    (P.saddleIm.range l).2 - lowerForm (P.slant l) P.saddleRe / 2 ^ 9)

/-- The box of the offsets. -/
def offsetBox : IntBox := (List.finRange n).map P.offset

/-- The coefficient of a grid step in the height of an argument. -/
def dirSlope (c : Fin n → ℤ) (k : Fin n) : ℤ := ∑ l, c l * P.slant l k

variable {P} {x₀ v : Fin n → ℝ}

/-- The height less its integer combination of the grid steps lies in the interval of the
offset. -/
theorem height_mem (h : P.Fits x₀ v) (x : Fin n → ℝ) (l : Fin n) :
    ((P.offset l).1 : ℝ) ≤ P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256) ∧
      P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256) ≤ (P.offset l).2 := by
  obtain ⟨h1, h2⟩ := h.2 l
  obtain ⟨g1, g2⟩ := linearForm_mem (c := P.slant l) h.1
  have e : P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256) =
      v l * 2 ^ 20 - (∑ k, (P.slant l k : ℝ) * (x₀ k * 2 ^ 17)) / 2 ^ 9 := by
    simp only [height, Pi.add_apply, Matrix.mulVec, dotProduct, slantMatrix, Matrix.of_apply,
      Pi.sub_apply, add_mul, Finset.sum_mul, Finset.sum_div, add_sub_assoc, ← sum_sub_distrib]
    rw [sub_eq_add_neg _ (∑ k, _), ← sum_neg_distrib, add_right_inj]
    exact sum_congr rfl fun k _ => by ring
  have f1 := Int.ediv_mul_le (-upperForm (P.slant l) P.saddleRe) (show (2 : ℤ) ^ 9 ≠ 0 by norm_num)
  have f2 := Int.ediv_mul_le (lowerForm (P.slant l) P.saddleRe) (show (2 : ℤ) ^ 9 ≠ 0 by norm_num)
  have f1' := (Int.cast_le (R := ℝ)).2 f1
  have f2' := (Int.cast_le (R := ℝ)).2 f2
  push_cast at f1' f2'
  rw [e]
  simp only [offset]
  norm_num at f1' f2' g1 g2 h1 h2 ⊢
  constructor <;> linarith

/-- The same for the height of an argument. -/
theorem dir_height_mem (h : P.Fits x₀ v) (x : Fin n → ℝ) (c : Fin n → ℤ) :
    (lowerForm c P.offsetBox : ℝ) ≤
        (∑ l, (c l : ℝ) * P.height x₀ v x l) * 2 ^ 20 - ∑ k, (P.dirSlope c k : ℝ) * (x k * 256) ∧
      (∑ l, (c l : ℝ) * P.height x₀ v x l) * 2 ^ 20 - ∑ k, (P.dirSlope c k : ℝ) * (x k * 256) ≤
        upperForm c P.offsetBox := by
  have e : (∑ l, (c l : ℝ) * P.height x₀ v x l) * 2 ^ 20 -
      ∑ k, (P.dirSlope c k : ℝ) * (x k * 256) =
      ∑ l, (c l : ℝ) *
        (P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256)) := by
    simp only [dirSlope, mul_sub, sum_sub_distrib, sum_mul, mul_sum, Int.cast_sum, Int.cast_mul,
      mul_assoc]
    rw [sum_comm (f := fun k l => (c l : ℝ) * ((P.slant l k : ℝ) * (x k * 256)))]
  rw [e]
  have hm : P.offsetBox.Mem 1
      fun l => P.height x₀ v x l * 2 ^ 20 - ∑ k, (P.slant l k : ℝ) * (x k * 256) := fun l => by
    have : P.offsetBox.range l = P.offset l := by
      simp [offsetBox, IntBox.range, List.getD_eq_getElem?_getD, l.isLt]
    rw [this, mul_one]
    exact height_mem h x l
  have := linearForm_mem (c := c) hm
  simpa only [mul_one] using this

end PlaneData

end VolumeConjecture.ModularityAux
