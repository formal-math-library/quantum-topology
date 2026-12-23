import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Burau.Rep
import Canon.Published2.ColouredBurau.IntersectionForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Tests for the intersection form of a punctured disc

The form of a disc with two punctures of distinct colours, the symmetry of the form, its values on
the boundary loop, its determinant, and its invariance under the coloured Burau matrices and, when
all colours agree, under the Burau representation.
-/

namespace Published2.ColouredBurau.IntersectionFormSanity

open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The form of the disc whose two punctures have the colours `2` and `3`. -/
theorem intersectionForm_two :
    intersectionForm ![(Units.mk0 2 two_ne_zero : ℚˣ), Units.mk0 3 three_ne_zero] =
      !![1 / 2, 0; -1, 2 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [intersectionForm]

/-- The form is skew-hermitian up to a term that vanishes on closed loops: moving the base point of
the second loop past that of the first one adds `(1 - cᵢ) (1 - cⱼ⁻¹)`. -/
theorem intersectionForm_add (c : Fin m → Rˣ) (i j : Fin m) :
    intersectionForm c i j + intersectionForm c⁻¹ j i = (1 - c i) * (1 - ↑(c j)⁻¹) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [intersectionForm, h, h.not_gt, h.ne', mul_comm]
  · have := (c i).mul_inv
    simp only [intersectionForm, of_apply, lt_irrefl, if_false, if_true, Pi.inv_apply, inv_inv]
    linear_combination -this
  · simp [intersectionForm, h, h.not_gt, h.ne']

/-- The value on the `i`-th loop and the boundary loop `xₘ ⋯ x₁`, which the `i`-th loop meets near
its beginning and near its end. -/
theorem intersectionForm_boundary (c : Fin m → Rˣ) (i : Fin m) :
    ∑ j, intersectionForm c i j * ∏ k ∈ Finset.Ioi j, (↑(c k)⁻¹ : R) =
      (c i - 1) * ∏ k, (↑(c k)⁻¹ : R) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    have h0 := (c 0).mul_inv
    cases i using Fin.cases with
    | zero =>
      simp only [intersectionForm, of_apply, Fin.succ_pos, if_true, lt_irrefl, if_false, zero_mul,
        Finset.sum_const_zero]
      linear_combination (-∏ k : Fin m, (↑(c k.succ)⁻¹ : R)) * h0
    | succ i =>
      have := ih (c ∘ Fin.succ) i
      simp only [intersectionForm, of_apply, Function.comp_apply, Fin.succ_lt_succ_iff,
        Fin.succ_inj, Fin.prod_Ioi_succ, Fin.not_lt_zero, Fin.succ_ne_zero, if_false] at this ⊢
      rw [this]
      ring

/-- The form is nondegenerate as soon as no colour is trivial. -/
theorem det_intersectionForm (c : Fin m → Rˣ) :
    (intersectionForm c).det = ∏ i, (1 - ↑(c i)⁻¹ : R) := by
  have h : (intersectionForm c).IsLowerTriangular :=
    fun i j h => if_pos (OrderDual.toDual_lt_toDual.1 h)
  rw [det_of_isLowerTriangular _ h]
  simp [intersectionForm]

/-- The row of the coloured Burau matrix of the braid that exchanges the punctures `i` and `j`,
which takes `xᵢ` to `xⱼ` and `xⱼ` to `xⱼ xᵢ xⱼ⁻¹`. -/
def burauRow (c : Fin m → Rˣ) (i j k : Fin m) : Fin m → R :=
  if k = i then Pi.single j 1
  else if k = j then Pi.single i (c j : R) + Pi.single j (1 - c i : R) else Pi.single k 1

/-- The coloured Burau matrices of the braids that exchange two neighbouring punctures preserve the
form. -/
theorem burauRow_intersectionForm (c : Fin m → Rˣ) {i j : Fin m} (hij : i.val + 1 = j.val)
    (k l : Fin m) :
    burauRow c i j k ⬝ᵥ (intersectionForm c *ᵥ burauRow c⁻¹ i j l) =
      intersectionForm (c ∘ Equiv.swap i j) k l := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have h1 (k : Fin m) (h : k ≠ i) : k < i ↔ k < j := by
    rw [Fin.lt_def, Fin.lt_def]; have := Fin.val_ne_of_ne h; omega
  have h2 (k : Fin m) (h : k ≠ j) : i < k ↔ j < k := by
    rw [Fin.lt_def, Fin.lt_def]; have := Fin.val_ne_of_ne h; omega
  unfold burauRow
  split_ifs <;>
    simp_all [intersectionForm, mulVec_add, dotProduct_add, Equiv.swap_apply_def] <;>
    grind [(c i).mul_inv, (c j).mul_inv]

/-- When all punctures have the same colour, the Burau representation preserves the form. -/
theorem burau_mul_intersectionForm_mul (β : Braid.BraidGroup m) :
    (Burau.burau m β).val * intersectionForm (fun _ => Burau.tUnit⁻¹) *
        ((Burau.burau m β).val.map LaurentPolynomial.invert)ᵀ =
      intersectionForm fun _ => Burau.tUnit⁻¹ := by
  have hβ : β ∈ Subgroup.closure (Set.range Braid.BraidGroup.σ) := by
    rw [Braid.BraidGroup.closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction with
  | one => simp [Matrix.map_one]
  | mul a b _ _ ha hb =>
    rw [map_mul, Units.val_mul, Matrix.map_mul, transpose_mul, ← mul_assoc,
      mul_assoc (Burau.burau m a).val, mul_assoc (Burau.burau m a).val, hb, ha]
  | inv a _ ha =>
    rw [map_inv]
    nth_rw 1 [← ha]
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, ← transpose_mul,
      ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), transpose_one,
      mul_one]
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    have hi := Burau.lo_val i
    have hj := Burau.hi_val i
    have h0 (k : Fin m) : (k.val = i ↔ k = Burau.lo i) ∧ (k.val = i + 1 ↔ k = Burau.hi i) := by
      simp only [Fin.ext_iff, hi, hj, true_and]
    have h1 (k : Fin m) (h : k ≠ Burau.lo i) : k < Burau.lo i ↔ k < Burau.hi i := by
      simp only [Fin.ext_iff, ne_eq, Fin.lt_def] at h ⊢; omega
    have h2 (k : Fin m) (h : k ≠ Burau.hi i) : Burau.lo i < k ↔ Burau.hi i < k := by
      simp only [Fin.ext_iff, ne_eq, Fin.lt_def] at h ⊢; omega
    have hlt : Burau.lo i < Burau.hi i := by rw [Fin.lt_def]; omega
    generalize Burau.lo i = a at *
    generalize Burau.hi i = b at *
    have h3 (k : Fin m) : Burau.generatorMatrix m i k = if k = a then
        Pi.single a (1 - .T 1) + Pi.single b (.T 1) else if k = b then Pi.single a 1
        else Pi.single k 1 := by
      ext1 l
      simp only [Burau.generatorMatrix, of_apply, h0]
      split_ifs <;> simp_all [hlt.ne]
    ext1 k l
    rw [mul_mul_apply, Burau.burau_σ_val, transpose_transpose]
    have h4 : (Burau.generatorMatrix m i).map LaurentPolynomial.invert l = if l = a then
        Pi.single a (1 - .T (-1)) + Pi.single b (.T (-1)) else if l = b then Pi.single a 1
        else Pi.single l 1 := by
      ext1 k
      rw [map_apply, h3]
      split_ifs <;> simp only [Pi.add_apply, Pi.single_apply] <;> split_ifs <;> simp
    rw [h3, h4]
    split_ifs <;> simp_all [intersectionForm, mulVec_add, dotProduct_add] <;>
      grind [Burau.tUnit_val, Burau.tUnit_inv_val, Burau.tUnit.mul_inv]

end Published2.ColouredBurau.IntersectionFormSanity
