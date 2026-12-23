import Canon.Lemmas.Links2.BimoduleForm.Adjoint
import Canon.Published2.BimoduleForm.Frame
import Canon.Published2.BimoduleForm.Tensor
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests for frames of bimodules with inner products

* Every bimodule with an inner product has a frame, and frames are the families with the identity of
  Parseval; orthonormal families of generators are frames.
* In an algebra with the inner product `a⋆ b` the matrix units of one column are a frame, and the
  number `2` is none.
-/

namespace Published2.BimoduleFrameTests

open TensorProduct MulOpposite Subfactor BimoduleForm

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (φ : BimodPairing X) {ι : Type} [Fintype ι] {u : ι → X}

/-- Every bimodule with an inner product has a frame. -/
theorem exists_isFrame : ∃ (n : ℕ) (u : Fin n → X), IsFrame φ u := by
  obtain ⟨ι, _, u, hu⟩ := exists_frame φ
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, u ∘ e, fun x =>
    (e.sum_comp fun i => ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i).trans (hu x)⟩

/-- A family is a frame exactly when it satisfies the identity of Parseval
`⟨x, y⟩ = ∑ i, ⟨x, u i⟩ ⟨u i, y⟩`. -/
theorem isFrame_iff_parseval : IsFrame φ u ↔ ∀ x y, φ x y = ∑ i, φ x (u i) * φ (u i) y := by
  have h (x y : X) : φ x (∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) y)) • u i) =
      ∑ i, φ x (u i) * φ (u i) y := by
    rw [map_sum_right]
    exact Finset.sum_congr rfl fun i _ => φ.2.2.1 _ _ _
  refine ⟨fun hu x y => ?_, fun hu y => ext_right φ fun x => ?_⟩
  · rw [← h, hu y]
  · rw [h, hu]

/-- An orthonormal family that generates the right module is a frame. -/
theorem isFrame_of_orthonormal [DecidableEq ι] (h : ∀ i j, φ (u i) (u j) = if i = j then 1 else 0)
    (h' : ∀ x, ∃ a : ι → A, x = ∑ i, ((1 : A) ⊗ₜ[ℂ] op (a i)) • u i) : IsFrame φ u := by
  intro x
  obtain ⟨a, rfl⟩ := h' x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum_right]
  simp only [φ.2.2.1, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- In `A` with the inner product `⟨a, b⟩ = a⋆ b` the elements `u i` form a frame exactly when
`∑ i, u i (u i)⋆` is `1`. -/
theorem isFrame_unit_iff (u : ι → A) :
    IsFrame (unit A) (fun i => regularBimod.equiv ℂ A (u i)) ↔ ∑ i, u i * star (u i) = 1 := by
  have h1 (b : A) : ∑ i, ((1 : A) ⊗ₜ[ℂ] op (unit A (regularBimod.equiv ℂ A (u i))
      (regularBimod.equiv ℂ A b))) • regularBimod.equiv ℂ A (u i) =
      regularBimod.equiv ℂ A ((∑ i, u i * star (u i)) * b) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [regularBimod.smul_equiv, one_mul, unop_op, mul_assoc]
    rfl
  refine ⟨fun hu => ?_, fun hu x => ?_⟩
  · have h2 := (regularBimod.equiv ℂ A).injective ((h1 1).symm.trans (hu _))
    rwa [mul_one] at h2
  · obtain ⟨b, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
    rw [h1, hu, one_mul]

/-- Example. The matrix units of the first column are a frame of the algebra of `n × n` matrices. -/
theorem isFrame_single (n : ℕ) [NeZero n] : IsFrame (unit (Matrix (Fin n) (Fin n) ℂ))
    fun i : Fin n => regularBimod.equiv ℂ _ (Matrix.single i 0 1) := by
  refine (isFrame_unit_iff _).2 ?_
  simp [Matrix.star_eq_conjTranspose, Matrix.sum_single_one]

/-- Non-example. The number `2` alone is no frame of the complex numbers. -/
theorem not_isFrame_two : ¬ IsFrame (unit ℂ) fun _ : Unit => regularBimod.equiv ℂ ℂ 2 := by
  rw [isFrame_unit_iff]
  norm_num

end Published2.BimoduleFrameTests
