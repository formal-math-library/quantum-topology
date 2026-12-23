/-
Tests for the invariant bilinear form of D(2,1;α).
-/
import Canon.LieSuper.Metrized
import Canon.Lemmas.Links2.LieSuper.TensorForm
import Canon.Published2.LieSuper.DTwoOneForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for the invariant bilinear form of `D(2,1;α)`

The form is invariant for the bracket with the same parameters, and makes `D(2,1;α)` a metrized Lie
superalgebra.
-/

namespace Published2.LieSuper.DTwoOneFormSanity

open LieSuperalgebraB Matrix

variable {K : Type*} [Field K] {σ₁ σ₂ σ₃ : K} {X Y Z : DTwoOneSpace K}

/-- The form in terms of the product of the three symplectic forms. -/
theorem dTwoOneForm_apply (X Y : DTwoOneSpace K) : dTwoOneForm σ₁ σ₂ σ₃ X Y =
    Matrix.trace (X.1.1 * Y.1.1) / σ₁ + Matrix.trace (X.1.2.1 * Y.1.2.1) / σ₂ +
      Matrix.trace (X.1.2.2 * Y.1.2.2) / σ₃ - 2 * tensorForm X.2 Y.2 :=
  rfl

/-- The three matrices of an element of `D(2,1;α)` have trace zero. -/
theorem trace_of_mem (h : X ∈ dTwoOneSubmodule K) :
    Matrix.trace X.1.1 = 0 ∧ Matrix.trace X.1.2.1 = 0 ∧ Matrix.trace X.1.2.2 = 0 :=
  h.1

/-- **Property.** The form is invariant for the bracket with the same parameters. -/
theorem dTwoOneForm_bracket (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) (hX : X ∈ dTwoOneSubmodule K)
    (hY : Y ∈ dTwoOneSubmodule K) (hZ : Z ∈ dTwoOneSubmodule K) :
    dTwoOneForm σ₁ σ₂ σ₃ (dTwoOneBracket σ₁ σ₂ σ₃ X Y) Z =
      dTwoOneForm σ₁ σ₂ σ₃ X (dTwoOneBracket σ₁ σ₂ σ₃ Y Z) := by
  obtain ⟨x₁, x₂, x₃⟩ := trace_of_mem hX
  obtain ⟨y₁, y₂, y₃⟩ := trace_of_mem hY
  obtain ⟨z₁, z₂, z₃⟩ := trace_of_mem hZ
  simp only [dTwoOneForm_apply, dTwoOneBracket]
  simp only [add_mul, mul_add, trace_add, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
    trace_mul_comm X.1.1 (pairFirst _ _), trace_mul_comm X.1.2.1 (pairFirst _ _),
    trace_mul_comm X.1.2.2 (pairFirst _ _), trace_pairFirst x₁, trace_pairFirst x₂,
    trace_pairFirst x₃, trace_pairFirst z₁, trace_pairFirst z₂, trace_pairFirst z₃,
    tensorForm_add_left, tensorForm_sub_left, tensorForm_add_right, tensorForm_sub_right,
    trace_commutator_mul, tensorForm_swapLeft, tensorForm_swapOuter, tensorForm_actFirst x₁,
    tensorForm_actFirst x₂, tensorForm_actFirst x₃, tensorForm_actFirst y₁, tensorForm_actFirst y₂,
    tensorForm_actFirst y₃]
  field_simp
  ring

/-- **Example.** In `D(2,1;α)` the three matrices `H_p` are orthogonal, with the square lengths
`2 / (1 + α)`, `-2` and `-2 / α`. -/
theorem dTwoOneForm_cartan (α : K) (a b : Fin 3 → K) :
    dTwoOneForm (1 + α) (-1) (-α)
      ((diagonal ![a 0, -a 0], diagonal ![a 1, -a 1], diagonal ![a 2, -a 2]), 0)
      ((diagonal ![b 0, -b 0], diagonal ![b 1, -b 1], diagonal ![b 2, -b 2]), 0) =
      2 / (1 + α) * a 0 * b 0 - 2 * a 1 * b 1 - 2 / α * a 2 * b 2 := by
  have h : tensorForm (0 : Tensor₃ K) 0 = 0 := by simp [tensorForm, contractFirst]
  simp only [dTwoOneForm_apply, h, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]
  simp
  ring

/-- The left kernel of the form on `D(2,1;α)` is zero. -/
theorem eq_zero_of_dTwoOneForm (h2 : (2 : K) ≠ 0) (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0)
    (hX : X ∈ dTwoOneSubmodule K)
    (h : ∀ Y ∈ dTwoOneSubmodule K, dTwoOneForm σ₁ σ₂ σ₃ X Y = 0) : X = 0 := by
  obtain ⟨x₁, x₂, x₃⟩ := trace_of_mem hX
  have h0 : tensorForm X.2 0 = 0 := by simp [tensorForm, contractFirst]
  have hz : Matrix.trace (0 : Matrix (Fin 2) (Fin 2) K) = 0 := trace_zero ..
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (eq_zero_of_tensorForm fun U => ?_)
  · refine eq_zero_of_trace_mul h2 x₁ fun B hB => ?_
    simpa [dTwoOneForm_apply, h0, h₁] using h ((B, 0, 0), 0) ⟨⟨hB, hz, hz⟩, trivial⟩
  · refine eq_zero_of_trace_mul h2 x₂ fun B hB => ?_
    simpa [dTwoOneForm_apply, h0, h₂] using h ((0, B, 0), 0) ⟨⟨hz, hB, hz⟩, trivial⟩
  · refine eq_zero_of_trace_mul h2 x₃ fun B hB => ?_
    simpa [dTwoOneForm_apply, h0, h₃] using h ((0, 0, B), 0) ⟨⟨hz, hz, hB⟩, trivial⟩
  · simpa [dTwoOneForm_apply, h2] using h ((0, 0, 0), U) ⟨⟨hz, hz, hz⟩, trivial⟩

/-- **Property.** The form makes `D(2,1;α)` a metrized Lie superalgebra. -/
theorem isMetrized (h2 : (2 : K) ≠ 0) (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0)
    {g : LieSuperalgebraB K (dTwoOneSubmodule K)}
    (hp : ∀ i x, x ∈ g.part i ↔ (x : DTwoOneSpace K) ∈ dTwoOnePart K i)
    (hb : ∀ x y, (g.bracket x y : DTwoOneSpace K) = dTwoOneBracket σ₁ σ₂ σ₃ x y) :
    g.IsMetrized ((dTwoOneForm σ₁ σ₂ σ₃).restrict (dTwoOneSubmodule K)) := by
  have h0 : ∀ x ∈ g.part 0, (x : DTwoOneSpace K).2 = 0 := fun x hx => ((hp 0 x).1 hx).2
  have h1 : ∀ x ∈ g.part 1, (x : DTwoOneSpace K).1 = 0 := fun x hx => ((hp 1 x).1 hx).1
  have ht : ∀ T : Tensor₃ K, tensorForm T 0 = 0 ∧ tensorForm 0 T = 0 := fun T => by
    simp [tensorForm, contractFirst]
  refine ⟨.ofSeparatingLeft fun x hx => Subtype.ext ?_, fun x hx y hy => ?_,
    fun i j x y hx hy => ?_, fun x y z => ?_⟩
  · exact eq_zero_of_dTwoOneForm h2 h₁ h₂ h₃ x.2 fun Y hY => hx ⟨Y, hY⟩
  · rw [LinearMap.BilinForm.restrict, LinearMap.domRestrict₁₂_apply, LinearMap.domRestrict₁₂_apply]
    constructor <;> simp [dTwoOneForm_apply, h0 x hx, h1 y hy, ht]
  · rw [LinearMap.BilinForm.restrict, LinearMap.domRestrict₁₂_apply, LinearMap.domRestrict₁₂_apply]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · simp [dTwoOneForm_apply, h0 x hx, h0 y hy, ht, trace_mul_comm x.1.1.1,
        trace_mul_comm x.1.1.2.1, trace_mul_comm x.1.1.2.2]
    · simp [dTwoOneForm_apply, h0 x hx, h1 y hy, ht]
    · simp [dTwoOneForm_apply, h1 x hx, h0 y hy, ht]
    · simp [dTwoOneForm_apply, h1 x hx, h1 y hy, ZMod.val_one, tensorForm_swap y.1.2]
  · have h3 := dTwoOneForm_bracket h₁ h₂ h₃ x.2 y.2 z.2
    rwa [← hb, ← hb] at h3

end Published2.LieSuper.DTwoOneFormSanity
