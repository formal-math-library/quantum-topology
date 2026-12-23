import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open TensorProduct MonoidAlgebra HopfAlgebra

namespace QuasitriangularWidening.DualTwistOverInt

theorem exists_eq (x : MonoidAlgebra ℤ ℤˣ) :
    ∃ c d : ℤ, x = c • single 1 1 + d • single (-1) 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c + c', d + d', by simp only [add_smul]; abel⟩
  | single a c =>
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact ⟨c, 0, by simp⟩
    · exact ⟨0, c, by simp⟩

/-- The sign bicharacter of `ℤˣ`, with values in `ℤ`. -/
def sign (a b : ℤˣ) : ℤ := if a = -1 ∧ b = -1 then -1 else 1

/-- The bilinear form `(a, b) ↦ sign(a, b)` on `ℤ[ℤˣ]`, over `ℤ`. -/
noncomputable def signForm : MonoidAlgebra ℤ ℤˣ →ₗ[ℤ] MonoidAlgebra ℤ ℤˣ →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun a =>
    Finsupp.linearCombination ℤ (sign a) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ
    (coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem signForm_single (a b : ℤˣ) (c d : ℤ) :
    signForm (single a c) (single b d) = c * d * sign a b := by
  simp [signForm]
  ring

@[simp] theorem sign_one_left (b : ℤˣ) : sign 1 b = 1 := by simp [sign]
@[simp] theorem sign_one_right (a : ℤˣ) : sign a 1 = 1 := by simp [sign]
@[simp] theorem sign_neg_one : sign (-1) (-1) = -1 := by simp [sign]

theorem signForm_mul_self :
    WithConv.toConv (lift signForm) * WithConv.toConv (lift signForm) = 1 := by
  ext x y
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp [LinearMap.convMul_apply]

/-- The sign bicharacter, as a form on `ℤ[ℤˣ] ⊗ ℤ[ℤˣ]` over `ℤ`, is a Hopf 2-cocycle.
Catalogue: qt-def-hopf-2-cocycle. -/
theorem isDualTwist_signForm : IsDualTwist (lift signForm) where
  isUnit := ⟨⟨_, _, signForm_mul_self, signForm_mul_self⟩, rfl⟩
  cocycle x y z := by
    obtain ⟨c, d, rfl⟩ := exists_eq x
    obtain ⟨c', d', rfl⟩ := exists_eq y
    obtain ⟨c'', d'', rfl⟩ := exists_eq z
    simp [tmul_add, add_tmul, single_mul_single]
    ring
  apply_one_tmul x := by
    obtain ⟨c, d, rfl⟩ := exists_eq x
    simp [one_def, tmul_add]
  apply_tmul_one x := by
    obtain ⟨c, d, rfl⟩ := exists_eq x
    simp [one_def, add_tmul]

/-- THE WITNESS. Over the base ring `ℤ`, which is not a field (the source's standing assumption),
the sign bicharacter `σ(g ⊗ g) = -1` (else `1`) of `ℤˣ`, written out here as a form on
`ℤ[ℤˣ] ⊗ ℤ[ℤˣ]`, is a Hopf 2-cocycle; and it is not `ε ⊗ ε`: `σ(g ⊗ g) = -1`.
Catalogue: qt-def-hopf-2-cocycle. -/
theorem isDualTwist_over_int_and_not_isField :
    IsDualTwist (lift
      ((Finsupp.linearCombination ℤ fun a : ℤˣ =>
        Finsupp.linearCombination ℤ (fun b : ℤˣ => if a = -1 ∧ b = -1 then (-1 : ℤ) else 1) ∘ₗ
          (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap)) ∧
    lift
      ((Finsupp.linearCombination ℤ fun a : ℤˣ =>
        Finsupp.linearCombination ℤ (fun b : ℤˣ => if a = -1 ∧ b = -1 then (-1 : ℤ) else 1) ∘ₗ
          (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap)
        (single (-1) 1 ⊗ₜ[ℤ] single (-1) 1) = -1 ∧
    ¬ IsField ℤ :=
  ⟨isDualTwist_signForm, by simp, Int.not_isField⟩

end QuasitriangularWidening.DualTwistOverInt
