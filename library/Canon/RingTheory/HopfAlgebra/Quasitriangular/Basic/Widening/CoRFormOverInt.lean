import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open TensorProduct MonoidAlgebra HopfAlgebra

namespace QuasitriangularWidening.CoRFormOverInt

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

/-- The form `r(a, b) = sign(a, b)` on `ℤ[ℤˣ]`, over `ℤ`. -/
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

/-- The sign form is a co-R-form on `ℤ[ℤˣ]` over `ℤ`.
Catalogue: qt-def-coquasitriangular-hopf-algebra-co-r-matrix. -/
theorem isCoquasitriangular_signForm : IsCoquasitriangular signForm where
  isUnit := ⟨⟨_, _, signForm_mul_self, signForm_mul_self⟩, rfl⟩
  apply_mul_right h g l := by
    obtain ⟨c, d, rfl⟩ := exists_eq h
    obtain ⟨c', d', rfl⟩ := exists_eq g
    obtain ⟨c'', d'', rfl⟩ := exists_eq l
    simp [tmul_add, add_tmul, add_mul, mul_add, single_mul_single]
    ring
  apply_mul_left g h l := by
    obtain ⟨c, d, rfl⟩ := exists_eq h
    obtain ⟨c', d', rfl⟩ := exists_eq g
    obtain ⟨c'', d'', rfl⟩ := exists_eq l
    simp [tmul_add, add_tmul, add_mul, mul_add, single_mul_single]
    ring
  comm h g := by
    obtain ⟨c, d, rfl⟩ := exists_eq h
    obtain ⟨c', d', rfl⟩ := exists_eq g
    simp [tmul_add, add_tmul]

/-- The sign form is cotriangular on `ℤ[ℤˣ]` over `ℤ`: `r(a, b) r(b, a) = 1` on group elements.
Catalogue: qt-def-coquasitriangular-hopf-algebra-co-r-matrix. -/
theorem isCotriangular_signForm : IsCotriangular signForm where
  __ := isCoquasitriangular_signForm
  cotriangular h g := by
    obtain ⟨c, d, rfl⟩ := exists_eq h
    obtain ⟨c', d', rfl⟩ := exists_eq g
    simp [tmul_add, add_tmul]
    ring

/-- THE WITNESS. Over the base ring `ℤ`, which is not a field (the sources' standing assumption),
the sign bicharacter `r(g, g) = -1` (else `1`) of `ℤˣ`, written out here as a bilinear form on
`ℤ[ℤˣ]`, is a co-R-form and is cotriangular; and it is not `ε ⊗ ε`: `r(g, g) = -1`.
Catalogue: qt-def-coquasitriangular-hopf-algebra-co-r-matrix. -/
theorem isCotriangular_over_int_and_not_isField :
    IsCoquasitriangular
      ((Finsupp.linearCombination ℤ fun a : ℤˣ =>
        Finsupp.linearCombination ℤ (fun b : ℤˣ => if a = -1 ∧ b = -1 then (-1 : ℤ) else 1) ∘ₗ
          (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap) ∧
    IsCotriangular
      ((Finsupp.linearCombination ℤ fun a : ℤˣ =>
        Finsupp.linearCombination ℤ (fun b : ℤˣ => if a = -1 ∧ b = -1 then (-1 : ℤ) else 1) ∘ₗ
          (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap) ∧
    ((Finsupp.linearCombination ℤ fun a : ℤˣ =>
        Finsupp.linearCombination ℤ (fun b : ℤˣ => if a = -1 ∧ b = -1 then (-1 : ℤ) else 1) ∘ₗ
          (coeffLinearEquiv ℤ).toLinearMap) ∘ₗ (coeffLinearEquiv ℤ).toLinearMap)
        (single (-1) 1) (single (-1) 1) = -1 ∧
    ¬ IsField ℤ :=
  ⟨isCoquasitriangular_signForm, isCotriangular_signForm, by simp, Int.not_isField⟩

end QuasitriangularWidening.CoRFormOverInt
