import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirTensor
import Canon.Other.Proofs.QuantumGroup.NormalisedForm

/-!
# Properties of a normalised invariant form

An invariant form normalised on long roots with long symmetriser `L` is `d i / L` times the coroot
at a simple root, so invariant under the reflections; after doubling it fixes on the Lie algebra
the invariant form with the values `L / (2 d i)` at `(e i, f i)`.

## Main results

* `Canon.RootDatum.IsNormalisedForm.reflection_invariant`
* `Canon.RootDatum.IsNormalisedForm.formWeight_two_smul`
-/

noncomputable section

namespace Canon

namespace RootDatum.IsNormalisedForm

open WeightRepresentation

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X} {L : ℕ}
  {B : X →ₗ[ℤ] X →ₗ[ℤ] ℂ} (hB : R.IsNormalisedForm L B)

include hB

/-- The long symmetriser is positive when there is a simple root. -/
theorem cast_ne_zero (i : I) : (L : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 ((D.d_pos i).trans_le (hB.2.2.1 i)).ne'

/-- The form at a simple root. -/
theorem apply_root (i : I) (μ : X) :
    B (R.root i) μ = (L : ℂ)⁻¹ * D.d i * R.coroot i μ := by
  rw [mul_assoc, ← hB.2.2.2.2 i μ, inv_mul_cancel_left₀ (hB.cast_ne_zero i)]

/-- The form is invariant under the simple reflections. -/
theorem reflection_invariant (i : I) (μ ν : X) :
    B (R.reflection i μ) (R.reflection i ν) = B μ ν := by
  simp only [RootDatum.reflection_apply, map_sub, map_zsmul, LinearMap.sub_apply,
    LinearMap.smul_apply, zsmul_eq_mul, hB.1 μ (R.root i), hB.apply_root, R.coroot_root, D.a_self]
  push_cast
  ring

/-- The weights of the doubled form. -/
theorem formWeight_two_smul (i : I) :
    formWeight R ((2 : ℂ) • B) i = (L : ℂ) / (2 * D.d i) := by
  have hL := hB.cast_ne_zero i
  have hd : (D.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
  rw [formWeight, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hB.apply_root,
    R.coroot_root, D.a_self]
  push_cast
  field_simp

/-- The doubled form is still non-degenerate. -/
theorem injective_two_smul :
    Function.Injective (((2 : ℂ) • B).liftBaseChange ℂ) := by
  have h : ∀ z, ((2 : ℂ) • B).liftBaseChange ℂ z = (2 : ℂ) • B.liftBaseChange ℂ z :=
    fun z => by simp
  intro x y e
  rw [h, h] at e
  exact hB.2.1 (smul_right_injective _ two_ne_zero e)

end RootDatum.IsNormalisedForm

end Canon

end
