import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The root of unity at which the shadows are realised

For odd `N` the number `iᴺ exp (π i / 2 N)` is a primitive root of unity of order `2 N`; its
fourth power is the square of the parameter of the unrolled quantum group of level `N`.
-/

noncomputable section

open Complex
open scoped Real

namespace Canon.Skein

/-- The number `iᴺ exp (π i / 2 N)`, as a unit. -/
def shadowRoot (N : ℕ) : ℂˣ :=
  Units.mk0 (I ^ N * exp (π * I / (2 * N))) (by simp [I_ne_zero, exp_ne_zero])

lemma coe_shadowRoot (N : ℕ) : (shadowRoot N : ℂ) = I ^ N * exp (π * I / (2 * N)) :=
  rfl

/-- For odd `N` the root is primitive of order `2 N`. -/
lemma isPrimitiveRoot_shadowRoot {N : ℕ} (hN : Odd N) :
    IsPrimitiveRoot (shadowRoot N : ℂ) (2 * N) := by
  obtain ⟨k, rfl⟩ := hN
  have hcop : IsCoprime ((2 * k ^ 2 + 2 * k + 1 : ℕ) : ℤ) ((2 * (2 * k + 1) : ℕ) : ℤ) :=
    ⟨1 - 4 * k ^ 2 - 4 * k, (2 * k + 1) * (k ^ 2 + k), by
      push_cast; ring⟩
  have h := isPrimitiveRoot_exp_of_isCoprime _ (2 * (2 * k + 1)) (by omega) hcop
  refine (?_ : (shadowRoot (2 * k + 1) : ℂ) = _) ▸ h
  have hI : I = exp (π / 2 * I) := by simp [exp_mul_I]
  rw [coe_shadowRoot, show (I ^ (2 * k + 1) : ℂ) = exp (π / 2 * I * (2 * k + 1)) by
    conv_lhs => rw [hI, ← exp_nat_mul]
    push_cast; ring_nf, ← exp_add]
  congr 1
  have : (2 * (k : ℂ) + 1) ≠ 0 := mod_cast (by omega : 2 * k + 1 ≠ 0)
  push_cast
  field_simp
  ring

end Canon.Skein
