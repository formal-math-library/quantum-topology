import Canon.Skein.Stated.Bigon
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

namespace BraidedTensorProductWidening

open TensorProduct

/-- The trivial right `ℚ`-comodule structure `a ↦ a ⊗ 1` on a `ℚ`-module, over the coalgebra
`ℚ`. -/
def trivialComodule (M : Type*) [AddCommGroup M] [Module ℚ M] : RightComodule ℚ ℚ M where
  coact := (TensorProduct.rid ℚ M).symm.toLinearMap
  coassoc := by ext a; simp [CommSemiring.comul_apply]
  coact_counit := by ext a; simp

/-- With the bilinear form `r(x, y) = 2xy` on the coalgebra `ℚ` and trivial coactions on
`A₁ = A₂ = ℚ`, the braided product of `1 ⊗ 1` with itself is `2 (1 ⊗ 1)`; and this `r` is no
co-R-form on the Hopf algebra `ℚ`. -/
theorem braidedMul_two_mul_and_not_isCoquasitriangular :
    RightComodule.braidedMul ((2 : ℚ) • LinearMap.mul ℚ ℚ) (trivialComodule ℚ) (trivialComodule ℚ)
        (((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
      (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∧
    ¬ HopfAlgebra.IsCoquasitriangular ((2 : ℚ) • LinearMap.mul ℚ ℚ) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [RightComodule.braidedMul, RightComodule.braiding, trivialComodule, smul_tmul']
  · have h1 := h.apply_mul_left 1 1 1
    simp [CommSemiring.comul_apply] at h1

/-- The generator `x` of `ℚ[ℕ]` (the additive monoid `ℕ`, written multiplicatively). -/
abbrev gen : MonoidAlgebra ℚ (Multiplicative ℕ) := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- On the regular comodule of the bialgebra `ℚ[ℕ]`, `braidedCoact(x ⊗ x) = (x ⊗ x) ⊗ x²`; and
`ℚ[ℕ]` has no antipode: no linear `S` with `Σ S(u₁) u₂ = ε(u) 1`. -/
theorem braidedCoact_gen_and_no_antipode :
    RightComodule.braidedCoact (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative ℕ)))
        (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative ℕ))) (gen ⊗ₜ[ℚ] gen) =
      (gen ⊗ₜ[ℚ] gen) ⊗ₜ[ℚ]
        MonoidAlgebra.single (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) (1 : ℚ) ∧
    ¬ ∃ S : MonoidAlgebra ℚ (Multiplicative ℕ) →ₗ[ℚ] MonoidAlgebra ℚ (Multiplicative ℕ),
      LinearMap.mul' ℚ _ ∘ₗ S.rTensor _ ∘ₗ Coalgebra.comul =
        Algebra.linearMap ℚ _ ∘ₗ Coalgebra.counit := by
  refine ⟨?_, ?_⟩
  · simp [RightComodule.braidedCoact, RightComodule.self, MonoidAlgebra.single_mul_single]
  · rintro ⟨S, hS⟩
    have h1 := LinearMap.congr_fun hS gen
    simp at h1
    have h2 := congrArg
      (MonoidAlgebra.lift ℚ ℚ (Multiplicative ℕ) (powersHom ℚ (0 : ℚ))) h1
    simp at h2

end BraidedTensorProductWidening
