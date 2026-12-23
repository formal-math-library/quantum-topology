import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Coproduct

/-!
# The coalgebra structure of the integral form of `f`

The integral form `_A f` is graded by the weight spaces of `f`, and `r` restricts to it.
-/

noncomputable section

namespace Canon.NegativeHalf

open TensorProduct

variable {I : Type*} (D : CartanDatum I)

/-- The weight component `_A f ∩ f_ν` of the integral form.

-/
def integralWeightSpace (ν : I →₀ ℕ) : Submodule (LaurentPolynomial ℤ) (integralForm D) where
  carrier := {x | (x : NegativeHalf D) ∈ weightSpace ν}
  add_mem' {x y} hx hy := show ((x + y : integralForm D) : NegativeHalf D) ∈ weightSpace ν from
    add_mem hx hy
  zero_mem' := zero_mem (weightSpace ν)
  smul_mem' c x hx := show ((c • x : integralForm D) : NegativeHalf D) ∈ weightSpace ν by
    rw [SetLike.val_smul, laurent_smul_def]
    exact Submodule.smul_mem _ _ hx

/-- The map `_A f ⊗ _A f → f ⊗ f` given by the inclusion. -/
def integralTensorInclusion :
    integralForm D ⊗[LaurentPolynomial ℤ] integralForm D →+
      NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a =>
      AddMonoidHom.mk' (fun b => (a : NegativeHalf D) ⊗ₜ[RatFunc ℚ] (b : NegativeHalf D))
        fun b b' => by simp [TensorProduct.tmul_add])
      fun a a' => by ext b; simp [TensorProduct.add_tmul])
    fun c a b => by simp [laurent_smul_def, TensorProduct.smul_tmul]

/-- `Δ` is the restriction to `_A f` of the comultiplication `r` of `f`.

-/
def IsIntegralCoproduct
    (Δ : integralForm D →ₗ[LaurentPolynomial ℤ]
      integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) : Prop :=
  ∀ x, integralTensorInclusion D (Δ x) = coproduct D (x : NegativeHalf D)

end Canon.NegativeHalf
