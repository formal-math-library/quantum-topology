/-
The action of the canonical elements of Lusztig's algebra on a tensor product of integrable
highest weight modules.
-/
import Canon.QuantumGroup.TensorLower
import Canon.QuantumGroup.CanonicalElement
import Canon.Lemmas.QuantumGroup.TensorLower
import Canon.Lemmas.QuantumGroup.CanonicalElement
import Canon.Lemmas.QuantumGroup.RaiseWeight
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The canonical elements of `f` acting on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

For a weight `ν` of Lusztig's algebra `f`, the canonical element of `f_ν ⊗ f_ν` is `∑ b ⊗ b*`,
with `b` running over a basis of `f_ν` and `b*` over the dual basis for Lusztig's form.  Let the
first tensor factor act on the first `m` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the `F_i` and
the coproduct, and the second on the next factor through the `E_i`: this gives the operators
`∑ b⁻ (b*)⁺` out of which quasi-R-matrices are made.  On a given vector all but finitely many
of them vanish, so any combination `∑_ν c_ν ∑ b⁻ (b*)⁺` of them is an operator.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.lowerUpTo C lam r`: the action of `f` on the first `r`
factors
  through the `F_i` and the coproduct.
* `QuantumGroup.IntegrableModule.RootForm.raiseAt C lam m`: the action of `f` on the factor `m`
through
  the `E_i`.
* `QuantumGroup.IntegrableModule.RootForm.canonicalAction C lam m ν`: the operator `∑ b⁻ (b*)⁺` of
  weight `ν` between the first factors and the factor `m`.
* `QuantumGroup.IntegrableModule.RootForm.canonicalSum C lam m c`: the operator
  `∑_ν c_ν ∑ b⁻ (b*)⁺`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The action of Lusztig's algebra `f` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the operators `F_i` on
the first `r` factors: the algebra homomorphism that sends `θ_i` to `F_i` acting on the first
`r` factors through the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and as the identity on the
other factors. -/
noncomputable def lowerUpTo (r : ℕ) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C)
    (FreeAlgebra.lift (RatFunc ℚ) fun i => lowerGen C lam r i)
    fun _ hP => lift_lowerGen_eq_zero C lam r hP

/-- The action of Lusztig's algebra `f` on the factor `m` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the
operators `E_i`: `θ_i` acts as `E_i` on the factor `m` and as the identity on the others. -/
noncomputable def raiseAt (m : Fin l) :
    LusztigAlgebraB C →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  factorEnd C lam m ∘ₗ (raiseHom C (lam m)).toLinearMap

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` between the first factors and the factor `m` of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: here `b` runs over a basis of `f_ν` with dual basis `b*` for Lusztig's
form, `b⁻` acts through the `F_i` and the coproduct on the factors before `m`, and `(b*)⁺`
acts through the `E_i` on the factor `m`. -/
noncomputable def canonicalAction (m : Fin l) (ν : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  TensorProduct.lift
    ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)))).compl₁₂
      (lowerUpTo C lam m).toLinearMap (raiseAt C lam m))
    (LusztigAlgebraB.canonicalElement C ν)

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` kills a pure tensor whose component at `m` is
killed, through the `E_i`, by the elements of `f` of weight `ν`. -/
theorem canonicalAction_tprod_eq_zero (m : Fin l) (ν : I →₀ ℕ)
    (x : ∀ m : Fin l, Carrier C (lam m))
    (h : ∀ y ∈ LusztigAlgebraB.weightSpace C ν, raiseHom C (lam m) y (x m) = 0) :
    canonicalAction C lam m ν (PiTensorProduct.tprod (RatFunc ℚ) x) = 0 := by
  obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  have key : ∀ s : LusztigAlgebraB.weightSpace C ν ⊗[RatFunc ℚ] LusztigAlgebraB.weightSpace C ν,
      TensorProduct.lift
        ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
            (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)))).compl₁₂
          (lowerUpTo C lam m).toLinearMap (raiseAt C lam m))
        (TensorProduct.map (LusztigAlgebraB.weightSpace C ν).subtype
          (LusztigAlgebraB.weightSpace C ν).subtype s)
        (PiTensorProduct.tprod (RatFunc ℚ) x) = 0 := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', Module.End.mul_apply, raiseAt,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply]
      rw [factorEnd_tprod, h b b.2, (PiTensorProduct.tprod (RatFunc ℚ)).map_update_zero,
        map_zero]
    | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply, hs, ht, add_zero]
  rw [canonicalAction, ← hs, key]

/-- Each vector of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is killed by all but finitely many of the operators
`∑ b⁻ (b*)⁺` between the first factors and the factor `m`. -/
theorem finite_support_canonicalAction (m : Fin l)
    (w : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    (Function.support fun ν : I →₀ ℕ => canonicalAction C lam m ν w).Finite := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine (finite_setOf_raiseHom_ne_zero C (lam m) (x m)).subset ?_
    intro ν hν
    by_contra hnot
    refine hν ?_
    have hzero : ∀ y ∈ LusztigAlgebraB.weightSpace C ν, raiseHom C (lam m) y (x m) = 0 := by
      intro y hy
      by_contra hne
      exact hnot ⟨y, hy, hne⟩
    change canonicalAction C lam m ν (c • PiTensorProduct.tprod (RatFunc ℚ) x) = 0
    rw [map_smul, canonicalAction_tprod_eq_zero C lam m ν x hzero, smul_zero]
  | add x y hx hy =>
    refine (hx.union hy).subset ?_
    intro ν hν
    by_contra hnot
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not, not_not]
      at hnot
    refine hν ?_
    change canonicalAction C lam m ν (x + y) = 0
    rw [map_add, hnot.1, hnot.2, add_zero]

/-- Each vector of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is killed by all but finitely many of the multiples
`c_ν ∑ b⁻ (b*)⁺` of the operators between the first factors and the factor `m`. -/
theorem finite_support_smul_canonicalAction (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :
    (Function.support fun ν : I →₀ ℕ => c ν • canonicalAction C lam m ν w).Finite := by
  refine (finite_support_canonicalAction C lam m w).subset fun ν hν h0 => hν ?_
  have h0' : canonicalAction C lam m ν w = 0 := h0
  change c ν • canonicalAction C lam m ν w = 0
  rw [h0', smul_zero]

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, between the first factors and
the factor `m`: the sum over all weights `ν` of `f`, with coefficients `c_ν`, of the operators
`∑ b⁻ (b*)⁺`, of which all but finitely many kill a given vector. -/
noncomputable def canonicalSum (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) where
  toFun w := ∑ᶠ ν : I →₀ ℕ, c ν • canonicalAction C lam m ν w
  map_add' x y := by
    rw [← finsum_add_distrib (finite_support_smul_canonicalAction C lam m c x)
      (finite_support_smul_canonicalAction C lam m c y)]
    refine finsum_congr fun ν => ?_
    rw [map_add, smul_add]
  map_smul' a x := by
    rw [RingHom.id_apply, smul_finsum]
    refine finsum_congr fun ν => ?_
    rw [map_smul, smul_comm]

end IntegrableModule.RootForm

end QuantumGroup
