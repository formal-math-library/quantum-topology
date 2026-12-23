import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorShapovalovUnique

/-!
# The Shapovalov form of a tensor product

On the tensor products of integrable highest weight modules there is exactly one system of
sesquilinear forms that are nondegenerate, have `τ u` adjoint to `u`, and make tensoring with a
highest weight vector an isometry, with value `1` on the empty product. It is computed by
`twistedShapovalovForm_eq`: the factorwise q-Shapovalov form twisted by the iterated
quasi-R-matrix in its linear argument.

## Main definitions

* `Canon.QuantumGroup.HighestWeightTensor.IsTensorShapovalovSystem`
* `Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm`
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.QuantumGroup.HighestWeightTensor

universe u

variable {I : Type u}

/-- A system of forms on all the tensor products of highest weight modules, antilinear in the
first argument and linear in the second: each is nondegenerate and has `τ u` adjoint to `u` acting
through the comultiplication, tensoring with the highest weight vector of a last factor is an
isometric embedding, and the value on the empty product is `1`.


-/
structure IsTensorShapovalovSystem (D : CartanDatum I)
    (β : ∀ (ℓ : ℕ) (n : Fin ℓ → I → ℕ), HighestWeightTensor D n
      →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)] HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ) :
    Prop where
  /-- The form on no factors is normalised. -/
  empty_one : ∀ n : Fin 0 → I → ℕ, β 0 n (empty D n 1) (empty D n 1) = 1
  /-- Each form is nondegenerate. -/
  nondegenerate : ∀ (ℓ : ℕ) (n : Fin ℓ → I → ℕ), (β ℓ n).Nondegenerate
  /-- Each form is τ-Hermitian. -/
  smul_left : ∀ (ℓ : ℕ) (n : Fin ℓ → I → ℕ) (u : QuantumGroup D.rootLattice qVar)
    (v w : HighestWeightTensor D n), β ℓ n (u • v) w = β ℓ n v ((tau D.rootLattice u).unop • w)
  /-- Tensoring with a highest weight vector is an isometric embedding. -/
  isometry : ∀ (m : ℕ) (n : Fin (m + 1) → I → ℕ) (x y : HighestWeightTensor D (Fin.init n)),
    β (m + 1) n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))))
        (snoc D n (y ⊗ₜ highestWeightVector D (n (Fin.last m)))) = β m (Fin.init n) x y

/-- The forms twisted by the quasi-R-matrix form such a system. -/
lemma isTensorShapovalovSystem_quasiRTwistedForm (D : CartanDatum I) :
    IsTensorShapovalovSystem D fun _ n => quasiRTwistedForm D n where
  empty_one n := by simp [quasiRTwistedForm_empty]
  nondegenerate _ _ := ⟨fun _ h => eq_zero_of_quasiRTwistedForm_eq_zero h,
    fun _ h => eq_zero_of_forall_standardVector_left fun _ => h _⟩
  smul_left _ n := quasiRTwistedForm_smul n
  isometry _ n := quasiRTwistedForm_tmul_highestWeightVector D n

/-- There is exactly one such system. -/
theorem existsUnique_isTensorShapovalovSystem (D : CartanDatum I) :
    ∃! β, IsTensorShapovalovSystem D β :=
  ⟨_, isTensorShapovalovSystem_quasiRTwistedForm D, fun β hβ =>
    funext fun ℓ => funext fun n => eq_quasiRTwistedForm_of_adjoint D (fun {ℓ} n => β ℓ n)
      hβ.empty_one (fun {ℓ} n => hβ.smul_left ℓ n) (fun {m} n => hβ.isometry m n) n⟩

/-- The Shapovalov form of the tensor product: the member for `n` of the one system of
sesquilinear forms that are nondegenerate, τ-Hermitian and preserved on tensoring with a highest
weight vector.


-/
def twistedShapovalovForm (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ) :
    HighestWeightTensor D n →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
      HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (existsUnique_isTensorShapovalovSystem D).exists.choose ℓ n

/-- The forms are the system of the defining properties. -/
theorem isTensorShapovalovSystem_twistedShapovalovForm (D : CartanDatum I) :
    IsTensorShapovalovSystem D fun _ n => twistedShapovalovForm D n :=
  (existsUnique_isTensorShapovalovSystem D).exists.choose_spec

/-- The form is the factorwise one after the iterated quasi-R-matrix in the linear argument. -/
theorem twistedShapovalovForm_eq (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ) :
    twistedShapovalovForm D n = quasiRTwistedForm D n :=
  congrFun (congrFun ((existsUnique_isTensorShapovalovSystem D).unique
    (isTensorShapovalovSystem_twistedShapovalovForm D)
    (isTensorShapovalovSystem_quasiRTwistedForm D)) ℓ) n

end Canon.QuantumGroup.HighestWeightTensor

end
