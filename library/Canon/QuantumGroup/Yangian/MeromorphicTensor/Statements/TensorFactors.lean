/-
Operators on two factors of the tensor product of a family of modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Operators on two factors of a tensor product

For a family of modules `V_k` and an endomorphism `T` of `V_i ⊗ V_j`, `i ≠ j`, the endomorphism
`T_{ij}` of `⨂ V_k` acts as `T` on the factors `i` and `j` and as the identity on the others.

## Main definitions

* `FurtherNotions.onFactors hij T`: the endomorphism `T_{ij}`.
-/

noncomputable section

open Function TensorProduct

namespace FurtherNotions

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R] {V : ι → Type*}
  [∀ k, AddCommMonoid (V k)] [∀ k, Module R (V k)] {i j : ι} (hij : i ≠ j) (v : ∀ k, V k)

/-- The pure tensor of the family `v` with its entries at `i` and `j` replaced by the factors of
`x ⊗ y`, as a linear map of `V_i ⊗ V_j`. -/
def replacePair : V i ⊗[R] V j →ₗ[R] ⨂[R] k, V k :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun x y => PiTensorProduct.tprod R (update (update v i x) j y))
    (by simp [update_comm hij]) (by simp [update_comm hij]) (by simp) (by simp))

theorem replacePair_tmul (x : V i) (y : V j) :
    replacePair hij v (x ⊗ₜ[R] y) = PiTensorProduct.tprod R (update (update v i x) j y) :=
  rfl

theorem replacePair_update_left (a : V i) :
    replacePair (R := R) hij (update v i a) = replacePair hij v :=
  TensorProduct.ext' fun x y => by simp [replacePair_tmul]

theorem replacePair_update_right (a : V j) :
    replacePair (R := R) hij (update v j a) = replacePair hij v :=
  TensorProduct.ext' fun x y => by simp [replacePair_tmul, update_comm hij]

/-- The endomorphism `T_{ij}` of the tensor product of the modules `V_k` that **acts on the
factors** `i` and `j` as `T` does on `V_i ⊗ V_j`, and as the identity on the other factors.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.41 -/
def onFactors (T : Module.End R (V i ⊗[R] V j)) : Module.End R (⨂[R] k, V k) :=
  PiTensorProduct.lift <| .mk' (fun v => replacePair hij v (T (v i ⊗ₜ v j)))
    (fun v k a b => by
      rcases eq_or_ne k i with rfl | hi
      · simp [replacePair_update_left, hij.symm, add_tmul]
      rcases eq_or_ne k j with rfl | hj
      · simp [replacePair_update_right, hij, tmul_add]
      have h : replacePair (R := R) hij (update v k (a + b)) =
          replacePair hij (update v k a) + replacePair hij (update v k b) :=
        TensorProduct.ext' fun x y => by simp [replacePair_tmul, update_comm hi, update_comm hj]
      simp [h, hi.symm, hj.symm])
    (fun v k a b => by
      rcases eq_or_ne k i with rfl | hi
      · simp [replacePair_update_left, hij.symm, ← smul_tmul']
      rcases eq_or_ne k j with rfl | hj
      · simp [replacePair_update_right, hij]
      have h : replacePair (R := R) hij (update v k (a • b)) =
          a • replacePair hij (update v k b) :=
        TensorProduct.ext' fun x y => by simp [replacePair_tmul, update_comm hi, update_comm hj]
      simp [h, hi.symm, hj.symm])

end FurtherNotions

end
