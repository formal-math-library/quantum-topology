/-
The bimodule map of a central vector.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The bimodule map of a central vector

An `A`-`A` bimodule over a commutative ring `k` is a module over `A ⊗[k] Aᵐᵒᵖ`.  Its central
vectors are the same as the bimodule maps of `A` into it.

## Main definitions

* `Published2.CentralVector.bimoduleHom t ht`: the bimodule map `a ↦ a t` of a central vector `t`.
-/

namespace Published2.CentralVector

open scoped TensorProduct
open MulOpposite

attribute [local instance] TensorProduct.Algebra.module

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V]
  [Module (A ⊗[k] Aᵐᵒᵖ) V]

/-- The **bimodule map of a central vector**: for a vector `t` of an `A`-`A` bimodule `V` with
`a t = t a` for all `a : A`, the map of bimodules `A → V` that sends `a` to `a t`.  This is the
bimodule map which sends `1` to `t`.

See more: standard textbooks
Convention: `A`-`A` bimodules are modules over `A ⊗[k] Aᵐᵒᵖ`, where `a ⊗ₜ op b` acts by `v ↦ a v b`. -/
def bimoduleHom (t : V) (ht : ∀ a : A, (a ⊗ₜ[k] op (1 : A)) • t = ((1 : A) ⊗ₜ[k] op a) • t) :
    A →ₗ[A ⊗[k] Aᵐᵒᵖ] V where
  toFun a := (a ⊗ₜ[k] op (1 : A)) • t
  map_add' a b := by rw [TensorProduct.add_tmul, add_smul]
  map_smul' x a := by
    change ((x • a) ⊗ₜ[k] op (1 : A)) • t = x • (a ⊗ₜ[k] op (1 : A)) • t
    induction x using TensorProduct.induction_on with
    | zero =>
      have h : ((0 : A ⊗[k] Aᵐᵒᵖ) • a) ⊗ₜ[k] op (1 : A) = 0 :=
        (congrArg (· ⊗ₜ[k] op (1 : A)) (zero_smul (A ⊗[k] Aᵐᵒᵖ) a)).trans
          (TensorProduct.zero_tmul A (op (1 : A)))
      exact ((congrArg (· • t) h).trans (zero_smul (A ⊗[k] Aᵐᵒᵖ) t)).trans
        (zero_smul (A ⊗[k] Aᵐᵒᵖ) ((a ⊗ₜ[k] op (1 : A)) • t)).symm
    | tmul b c =>
      have h := congrArg (((b * a) ⊗ₜ[k] op (1 : A)) • ·) (ht c.unop)
      simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul] at h
      simpa [TensorProduct.Algebra.smul_def, smul_smul, mul_assoc] using h
    | add x y hx hy => rw [add_smul, TensorProduct.add_tmul, add_smul, hx, hy, add_smul]

end Published2.CentralVector
