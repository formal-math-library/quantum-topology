import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Braids read backwards

Artin's relations read the same from both ends, so reading a word backwards is well defined on
braids.

## Main definitions

* `Published3.braidReversal n`: the anti-automorphism of the braid group on `n` strands that reads
  every word backwards.
-/

namespace Published3

open Braid MulOpposite

/-- The homomorphism from the braid group to its opposite group that keeps the generators. -/
def reversalHom (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  BraidGroup.lift (fun i => op (BraidGroup.σ i))
    (fun _ _ h => congrArg op (BraidGroup.σ_comm h).symm)
    (fun _ _ h => by simpa only [← op_mul, ← mul_assoc] using congrArg op (BraidGroup.σ_braid h))

/-- A braid read backwards twice is the braid itself. -/
theorem unop_reversalHom_unop (n : ℕ) (b : BraidGroup n) :
    unop (reversalHom n (unop (reversalHom n b))) = b := by
  have h : ((MulEquiv.opOp (BraidGroup n)).symm.toMonoidHom.comp
      (MonoidHom.op (reversalHom n))).comp (reversalHom n) = MonoidHom.id _ :=
    BraidGroup.hom_ext fun i => by simp [reversalHom]
  exact DFunLike.congr_fun h b

/-- The anti-automorphism of the braid group on `n` strands that reverses the order of the letters
in a word, `σ i₁ ^ ε₁ * ⋯ * σ iₘ ^ εₘ ↦ σ iₘ ^ εₘ * ⋯ * σ i₁ ^ ε₁`. It is given as an isomorphism
with the opposite group, under which every generator `σ i` corresponds to itself.

See more: seidel-smith-link-invariant-symplectic p.49; ng-knot-braid-invariants p.27 -/
def braidReversal (n : ℕ) : BraidGroup n ≃* (BraidGroup n)ᵐᵒᵖ where
  toFun := reversalHom n
  invFun x := unop (reversalHom n (unop x))
  left_inv := unop_reversalHom_unop n
  right_inv x := unop_injective (unop_reversalHom_unop n (unop x))
  map_mul' := map_mul _

end Published3
