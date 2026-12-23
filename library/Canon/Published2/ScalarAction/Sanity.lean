import Canon.Published2.ScalarAction
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Tests for the action of the modules over the ground ring
-/

namespace Published2.ScalarActionSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction ScalarAction

open scoped TensorProduct

universe w

attribute [local instance] scalars isScalarTower_scalars leftAction TensorCat.braidedRightAction

section Values

variable (S T A : Type w) [CommRing S] [CommRing T] [Ring A] [Algebra S A] [Algebra T A]

/-- Value: the unit object acts by `m ⊗ s ↦ s m`. -/
theorem leftAction_unit (M : FGModuleCat.{w} A) (m : M) (s : S) :
    (λₗ[FGModuleCat.{w} S] M).hom.hom.hom (m ⊗ₜ[S] s : M ⊗[S] S) = algebraMap S A s • m :=
  rfl

/-- Value: the associator of the left action. -/
theorem leftAction_assoc (V V' : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) (m : M) (v : V)
    (v' : V') : (αₗ V V' M).hom.hom.hom (m ⊗ₜ (v ⊗ₜ v') : M ⊗[S] (V ⊗[S] V')) =
      ((m ⊗ₜ v' : M ⊗[S] V') ⊗ₜ v : (V' ⊙ₗ M : FGModuleCat.{w} A) ⊗[S] V) :=
  rfl

/-- Value: the associator of the right action. -/
theorem rightAction_assoc (V V' : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) (m : M) (v : V)
    (v' : V') : (αᵣ M V V').hom.hom.hom (m ⊗ₜ (v ⊗ₜ v') : M ⊗[S] (V ⊗[S] V')) =
      ((m ⊗ₜ v : M ⊗[S] V) ⊗ₜ v' : (M ⊙ᵣ V : FGModuleCat.{w} A) ⊗[S] V') :=
  rfl

/-- Value: the middle associator exchanges the factors from `S` and from `T`. -/
theorem middleAssocIso_tmul (V : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (W : FGModuleCat.{w} T) (m : M) (v : V) (w : W) :
    ((bimoduleCategory S T A).middleAssocIso V M W).hom.hom.hom
        ((m ⊗ₜ v : M ⊗[S] V) ⊗ₜ w : (V ⊙ₗ M : FGModuleCat.{w} A) ⊗[T] W) =
      ((m ⊗ₜ w : M ⊗[T] W) ⊗ₜ v : (M ⊙ᵣ W : FGModuleCat.{w} A) ⊗[S] V) :=
  rfl

end Values

variable (S A : Type w) [CommRing S] [Ring A] [Algebra S A]

/-- Property: the module `S / I` takes `M` to zero exactly when `I M = M`. -/
theorem subsingleton_quotient_action_iff (I : Ideal S) (M : FGModuleCat.{w} A) :
    Subsingleton (FGModuleCat.of S (S ⧸ I) ⊙ₗ M : FGModuleCat.{w} A) ↔
      (I • ⊤ : Submodule S M) = ⊤ :=
  (TensorProduct.tensorQuotEquivQuotSMul M I).toEquiv.subsingleton_congr.trans
    Submodule.Quotient.subsingleton_iff

/-- Example: the group `ℤ / 2` takes the rational vector space `ℚ` to zero. -/
theorem subsingleton_action_rat :
    Subsingleton (FGModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊙ₗ FGModuleCat.of ℚ ℚ :
      FGModuleCat.{0} ℚ) := by
  refine (subsingleton_quotient_action_iff ℤ ℚ _ _).2 (top_unique fun (x : ℚ) _ => ?_)
  have h : algebraMap ℤ ℚ 2 * (x / 2) = x := by simp [mul_div_cancel₀]
  exact h ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (2 : ℤ)) trivial

/-- Comparison: for `S = T` the middle associator is that of a module category over a braided
category. -/
theorem bimoduleCategory_self (V W : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) :
    (bimoduleCategory S S A).middleAssocIso V M W =
      (TensorCat.braidedBimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} A)).middleAssocIso
        V M W :=
  Iso.ext <| hom_ext <| ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl

end Published2.ScalarActionSanity
