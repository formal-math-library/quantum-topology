import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

universe u v w

open WithConv

namespace AlgHom

section Distinguished

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] (ε : A →ₐ[k] k)

noncomputable def integralRightAction : A →ₗ[k] Module.End k ε.leftIntegrals where
  toFun x := (LinearMap.mulRight k x).restrict (p := ε.leftIntegrals) (q := ε.leftIntegrals)
    fun (I : A) (hI : I ∈ ε.leftIntegrals) (y : A) => by
      have hI' : y * I = ε y • I := hI y
      rw [LinearMap.mulRight_apply, ← mul_assoc, hI', smul_mul_assoc]
  map_add' x y := by ext I; exact mul_add (I : A) x y
  map_smul' c x := by ext I; exact mul_smul_comm c (I : A) x

noncomputable def distinguishedCharacter : Module.Dual k A :=
  LinearMap.trace k ε.leftIntegrals ∘ₗ ε.integralRightAction

@[simp] theorem coe_integralRightAction_apply (x : A) (I : ε.leftIntegrals) :
    ((ε.integralRightAction x I : ε.leftIntegrals) : A) = (I : A) * x := rfl

@[simp] theorem distinguishedCharacter_apply (x : A) :
    ε.distinguishedCharacter x = LinearMap.trace k ε.leftIntegrals (ε.integralRightAction x) :=
  rfl

end Distinguished

end AlgHom

namespace Bialgebra

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

noncomputable def rightTranslation : H →ₐ[k] Module.End k (WithConv (H →ₗ[k] k)) where
  toFun h :=
    { toFun := fun f : WithConv (H →ₗ[k] k) => toConv (f.ofConv ∘ₗ LinearMap.mulRight k h)
      map_add' := fun (f g : WithConv (H →ₗ[k] k)) => by
        ext
        simp only [ofConv_add, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulRight_apply, LinearMap.add_apply]
      map_smul' := fun (c : k) (f : WithConv (H →ₗ[k] k)) => by
        ext
        simp only [ofConv_smul, LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
          LinearMap.mulRight_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.smul_apply] }
  map_one' := by
    ext
    simp only [LinearMap.mulRight_one, LinearMap.comp_id, toConv_ofConv, LinearMap.coe_mk,
      AddHom.coe_mk, Module.End.one_apply]
  map_mul' h h' := by
    ext
    simp only [LinearMap.mulRight_mul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulRight_apply, mul_assoc, Module.End.mul_apply]
  map_zero' := by
    ext
    simp only [LinearMap.mulRight_zero_eq_zero, LinearMap.comp_zero, toConv_zero,
      LinearMap.coe_mk, AddHom.coe_mk, ofConv_zero, LinearMap.zero_apply]
  map_add' h h' := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulRight_apply, mul_add, map_add, LinearMap.add_apply, ofConv_add]
  commutes' c := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulRight_apply, Module.algebraMap_end_apply, ofConv_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

@[simp] theorem ofConv_rightTranslation (h : H) (f : WithConv (H →ₗ[k] k)) :
    (rightTranslation k H h f).ofConv = f.ofConv ∘ₗ LinearMap.mulRight k h := rfl

end Bialgebra

/-- A Hopf module over a bialgebra `H` over a field `k`: a vector space `M` with a left action of
the algebra `H` and a right coaction `τ : M → M ⊗ H` of the coalgebra `H` (`RightComodule`), such
that `τ` is a map of `H`-modules. Here `H` acts on `M ⊗ H` through its comultiplication and by
left multiplication on the second factor. If `Δ h = ∑ h₁ ⊗ h₂` and `τ m = ∑ m₀ ⊗ m₁`, the law
reads `τ (h • m) = ∑ (h₁ • m₀) ⊗ (h₂ m₁)`.

The source takes a Hopf algebra for `H`. The antipode does not occur in the laws, so a bialgebra
is enough to state them.

See more: egno-tensor-categories p.170 -/
structure HopfModule (k : Type u) (H : Type v) (M : Type w) [Field k] [Ring H] [Bialgebra k H]
    [AddCommGroup M] [Module k M] extends RightComodule k H M where
  /-- The left action of `H` on `M`. -/
  act : H →ₐ[k] Module.End k M
  /-- The coaction is a map of `H`-modules: `τ (h • m) = Δ h • τ m`. -/
  coact_act (h : H) (m : M) : coact (act h m) =
    TensorProduct.map₂ act.toLinearMap (LinearMap.mul k H) (Coalgebra.comul h) (coact m)
