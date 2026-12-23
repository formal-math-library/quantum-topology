/-
The Drinfeld–Yetter modules of a quasitriangular Lie bialgebra, after P. Etingof and D. Kazhdan.
-/
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# Drinfeld–Yetter modules of a quasitriangular Lie bialgebra

A quasitriangular Lie bialgebra `L` is a quotient of its Drinfeld double. So every module of the Lie
algebra `L` is a module of the double, that is, a Drinfeld–Yetter module.

* `Published.LieBialgebra.DrinfeldYetterModule.ofQuasitriangular`: this Drinfeld–Yetter module.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
  {r : L ⊗[R] L}

/-- A module `V` of the Lie algebra of a quasitriangular Lie bialgebra as a Drinfeld–Yetter module:
for `r = ∑ i, a i ⊗ b i` the coaction is `v ↦ ∑ i, a i ⊗ b i · v`. A linear form `φ` on the Lie
algebra then acts as its element `(φ ⊗ 1) r`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.21 -/
def ofQuasitriangular (h : B.IsQuasitriangular r) (V : Type*) [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] : DrinfeldYetterModule B V where
  coaction := (actionMap R L V).lTensor L ∘ₗ (TensorProduct.assoc R L L V).toLinearMap ∘ₗ
    TensorProduct.mk R (L ⊗[R] L) V r
  comodule := by
    obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
    refine LinearMap.ext fun v => ?_
    have h₁ := congrArg ((((LieModule.toEnd R L V : L →ₗ[R] Module.End R V).flip v).lTensor
      L).lTensor L) h.2
    simp only [LieAlgebra.classicalYangBaxter, tmul_sum, sum_tmul, map_sum, LinearMap.add_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, tensorTensorTensorComm_tmul,
      LinearMap.rTensor_tmul, LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, assoc_tmul,
      LinearMap.lTensor_tmul, assoc_symm_tmul, map_add, LinearMap.flip_apply,
      LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply, lie_lie, map_zero] at h₁
    simp only [h.1, actionMap, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.sum_apply, mk_apply, assoc_tmul, LinearMap.lTensor_tmul,
      LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, LinearMap.rTensor_tmul,
      LieAlgebra.coboundaryCobracket_apply, lie_sum, LieModule.lie_tmul_right, sum_tmul, add_tmul,
      map_add, LinearMap.sub_apply, tmul_sum, leftComm_tmul]
    rw [Finset.sum_comm (f := fun i j => a i ⊗ₜ[R] (a j ⊗ₜ[R] ⁅b j, ⁅b i, v⁆⁆)), ← sub_eq_zero,
      ← neg_eq_zero, ← h₁]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← lie_skew (a i) (a j), ← lie_skew (a i) (b j)]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.tmul_sub]
    abel
  coaction_lie x v := by
    rw [h.1, LieAlgebra.coboundaryCobracket_apply]
    clear h
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [actionMap, TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
        TensorProduct.tmul_sub]
    | add s t hs ht =>
      simp only [TensorProduct.add_tmul, map_add, lie_add, hs, ht]
      abel

end Published.LieBialgebra.DrinfeldYetterModule
